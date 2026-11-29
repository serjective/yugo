(* Production side of a batched certificate module: proves each generated goal on its
   own budget and logs every success to its own article, renamed only once complete.
   Result lines are advisory; only the independent replay of an article checks a goal. *)
val _ = load "Timeout";
(* Wall-clock milliseconds since the epoch after which no further goal is started, so the
   process exits before the compiler's hard deadline. *)
val yugo_batch_deadline = ref (Time.now ());
(* Some decision procedures handle every exception, including the interrupt that ends a
   goal's budget, and keep running alternatives after it. A goal still running shortly
   after its budget (at most 1 s) therefore ends the process after recording its timeout;
   the compiler starts a fresh process for the goals left. *)
val yugo_current = ref (NONE : (int * Time.time) option);
fun yugo_watchdog () =
  (OS.Process.sleep (Time.fromMilliseconds 100);
   case !yugo_current of
       SOME (i, stop) =>
         if Time.< (stop, Time.now ()) then
           (print ("YUGO-RESULT " ^ Int.toString i ^ " timeout HOL4 theorem budget exceeded\n");
            TextIO.flushOut TextIO.stdOut;
            Posix.Process.exit 0w3)
         else yugo_watchdog ()
     | NONE => yugo_watchdog ());
fun yugo_batch_until ms =
  (yugo_batch_deadline := Time.fromMilliseconds (LargeInt.fromInt ms);
   ignore (Thread.fork (yugo_watchdog, [])));
fun yugo_result i status reason =
  print ("YUGO-RESULT " ^ Int.toString i ^ " " ^ status ^ " " ^
         String.translate (fn #"\n" => " " | c => str c)
           (String.substring (reason, 0, Int.min (size reason, 1024))) ^ "\n");
fun yugo_prove i NONE _ _ = yugo_result i "failed" "HOL4 could not elaborate the generated goal"
  | yugo_prove i (SOME goal) tac ms =
    let
      val now = Time.now ()
      val left = if Time.< (now, !yugo_batch_deadline)
                 then LargeInt.toInt (Time.toMilliseconds (Time.- (!yugo_batch_deadline, now)))
                 else 0
      val budget = Int.min (ms, left)
    in
      if budget < 100 then yugo_result i "skipped" "HOL4 batch deadline reached"
      else
        let
          val _ = print ("YUGO-START " ^ Int.toString i ^ "\n")
          val grace = Int.max (250, Int.min (1000, budget div 20))
          val _ = yugo_current := SOME (i, Time.+ (Time.now (),
                                        Time.fromMilliseconds (LargeInt.fromInt (budget + grace))))
          val _ = yugo_goal_budget := budget
          val _ = yugo_goal_stop := SOME (Time.+ (Time.now (),
                                          Time.fromMilliseconds (LargeInt.fromInt budget)))
          val th = Timeout.apply (Time.fromMilliseconds (LargeInt.fromInt budget))
                     (fn () => TAC_PROOF (([], goal), tac)) ()
                   handle e => (yugo_current := NONE; raise e)
          val _ = yugo_current := NONE
          val name = "T" ^ Int.toString i
          val out = TextIO.openOut (name ^ ".tmp")
          val _ = Logging.raw_start_logging [] out
          val _ = Logging.export_thm th
          val _ = Logging.stop_logging ()
          (* The article holds the proof now; free its record for the goals that follow. *)
          val _ = Thm.delete_proof th
          val _ = OS.FileSys.rename {old = name ^ ".tmp", new = name ^ ".art"}
        in
          yugo_result i "proved" ""
        end
        handle Timeout.TIMEOUT _ => yugo_result i "timeout" "HOL4 theorem budget exceeded"
             | Interrupt => yugo_result i "timeout" "HOL4 theorem budget exceeded"
             | YugoExhausted reason =>
                 yugo_result i "timeout" ("HOL4 theorem budget exceeded: " ^ reason)
             | e => (Logging.stop_logging (); yugo_result i "failed" (General.exnMessage e))
    end;
