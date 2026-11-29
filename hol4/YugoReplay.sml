(* Runs in a fresh process. The user proof is read only as an OpenTheory article;
   its SML, object files, and serialized theory files are never loaded here. *)
val _ = load "OpenTheoryReader";
open HolKernel YugoArticle;
fun yugo_const_name (["HOL4", thy], name) = {Thy=thy, Name=name}
  (* The logger introduces fresh bijection constants under the type's namespace.
     Reconstruct them through the kernel's type-definition rule, in that theory;
     they are not axioms or installation-owned constants. *)
  | yugo_const_name (["HOL4", thy, tyop], "abs") = {Thy=thy, Name=tyop ^ ".abs"}
  | yugo_const_name (["HOL4", thy, tyop], "rep") = {Thy=thy, Name=tyop ^ ".rep"}
  | yugo_const_name ([], "=") = {Thy="min", Name="="}
  | yugo_const_name (["Unwanted"], "id") = {Thy="arithmetic", Name="NUMERAL"}
  | yugo_const_name name = const_name_in_map name;
fun yugo_type_name (["HOL4", thy], name) = {Thy=thy, Tyop=name}
  | yugo_type_name ([], "->") = {Thy="min", Tyop="fun"}
  | yugo_type_name ([], "bool") = {Thy="min", Tyop="bool"}
  | yugo_type_name name = tyop_name_in_map name;
fun yugo_audit th =
  let val (oracles, axioms) = Tag.dest_tag (tag th) in
    if List.all (fn name => name = "DISK_THM") oracles andalso null axioms
    then th else raise Fail "unapproved HOL4 oracle or axiom"
  end;
fun yugo_axiom net goal = yugo_audit (axiom_in_db net goal);
val yugo_reader = {
  define_tyop=define_tyop_in_thy,
  define_const=define_const_in_thy (fn name => name),
  axiom=yugo_axiom, const_name=yugo_const_name, tyop_name=yugo_type_name
};
fun yugo_replay article = Net.listItems (read_article article yugo_reader);
fun yugo_check thms expected =
  if List.exists (fn th => null (hyp th) andalso aconv (concl (yugo_audit th)) expected) thms
  then () else raise Fail "no independently replayed theorem proves the exact generated goal";
(* Per-goal verdicts for one replay process. Each line carries a nonce only the compiler
   and this compiler-written script know, so text printed while reading article data can
   never stand for a verdict. An article is read once, however many goals cite it. *)
val yugo_verdict_file = ref (NONE : TextIO.outstream option);
datatype yugo_read = YugoRead of thm list | YugoUnread of string;
val yugo_articles = ref ([] : (string * yugo_read) list);
fun yugo_verdict_line line =
  case !yugo_verdict_file of
      SOME out => (TextIO.output (out, line); TextIO.flushOut out)
    | NONE => let val out = TextIO.openOut "Verdicts.txt" in
                yugo_verdict_file := SOME out; TextIO.output (out, line); TextIO.flushOut out
              end;
fun yugo_article name =
  case List.find (fn (n, _) => n = name) (!yugo_articles) of
      SOME (_, YugoRead thms) => thms
    | SOME (_, YugoUnread message) => raise Fail message
    | NONE =>
      let val result = YugoRead (yugo_replay name)
                       handle e => YugoUnread (General.exnMessage e)
      in yugo_articles := (name, result) :: !yugo_articles; yugo_article name end;
fun yugo_verdict nonce i article goal =
  let
    val tag = nonce ^ "\t" ^ Int.toString i ^ "\t"
    fun clean s = String.translate (fn #"\n" => " " | #"\t" => " " | c => str c)
                    (String.substring (s, 0, Int.min (size s, 1024)))
  in
    (case goal of
         NONE => raise Fail "HOL4 could not elaborate the generated goal"
       | SOME g => yugo_check (yugo_article article) g;
     yugo_verdict_line (tag ^ "checked\n"))
    handle e => yugo_verdict_line (tag ^ "failed\t" ^ clean (General.exnMessage e) ^ "\n")
  end;
(* A reviewed goal's identity: its definition, serialized structurally (theory-qualified
   constants and types, de Bruijn bound variables) without the pretty-printer, bounded. *)
fun yugo_serialize limit tm =
  let
    val out = ref [] and used = ref 0
    fun emit s = (used := !used + size s;
                  if !used > limit then raise Fail "goal serialization exceeds its budget"
                  else out := s :: !out)
    fun ty t =
      if is_vartype t then emit ("'" ^ dest_vartype t)
      else let val {Thy, Tyop, Args} = dest_thy_type t in
             emit ("(" ^ Thy ^ "$" ^ Tyop); app (fn a => (emit " "; ty a)) Args; emit ")"
           end
    fun term bound t =
      case dest_term t of
          VAR (n, a) =>
            (case List.find (fn (v, _) => v ~~ t) (ListPair.zip (bound, List.tabulate (length bound, I))) of
                 SOME (_, i) => emit ("#" ^ Int.toString i)
               | NONE => (emit ("v" ^ n ^ ":"); ty a))
        | CONST {Thy, Name, Ty} => (emit ("c" ^ Thy ^ "$" ^ Name ^ ":"); ty Ty)
        | COMB (f, x) => (emit "("; term bound f; emit " "; term bound x; emit ")")
        | LAMB (v, b) => (emit "\\"; ty (type_of v); emit "."; term (v :: bound) b)
  in term [] tm; String.concat (rev (!out)) end;
fun yugo_serialize_equation limit (l, r) =
  yugo_serialize limit l ^ " = " ^ yugo_serialize limit r;
fun yugo_goal_digest_source file goal thms =
  let
    val definition =
      case List.find (fn th => is_eq (concl th) andalso lhs (concl th) ~~ goal) thms of
          SOME th => rhs (concl th)
        | NONE => raise Fail "no replayed definition of the reviewed goal"
    val out = TextIO.openOut file
  in
    TextIO.output (out, yugo_serialize_equation (16 * 1024 * 1024) (goal, definition));
    TextIO.closeOut out
  end;
(* Verdict for a theorem with no reviewed goal: its own article must replay to exactly one
   audited theorem without hypotheses, whose statement is serialized for the pin. *)
fun yugo_theorem_verdict nonce i article file =
  let
    val tag = nonce ^ "\t" ^ Int.toString i ^ "\t"
    fun clean s = String.translate (fn #"\n" => " " | #"\t" => " " | c => str c)
                    (String.substring (s, 0, Int.min (size s, 1024)))
  in
    (case map yugo_audit (yugo_article article) of
         [th] =>
           if null (hyp th) then
             let val out = TextIO.openOut file in
               TextIO.output (out, yugo_serialize (16 * 1024 * 1024) (concl th));
               TextIO.closeOut out
             end
           else raise Fail "the replayed theorem has hypotheses"
       | _ => raise Fail "the theorem's article does not replay to exactly one theorem";
     yugo_verdict_line (tag ^ "checked\n"))
    handle e => yugo_verdict_line (tag ^ "failed\t" ^ clean (General.exnMessage e) ^ "\n")
  end;
