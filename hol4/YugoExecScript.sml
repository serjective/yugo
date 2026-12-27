open HolKernel Parse boolLib bossLib;
open arithmeticTheory listTheory integerTheory wordsTheory integer_wordTheory;
val _ = new_theory "YugoExec";

(* Exhaustion is absence of an evaluation result, never a runtime trap. *)
val _ = Datatype `ygx_result = YgxOk 'a | YgxTrap num | YgxExhausted`;
val ygx_bind_def = Define `ygx_bind r k = case r of
    YgxOk a => k a | YgxTrap t => YgxTrap t | YgxExhausted => YgxExhausted`;
val ygx_bind_ok = store_thm ("ygx_bind_ok",
    ``!a k. ygx_bind (YgxOk a) k = k a``, simp [ygx_bind_def]);
val ygx_initialized_def = Define `ygx_initialized slot = case slot of
    SOME value => YgxOk value | NONE => YgxTrap 9`;
val ygx_bool_eq_def = Define `ygx_bool_eq a b = (a = b)`;
val ygx_bool_xor_def = Define `ygx_bool_xor a b = (a <> b)`;
val ygx_bool_and_def = Define `ygx_bool_and a b = (a /\ b)`;
val ygx_bool_or_def = Define `ygx_bool_or a b = (a \/ b)`;
val ygx_bool_not_def = Define `ygx_bool_not a = ~a`;
val ygx_value_def = Define `ygx_value signed (x:'a word) = if signed then w2i x else &(w2n x)`;
val ygx_fits_def = Define `ygx_fits signed n (x:int) =
    if signed then -(2 ** (n-1)) <= x /\ x < 2 ** (n-1)
    else 0 <= x /\ x < 2 ** n`;
val ygx_checked_def = Define `ygx_checked signed checked (x:int) : 'a word ygx_result =
    if ~checked \/ ygx_fits signed (dimindex(:'a)) x then YgxOk (i2w x) else YgxTrap 1`;
val ygx_add_def = Define `ygx_add s c (a:'a word) (b:'a word) : 'a word ygx_result = ygx_checked s c (ygx_value s a + ygx_value s b)`;
val ygx_sub_def = Define `ygx_sub s c (a:'a word) (b:'a word) : 'a word ygx_result = ygx_checked s c (ygx_value s a - ygx_value s b)`;
val ygx_mul_def = Define `ygx_mul s c (a:'a word) (b:'a word) : 'a word ygx_result = ygx_checked s c (ygx_value s a * ygx_value s b)`;
val ygx_neg_def = Define `ygx_neg s c (a:'a word) : 'a word ygx_result = ygx_checked s c (-ygx_value s a)`;
val ygx_quot_def = Define `ygx_quot (a:int) b =
    if (a < 0) <> (b < 0) then -(&(Num (ABS a) DIV Num (ABS b)))
    else &(Num (ABS a) DIV Num (ABS b))`;
val ygx_divrem_def = Define `ygx_divrem remainder s (a:'a word) (b:'a word) : 'a word ygx_result =
    let x = ygx_value s a; y = ygx_value s b in
    if y = 0 then YgxTrap 2 else
    let q = ygx_quot x y in
    if ygx_fits s (dimindex(:'a)) q then YgxOk (i2w (if remainder then x - q*y else q))
    else YgxTrap 1`;
val ygx_cast_def = Define `ygx_cast s t checked (a:'a word) : 'b word ygx_result =
    let x = ygx_value s a in
    if ~checked \/ ygx_fits t (dimindex(:'b)) x then YgxOk (i2w x) else YgxTrap 3`;
val ygx_shift_def = Define `ygx_shift right s count_signed (a:'a word) (b:'b word) : 'a word ygx_result =
    let k = ygx_value count_signed b in
    if 0 <= k /\ k < &(dimindex(:'a)) then
      YgxOk (if right then (if s then a >> Num k else a >>> Num k) else a << Num k)
    else YgxTrap 4`;
(* Counts are natural numbers until the generated conversion to the target Int. *)
val ygx_leading_zeros_def = Define `ygx_leading_zeros (x:'a word) =
    if x = 0w then dimindex(:'a) else dimindex(:'a) - 1 - bit$LOG2 (w2n x)`;
val ygx_trailing_zeros_def = Define `ygx_trailing_zeros (x:'a word) =
    ygx_leading_zeros (word_reverse x)`;
(* Append the next byte at the low end. The result width fixes the read size. *)
val ygx_bytes_word_def = Define `ygx_bytes_word (bs:word8 list) : 'a word =
    FOLDL (\acc b. (acc @@ b):'a word) 0w bs`;
val ygx_byte_swap_def = Define `ygx_byte_swap (x:'a word) : 'a word =
    ygx_bytes_word (GENLIST (\i. (w2w (x >>> (8*i)):word8)) (dimindex(:'a) DIV 8))`;
val ygx_load_bytes_def = Define `ygx_load_bytes big (xs:word8 list) (at:int) : 'a word ygx_result =
    let n = dimindex(:'a) DIV 8 in
    if 0 <= at /\ at + &n <= &(LENGTH xs) then
      let bs = TAKE n (DROP (Num at) xs) in
      YgxOk (ygx_bytes_word (if big then bs else REVERSE bs))
    else YgxTrap 5`;
val ygx_get_def = Define `ygx_get xs (i:int) =
    if 0 <= i /\ i < &(LENGTH xs) then YgxOk (EL (Num i) xs) else YgxTrap 5`;
val ygx_set_def = Define `ygx_set xs (i:int) x =
    if 0 <= i /\ i < &(LENGTH xs) then YgxOk (LUPDATE x (Num i) xs) else YgxTrap 5`;
val ygx_span_count_def = Define `ygx_span_count xs : word64 = n2w (LENGTH xs)`;
val ygx_slice_read_def = Define `ygx_slice_read xs (start:int) (count:int) =
    if 0 <= start /\ start <= &(LENGTH xs) /\ 0 <= count /\ count <= &(LENGTH xs) - start
    then YgxOk (TAKE (Num count) (DROP (Num start) xs)) else YgxTrap 5`;
val ygx_span_range_def = Define `ygx_span_range xs = (0:num, LENGTH xs)`;
val ygx_span_range_count_def = Define `ygx_span_range_count ((start,count):num # num) : word64 = n2w count`;
val ygx_span_index_def = Define `ygx_span_index ((start,count):num # num) (index:int) =
    if 0 <= index /\ index < &count then YgxOk (&start + index) else YgxTrap 5`;
val ygx_split_span_def = Define `ygx_split_span ((start,count):num # num) (index:int) =
    if 0 <= index /\ index <= &count then
      YgxOk ((start, Num index), (start + Num index, count - Num index)) else YgxTrap 5`;
val ygx_span_contents_def = Define `ygx_span_contents xs ((start,count):num # num) =
    TAKE count (DROP start xs)`;
val ygx_write_span_def = Define `ygx_write_span xs ((start,count):num # num) ys =
    TAKE start xs ++ ys ++ DROP (start + count) xs`;
val ygx_shift_span_def = Define `ygx_shift_span ((start,count):num # num) ((offset,extent):num # num) =
    (start + offset, extent)`;
val ygx_fixed_region_def = Define `ygx_fixed_region (size:num) (alignment:num) : num # num # num =
    if 32 <= size /\ 8 <= alignment then (32, size, alignment) else (0, 0, 0)`;
val ygx_fixed_remaining_def = Define `ygx_fixed_remaining ((cursor,limit,align):num # num # num)
    : word64 = n2w (limit - cursor)`;
val ygx_fixed_allocate_def = Define `ygx_fixed_allocate ((cursor,limit,align):num # num # num)
    (size:num) (alignment:num) =
    let start = ((cursor + alignment - 1) DIV alignment) * alignment in
    let next = start + size in
    if 0 < alignment /\ alignment <= align /\ next <= limit then ((next, limit, align), T)
    else ((cursor, limit, align), F)`;
val ygx_fixed_frozen_def = Define `ygx_fixed_frozen ((cursor,limit,align):num # num # num) =
    (limit = 0 /\ align <> 0)`;
val ygx_fixed_freeze_def = Define `ygx_fixed_freeze ((cursor,limit,align):num # num # num)
    : num # num # num = (cursor, 0, align)`;
val ygx_fixed_sub_region_def = Define `ygx_fixed_sub_region (parent:num # num # num) =
    let (scratch, fits) = ygx_fixed_allocate parent 64 8 in
    SOME ((if fits then scratch else (0, 0, 0)), parent)`;
val ygx_sub_region_chunk_def = Define `ygx_sub_region_chunk
    (owner:((num # num # num) # (num # num # num)) option) =
    case owner of SOME (chunk, saved) => chunk | NONE => (0, 0, 0)`;
val ygx_sub_region_with_chunk_def = Define `ygx_sub_region_with_chunk
    (owner:((num # num # num) # (num # num # num)) option) (chunk:num # num # num) =
    case owner of SOME (old, saved) => SOME (chunk, saved) | NONE => NONE`;
val ygx_fixed_close_sub_region_def = Define `ygx_fixed_close_sub_region (parent:num # num # num)
    (owner:((num # num # num) # (num # num # num)) option) =
    case owner of SOME (chunk, saved) => saved | NONE => parent`;
val ygx_take_allocation_def = Define `ygx_take_allocation (outcomes:bool list) =
    case outcomes of [] => (F, []) | allowed::rest => (allowed, rest)`;
val ygx_try_growable_region_def = Define `ygx_try_growable_region (requested:int) outcomes
    : ((num # num # num) # num) option # bool list =
    if requested > 4611686018427387903 then (NONE, outcomes) else
    let capacity = MAX (Num requested) 64 in
    let (allowed, rest) = ygx_take_allocation outcomes in
    ((if allowed then SOME ((64, capacity + 64, 16), capacity * 2) else NONE), rest)`;
val ygx_growable_allocate_def = Define `ygx_growable_allocate (region:(num # num # num) # num)
    (size:num) (alignment:num) outcomes =
    let (within, fits) = ygx_fixed_allocate (FST region) size alignment in
    let step = SND region in
    if fits then ((within, step), T, outcomes) else
    let capacity = MAX size step in
    let chunk_alignment = MAX alignment 16 in
    if size <= 4611686018427387904 /\ capacity + MAX 32 chunk_alignment <= 9223372036854775807 then
      let (allowed, rest) = ygx_take_allocation outcomes in
      if allowed then
        let next = if step < 1048576 then step * 2 else step in
        (((size, capacity, chunk_alignment), next), T, rest)
      else (region, F, rest)
    else (region, F, outcomes)`;
val ygx_monotone_def = Define `ygx_monotone f =
    !(n:num) (m:num) r. n <= m /\ r <> YgxExhausted /\ f n = r ==> f m = r`;
val ygx_approx_def = Define `ygx_approx a b = (a = YgxExhausted \/ a = b)`;
val ygx_approx_refl = store_thm ("ygx_approx_refl", ``!a. ygx_approx a a``,
    simp [ygx_approx_def]);
val ygx_approx_bind = store_thm ("ygx_approx_bind",
    ``!a b k l. ygx_approx a b /\ (!x. ygx_approx (k x) (l x)) ==>
       ygx_approx (ygx_bind a k) (ygx_bind b l)``,
    Cases_on `a` >> rw [ygx_approx_def, ygx_bind_def] >> fs [ygx_bind_def]);
val ygx_monotone_of_approx = store_thm ("ygx_monotone_of_approx",
    ``!f. (!(n:num) m. n <= m ==> ygx_approx (f n) (f m)) ==> ygx_monotone f``,
    rw [ygx_approx_def, ygx_monotone_def] >> metis_tac []);
val ygx_runs_def = Define `ygx_runs f a = ?(n:num). f n = YgxOk a`;
val ygx_total_refines_def = Define `ygx_total_refines f pre post =
    !i. pre i ==> ?a. ygx_runs (\n. f n i) a /\ post i a`;
val ygx_runs_deterministic = store_thm ("ygx_runs_deterministic",
    ``!f a b. ygx_monotone f /\ ygx_runs f a /\ ygx_runs f b ==> a = b``,
    rw [ygx_monotone_def, ygx_runs_def] >>
    metis_tac [LESS_EQ_REFL, LESS_EQ_CASES, DB.fetch "YugoExec" "ygx_result_11", DB.fetch "YugoExec" "ygx_result_distinct"]);
(* Completion rules preserve successful evaluation and hide its depth. *)
val ygx_runs_const = store_thm ("ygx_runs_const",
    ``!r a. ygx_runs (\n. r) a <=> r = YgxOk a``, simp [ygx_runs_def]);
val ygx_runs_succ = store_thm ("ygx_runs_succ",
    ``!f a. f 0 = YgxExhausted ==>
       (ygx_runs f a <=> ygx_runs (\n. f (SUC n)) a)``,
    rw [ygx_runs_def] >> eq_tac >> rw [] >-
      (Cases_on `n` >> fs [] >> metis_tac []) >> metis_tac []);
val ygx_monotone_const = store_thm ("ygx_monotone_const",
    ``!r. ygx_monotone (\n. r)``, simp [ygx_monotone_def]);
val ygx_approx_of_monotone = store_thm ("ygx_approx_of_monotone",
    ``!f n m. ygx_monotone f /\ n <= m ==> ygx_approx (f n) (f m)``,
    rw [ygx_monotone_def, ygx_approx_def] >> metis_tac []);
val ygx_monotone_bind = store_thm ("ygx_monotone_bind",
    ``!f g. ygx_monotone f /\ (!a. ygx_monotone (\n. g n a)) ==>
       ygx_monotone (\n. ygx_bind (f n) (g n))``,
    rpt strip_tac >> match_mp_tac ygx_monotone_of_approx >> rw [] >>
    match_mp_tac ygx_approx_bind >>
    fs [ygx_monotone_def, ygx_approx_def] >> metis_tac []);
val ygx_monotone_if = store_thm ("ygx_monotone_if",
    ``!c f g. ygx_monotone f /\ ygx_monotone g ==>
       ygx_monotone (\n. if c then f n else g n)``,
    Cases_on `c` >> simp [ETA_AX]);
val ygx_monotone_ok = store_thm ("ygx_monotone_ok",
    ``!f n m a. ygx_monotone f /\ n <= m /\ f n = YgxOk a ==> f m = YgxOk a``,
    rw [ygx_monotone_def] >>
    metis_tac [DB.fetch "YugoExec" "ygx_result_distinct"]);
val ygx_runs_bind = store_thm ("ygx_runs_bind",
    ``!f g b. ygx_monotone f /\ (!a. ygx_monotone (\n. g n a)) ==>
       (ygx_runs (\n. ygx_bind (f n) (g n)) b <=>
        ?a. ygx_runs f a /\ ygx_runs (\n. g n a) b)``,
    rw [ygx_runs_def] >> eq_tac >-
      (rw [] >> Cases_on `f n` >> fs [ygx_bind_def] >> metis_tac []) >>
    rw [] >> qexists_tac `MAX n n'` >>
    `n <= MAX n n' /\ n' <= MAX n n'` by simp [MAX_LE] >>
    `f (MAX n n') = YgxOk a` by metis_tac [ygx_monotone_ok] >>
    `g (MAX n n') a = YgxOk b` by
      (first_x_assum (mp_tac o Q.SPEC `a`) >>
       PURE_REWRITE_TAC [ygx_monotone_def] >> BETA_TAC >>
       disch_then (mp_tac o Q.SPECL [`n'`, `MAX n n'`, `YgxOk b`]) >>
       ASM_SIMP_TAC (srw_ss()) []) >>
    ASM_SIMP_TAC (srw_ss()) [ygx_bind_def]);
val ygx_runs_if = store_thm ("ygx_runs_if",
    ``!c f g a. ygx_runs (\n. if c then f n else g n) a <=>
       if c then ygx_runs f a else ygx_runs g a``, Cases_on `c` >> simp [ETA_AX]);
val _ = export_theory();
