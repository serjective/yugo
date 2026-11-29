import Yugo.Masks

/-!
Automation for certificates of compiler-generated verification conditions.

Statements are printed from the SMT encoding: machine integers are `Int`, and bitwise
operators convert through `BitVec.ofInt` and back through `toNat`. `yugo_bv_nat` turns
those conversions into `Nat`/`Int` arithmetic that `grind` and `omega` understand.
-/

namespace Yugo

attribute [yugo_bits] BitVec.toNat_and BitVec.toNat_or BitVec.toNat_xor BitVec.toNat_ofInt
  BitVec.ushiftRight_eq' BitVec.toNat_ushiftRight BitVec.shiftLeft_eq' BitVec.toNat_shiftLeft
  Nat.shiftRight_eq_div_pow Nat.shiftLeft_eq

open Lean Meta in
/-- Prop-valued arguments of non-Prop applications in `e`, up to four. -/
partial def propArguments (e : Expr) (found : Array Expr) : MetaM (Array Expr) := do
  match e with
  | .app .. =>
    let mut found := found
    let args := e.getAppArgs
    if !e.hasLooseBVars && !(← isProp e) then
      for arg in args do
        if found.size < 4 && !arg.hasLooseBVars && !found.contains arg &&
            !arg.isConstOf ``True && !arg.isConstOf ``False then
          if ← isProp arg then
            found := found.push arg
    found ← propArguments e.getAppFn found
    for arg in args do
      found ← propArguments arg found
    return found
  | .forallE _ d b _ | .lam _ d b _ => propArguments b (← propArguments d found)
  | .letE _ t v b _ => propArguments b (← propArguments v (← propArguments t found))
  | .mdata _ b | .proj _ _ b => propArguments b found
  | _ => return found

open Lean Elab Tactic Meta in
/-- Case-split on Prop-valued atoms passed to non-Prop applications, such as a Bool
field given to an uninterpreted specification function. Bounded to four atoms. -/
elab "yugo_cases_props" : tactic => do
  let goal ← getMainGoal
  let atoms ← goal.withContext do
    let mut found := #[]
    found ← propArguments (← instantiateMVars (← goal.getType)) found
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        found ← propArguments (← instantiateMVars decl.type) found
        if let some value := decl.value? then
          found ← propArguments (← instantiateMVars value) found
    return found
  for atom in atoms do
    let term ← goal.withContext (Term.exprToSyntax atom)
    evalTactic (← `(tactic| by_cases $(mkIdent `yugo_case) : $term))

open Lean Meta in
/-- Integer products `x * y` in `e` with neither factor a numeral, up to eight. -/
partial def intProducts (e : Expr) (found : Array (Expr × Expr)) :
    MetaM (Array (Expr × Expr)) := do
  let mut found := found
  if e.isAppOfArity ``HMul.hMul 6 && !e.hasLooseBVars && found.size < 8 then
    let args := e.getAppArgs
    if args[0]!.isConstOf ``Int then
      let x := args[4]!
      let y := args[5]!
      if (← getIntValue? x).isNone && (← getIntValue? y).isNone &&
          !found.any (fun (a, b) => a == x && b == y) then
        found := found.push (x, y)
  match e with
  | .app f a => intProducts a (← intProducts f found)
  | .forallE _ d b _ | .lam _ d b _ => intProducts b (← intProducts d found)
  | .letE _ t v b _ => intProducts b (← intProducts v (← intProducts t found))
  | .mdata _ b | .proj _ _ b => intProducts b found
  | _ => return found

open Lean Meta in
/-- Numeral bounds on `x` stated by hypotheses `k ≤ x`, `x ≤ k`, `k < x` or `x < k`. -/
def intBounds (x : Expr) : MetaM (Option Int × Option Int) := do
  let mut lower : Option Int := none
  let mut upper : Option Int := none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then
      continue
    let ty ← instantiateMVars decl.type
    let some (strict, a, b) :=
      (if ty.isAppOfArity ``LE.le 4 then some (false, ty.appFn!.appArg!, ty.appArg!)
       else if ty.isAppOfArity ``LT.lt 4 then some (true, ty.appFn!.appArg!, ty.appArg!)
       else none) | continue
    if a == x then
      if let some k ← getIntValue? b then
        let k := if strict then k - 1 else k
        upper := some (match upper with | some u => min u k | none => k)
    if b == x then
      if let some k ← getIntValue? a then
        let k := if strict then k + 1 else k
        lower := some (match lower with | some l => max l k | none => k)
  return (lower, upper)

open Lean Elab Tactic Meta in
/-- For each integer product `x * y` whose factors have nonnegative numeral bounds in the
hypotheses, adds `lx * ly ≤ x * y` and `x * y ≤ ux * uy` (`Int.mul_le_mul`), so linear
automation can carry machine-integer ranges across a multiplication. -/
elab "yugo_products" : tactic => do
  let goal ← getMainGoal
  let products ← goal.withContext do
    let mut found := #[]
    found ← intProducts (← instantiateMVars (← goal.getType)) found
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        found ← intProducts (← instantiateMVars decl.type) found
    let mut bounded := #[]
    for (x, y) in found do
      let (some lx, some ux) ← intBounds x | continue
      let (some ly, some uy) ← intBounds y | continue
      if 0 ≤ lx && 0 ≤ ly then
        bounded := bounded.push (← Term.exprToSyntax x, ← Term.exprToSyntax y, lx, ux, ly, uy)
    return bounded
  let num (k : Int) : TSyntax `num := Syntax.mkNumLit (toString k)
  for (x, y, lx, ux, ly, uy) in products do
    evalTactic (← `(tactic| have : ($(num (lx * ly)) : Int) ≤ $x * $y :=
      (show ($(num lx) : Int) * $(num ly) ≤ $x * $y from
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega))))
    evalTactic (← `(tactic| have : $x * $y ≤ ($(num (ux * uy)) : Int) :=
      (show $x * $y ≤ ($(num ux) : Int) * $(num uy) from
        Int.mul_le_mul (by omega) (by omega) (by omega) (by omega))))

open Lean Elab Tactic Meta in
/-- Case-splits free variables whose type is a compiler-generated datatype (an inductive
with 2–16 constructors declared under `YugoCert`, `YugoGoals` or `YugoExport`), at most
two, so constructor testers and tag computations become concrete. -/
elab "yugo_cases_data" : tactic => do
  let goal ← getMainGoal
  let vars ← goal.withContext do
    let mut vars := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet || vars.size ≥ 2 then
        continue
      let ty ← whnfR (← instantiateMVars decl.type)
      let .const name _ := ty.getAppFn | continue
      unless [`YugoCert, `YugoGoals, `YugoExport].contains name.getRoot do
        continue
      let some (.inductInfo info) := (← getEnv).find? name | continue
      if 2 ≤ info.ctors.length && info.ctors.length ≤ 16 then
        vars := vars.push decl.fvarId
    return vars
  for v in vars do
    let mut next := #[]
    for g in ← getGoals do
      let subgoals ← g.cases v
      next := next ++ subgoals.map (·.mvarId)
    setGoals next.toList

open Lean Elab Tactic Meta in
/-- Clears hypotheses that quantify over data, such as specification equations, keeping
implications and ground facts. Proof hints in the source (lemma calls, assertions) often
leave every needed fact ground, and instantiating the quantified equations only feeds
automation ever larger unfoldings. -/
elab "yugo_ground" : tactic => do
  let goal ← getMainGoal
  let targets ← goal.withContext do
    let mut targets := #[]
    for decl in ← getLCtx do
      if decl.isImplementationDetail || decl.isLet then
        continue
      let ty ← instantiateMVars decl.type
      if let .forallE _ domain _ _ := ty then
        unless ← isProp domain do
          if ← isProp ty then
            targets := targets.push decl.fvarId
    return targets
  replaceMainGoal [← goal.tryClearMany targets]

open Lean Elab Tactic Meta in
/-- Fueled specifications: each hypothesis
`∀ f xs, g f xs = g Fuel.fuel_zero xs` of a compiler-generated `Fuel` rewrites every
hypothesis and the goal, so all applications of `g` meet at the bottom fuel and the
definition becomes a plain recursive equation. Fails when there is no such hypothesis. -/
elab "yugo_fuel" : tactic => withMainContext do
  let mut names : Array Ident := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet then
      continue
    let irrelevance ← forallTelescope (← instantiateMVars decl.type) fun xs body => do
      if xs.size == 0 then
        return false
      let fuel ← whnfR (← inferType xs[0]!)
      let .const name _ := fuel.getAppFn | return false
      unless [`YugoCert, `YugoGoals, `YugoExport].contains name.getRoot &&
          name.components.getLast? == some `Fuel do
        return false
      let some (_, lhs, rhs) := body.eq? | return false
      return lhs.getAppFn.isFVar && lhs.getAppFn == rhs.getAppFn && lhs.getAppNumArgs > 0 &&
        lhs.getAppNumArgs == rhs.getAppNumArgs && lhs.getAppArgs[0]! == xs[0]! &&
        rhs.getAppArgs[0]!.isConstOf (name ++ `fuel_zero)
    unless irrelevance do
      continue
    let name := Name.mkSimple s!"yugo_fuel_{names.size}"
    let (_, goal) ← (← (← getMainGoal).assert name decl.type (mkFVar decl.fvarId)).intro1P
    replaceMainGoal [goal]
    names := names.push (mkIdent name)
  if names.isEmpty then
    throwError "yugo_fuel: no fuel-irrelevance hypothesis"
  let lemmas ← names.mapM fun name => `(Lean.Parser.Tactic.simpLemma| $name:ident)
  withMainContext do
    evalTactic (← `(tactic| simp only [$lemmas,*, forall_const] at *))

/-- Rewrite BitVec conversions and literal masks into arithmetic. Statements name shared
subterms by equations (`ℓ = …`); substituting them first exposes patterns such as
`(x &&& y).toNat` to the rewrite lemmas. -/
macro "yugo_bv_nat" : tactic =>
  `(tactic| (try subst_vars
             simp (config := { zetaDelta := true }) only [yugo_bits] at *
             try simp only [yugo_masks] at *))

/-- As `yugo_bv_nat`, then normalize numerals (for example `255 % 2 ^ 16`) with the
default simp set so literal masks match. -/
macro "yugo_bv_nat_full" : tactic =>
  `(tactic| (try subst_vars
             simp (config := { zetaDelta := true }) only [yugo_bits] at *
             try simp [yugo_masks] at *))

open Lean Meta in
/-- The integer `t` of each ground read `f (o + t)` in `e`, such as a sequence element
`elements (offset + i)`, up to eight; `f` is a variable or a generated selector. -/
partial def indexTerms (e : Expr) (found : Array Expr) : MetaM (Array Expr) := do
  if found.size ≥ 8 then
    return found
  match e with
  | .app .. =>
    let mut found := found
    let fn := e.getAppFn
    let args := e.getAppArgs
    let reader := fn.isFVar || (fn.isConst &&
      [`YugoCert, `YugoGoals, `YugoExport].contains fn.constName!.getRoot)
    if reader && !e.hasLooseBVars then
      let last := args.back!
      if last.isAppOfArity ``HAdd.hAdd 6 && (last.getArg! 0).isConstOf ``Int then
        let t := last.getArg! 5
        if !found.contains t then
          found := found.push t
    found ← indexTerms fn found
    for arg in args do
      found ← indexTerms arg found
    return found
  | .forallE _ d b _ | .lam _ d b _ => indexTerms b (← indexTerms d found)
  | .letE _ t v b _ => indexTerms b (← indexTerms v (← indexTerms t found))
  | .mdata _ b | .proj _ _ b => indexTerms b found
  | _ => return found

/-- Leading integer binders of `type`, skipping `True` premises, counted up to three. -/
partial def integerBinders (type : Lean.Expr) (count : Nat := 0) : Nat :=
  match type.consumeMData with
  | .forallE _ d b _ =>
    if d.isConstOf ``True && !b.hasLooseBVars then integerBinders b count
    else if d.isConstOf ``Int && count < 3 then integerBinders b (count + 1)
    else count
  | _ => count

/-- `proof : type` applied to the integers `args` in order, passing `True.intro` for the
`True` premises between them. -/
partial def applyIntegers (proof type : Lean.Expr) :
    List Lean.Expr → Option (Lean.Expr × Lean.Expr)
  | [] => some (proof, type)
  | t :: rest =>
    match type.consumeMData with
    | .forallE _ d b _ =>
      if d.isConstOf ``True && !b.hasLooseBVars then
        applyIntegers (.app proof (.const ``True.intro [])) b (t :: rest)
      else if d.isConstOf ``Int then
        applyIntegers (.app proof t) (b.instantiate1 t) rest
      else
        none
    | _ => none

open Lean Meta in
/-- Instances of the integer quantifiers in `proof : type` at `terms` (and, for one
binder, at their neighbours): a quantifier `∀ (i : Int) [(j : Int)], …` directly, under at
most `depth` premises (`P → …`, kept as premises), or inside at most `conjuncts` nested
conjunctions. Returns (value, type) pairs. -/
partial def integerInstances (proof type : Expr) (terms : Array Expr) (depth : Nat)
    (conjuncts : Nat := 64) : MetaM (Array (Expr × Expr)) := do
  let type := type.consumeMData
  if let some (left, right) := type.and? then
    -- Paths are long conjunction chains: they get their own budget.
    if conjuncts == 0 then
      return #[]
    let a ← integerInstances (mkApp3 (mkConst ``And.left) left right proof) left terms depth
      (conjuncts - 1)
    let b ← integerInstances (mkApp3 (mkConst ``And.right) left right proof) right terms depth
      (conjuncts - 1)
    return a ++ b
  let .forallE name domain body _ := type | return #[]
  let arity := integerBinders type
  if arity == 1 || arity == 2 then
    -- A one-binder fact is also tried at the neighbours of each read index (sortedness
    -- relates s[k] to s[k - 1] for a k the goal itself may not read).
    let mut single := terms
    if arity == 1 then
      for t in terms do
        single := single.push (← mkAppM ``HAdd.hAdd #[t, toExpr (1 : Int)])
        single := single.push (← mkAppM ``HSub.hSub #[t, toExpr (1 : Int)])
    let tuples : Array (List Expr) :=
      if arity == 1 then single.map ([·])
      else terms.foldl (fun acc a => acc ++ terms.map ([a, ·])) #[]
    return tuples.filterMap (applyIntegers proof type ·)
  if arity != 0 || body.hasLooseBVars || depth == 0 || !(← isProp domain) then
    return #[]
  withLocalDeclD name domain fun premise => do
    let inner ← integerInstances (mkApp proof premise) body terms (depth - 1) conjuncts
    inner.mapM fun (value, result) => do
      return (← mkLambdaFVars #[premise] value, ← mkForallFVars #[premise] result)

open Lean Elab Tactic Meta in
/-- The index-set strategy for element reads: integer quantifiers in the hypotheses
(`integerInstances`) are instantiated at the integers the context reads elements at
(`indexTerms`), at most 256 instances. `grind` infers patterns from arithmetic-normalized
hypotheses, which miss reads such as `a (o + i)` against a goal's `a (o + x)`. Fails when
it adds nothing. -/
elab "yugo_indices" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut terms ← indexTerms (← instantiateMVars (← goal.getType)) #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      terms ← indexTerms (← instantiateMVars decl.type) terms
  if terms.isEmpty then
    throwError "yugo_indices: no element reads"
  let mut added : Array Hypothesis := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail || decl.isLet || added.size ≥ 256 then
      continue
    let type ← instantiateMVars decl.type
    unless ← isProp type do
      continue
    for (value, result) in ← integerInstances decl.toExpr type terms 4 do
      if added.size < 256 then
        added := added.push { userName := `yugo_index, type := result, value := value }
  if added.isEmpty then
    throwError "yugo_indices: no quantified hypothesis over integers"
  let (_, goal) ← goal.assertHypotheses added
  replaceMainGoal [goal]

/-- Applying a conditional function: statements print arrays merged at a join as
`if c then f else g`, and their reads as applications of it. -/
theorem ite_app {α β : Sort _} (c : Prop) [Decidable c] (f g : α → β) (x : α) :
    (if c then f else g) x = if c then f x else g x := by
  by_cases h : c <;> simp [h]

open Lean Meta in
/-- Closed subterms of `e` of type `type`, up to eight, skipping duplicates. -/
partial def termsOfType (type e : Expr) (found : Array Expr) : MetaM (Array Expr) := do
  if found.size ≥ 8 || e.hasLooseBVars then
    return found
  let mut found := found
  match e with
  | .app .. | .fvar .. | .const .. =>
    if !found.contains e then
      if let some t ← observing? (inferType e) then
        if (← instantiateMVars t) == type then
          found := found.push e
    if e.isApp then
      for part in e.getAppArgs.push e.getAppFn do
        found ← termsOfType type part found
    return found
  | .forallE _ d b _ | .lam _ d b _ => termsOfType type b (← termsOfType type d found)
  | .letE _ t v b _ => termsOfType type b (← termsOfType type v (← termsOfType type t found))
  | .mdata _ b | .proj _ _ b => termsOfType type b found
  | _ => return found

open Lean Elab Tactic Meta in
/-- An existential goal `∃ x, P x`: tries each closed term of x's type in the context (up
to eight) as the witness and closes the rest with `grind`. Statements of contracts such as
`∃ created, result == .some(created) ∧ …` name their witness only inside other terms. -/
elab "yugo_exists" : tactic => withMainContext do
  let target ← whnfR (← instantiateMVars (← getMainTarget))
  unless target.isAppOfArity ``Exists 2 do
    throwError "yugo_exists: the goal is not an existential"
  let type ← instantiateMVars (target.getArg! 0)
  let mut candidates := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      candidates ← termsOfType type decl.toExpr candidates
      candidates ← termsOfType type (← instantiateMVars decl.type) candidates
  let saved ← saveState
  for candidate in candidates do
    saved.restore
    let witness ← Term.exprToSyntax candidate
    let closed ← withCurrHeartbeats <|
      tryCatchRuntimeEx (do evalTactic (← `(tactic| (refine ⟨$witness, ?_⟩; grind))); pure true)
        (fun _ => pure false)
    if closed then
      return
  saved.restore
  throwError "yugo_exists: no witness among {candidates.size} candidates"

open Lean Elab Tactic in
/-- Fixed automation for compiler-generated certificates. Each alternative starts from the
same state with its own heartbeat budget, a sixteenth of `maxHeartbeats` (the checker sets
the theorem's total to sixteen times the configured budget), so one that exhausts
heartbeats or recursion depth does not keep the later ones from running (`first` would
stop at it) and their sum stays within the theorem's budget. Failure is reported with the
first alternative's error (plain `grind`), never admitted. -/
elab "yugo_cert" : tactic => do
  let alternatives : Array (TSyntax `tactic) := #[
    ← `(tactic| (intros; grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_fuel; grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_exists)),
    ← `(tactic| (intros; (try subst_vars); simp only [Yugo.ite_app] at *; grind)),
    ← `(tactic| (intros; yugo_bv_nat; grind)),
    ← `(tactic| (intros; yugo_bv_nat_full; grind)),
    ← `(tactic| (intros; yugo_bv_nat; yugo_cases_props <;> grind)),
    ← `(tactic| (intros; yugo_bv_nat_full; yugo_cases_props <;> grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_products; grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_cases_data <;> first | (simp_all; done) | grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_ground; grind)),
    ← `(tactic| (intros; (try subst_vars); yugo_ground; simp_all; done)),
    ← `(tactic| (intros; simp_all <;> grind)),
    ← `(tactic| (intros; (try subst_vars); (try simp only [Yugo.ite_app] at *); yugo_indices; grind (splits := 24)))]
  let budget := (← readThe Core.Context).maxHeartbeats / 16
  let saved ← saveState
  let mut failure : Option Exception := none
  for alternative in alternatives do
    saved.restore
    let attempt ← withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget }) <|
      withCurrHeartbeats <|
      tryCatchRuntimeEx (do evalTactic (← `(tactic| ($alternative; done))); pure none)
        (fun e => pure (some e))
    match attempt with
    | none => return
    | some e => failure := failure <|> some e
  saved.restore
  match failure with
  | some e => throw e
  | none => throwError "yugo_cert: no alternatives"

/-- Discharges the body of an existential after explicit witnesses were supplied. -/
macro "yugo_witness" : tactic =>
  `(tactic| first | (intros; simp_all; done) | (intros; grind) | (intros; simp_all; grind) | decide)

open Lean Elab Tactic in
/-- `yugo_cert`, or on any failure (including heartbeat exhaustion) a warning with the
failure and an admitted goal. The module still compiles, so other certificates in it are
checked without a rebuild; the admitted theorem depends on `sorryAx`, which the
environment checker always rejects. -/
elab "yugo_cert_or_admit" : tactic => do
  let saved ← saveState
  tryCatchRuntimeEx (evalTactic (← `(tactic| (yugo_cert; done)))) fun e => do
    saved.restore
    withCurrHeartbeats do
      logWarning m!"yugo-certificate-failed: {e.toMessageData}"
      evalTactic (← `(tactic| sorry))

open Lean Elab Tactic in
/-- As `yugo_cert_or_admit`, for a witness proof's remaining goal. -/
elab "yugo_witness_or_admit" : tactic => do
  let saved ← saveState
  tryCatchRuntimeEx (evalTactic (← `(tactic| (yugo_witness; done)))) fun e => do
    saved.restore
    withCurrHeartbeats do
      logWarning m!"yugo-certificate-failed: {e.toMessageData}"
      evalTactic (← `(tactic| sorry))

end Yugo
