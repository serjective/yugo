import RefinementGoals
import ModelAgreement
import YugoRefinements

/-! Compose the automatically proved implementation-to-DSL refinement with the
reviewed agreement between the DSL and the independent architecture model. -/
open YugoExport Yugo
namespace Vardar

theorem step_refines : StepRefines := by
  intro c i
  have h := YugoRefinement.vardar8.VardarEmulator.step.refines c i (by trivial)
  change (match vardar8.step c i with | .error _ => False | .ok final => _) at h
  cases hs : vardar8.step c i with
  | error e => simp only [hs] at h
  | ok final =>
    simp only [hs] at h
    have agreement := model_agrees (YugoModel.vardar8.VardarEmulator.Trace.project c)
      (YugoModel.vardar8.VardarEmulator.Trace.project final) i h
    simpa only [hs, Yugo.map_ok, Except.ok.injEq, absModel, abs,
      YugoModel.vardar8.VardarEmulator.Trace.project] using agreement

theorem run_refines : RunRefines := by
  intro c program
  induction program generalizing c with
  | nil => rfl
  | cons i rest ih =>
    have h := step_refines c i
    cases hs : vardar8.step c i with
    | error e => rw [hs] at h; cases h
    | ok c' =>
      rw [hs, Yugo.map_ok, Except.ok.injEq] at h
      simp only [runImpl, hs, Yugo.ok_bind, List.map_cons, Spec.run, ← h]
      exact ih c'

end Vardar
