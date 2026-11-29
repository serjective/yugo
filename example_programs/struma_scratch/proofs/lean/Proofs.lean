import Goals

namespace Struma

theorem reclaim_refines : ReclaimRefines := by
  intro kept temporary reuse
  exact ⟨67, rfl⟩

end Struma
