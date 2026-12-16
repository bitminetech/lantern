import LanternProofs.SeenRebuild

namespace Lantern.Reference.SeenIndex

variable {a : Args} {l : Layout} {i j : Nat}

theorem Valid.rowFit (hv : Valid l a) (hi : i < l.count) : Fits (l.row i) 32 := by
  obtain ⟨hf,_,_,hr,_⟩ := hv
  unfold Layout.row Fits at *
  omega

theorem Valid.fieldFit (hv : Valid l a) (hi : i < l.count) (hj : j+8 ≤ 32) :
    Fits (l.row i+j) 8 := by
  have := hv.rowFit hi
  unfold Fits at *
  omega

theorem Valid.rowInside (hv : Valid l a) (hi : i < l.count) :
    a.seen ≤ l.row i ∧ l.row i + 32 ≤ a.seen + a.extent := by
  obtain ⟨_,h₁,h₂,h₃,_⟩ := hv
  unfold Layout.row at *
  omega

end Lantern.Reference.SeenIndex
