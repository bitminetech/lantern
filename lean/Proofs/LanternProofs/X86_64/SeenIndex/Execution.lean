import LanternProofs.X86_64.SeenIndex.Loop

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}
variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

def footprintData (e : Env) (a : Args) (l : Layout) (xs : List (Nat × Lantern.Reference.Address)) :=
  introData a ++ clearData l l.slots ++ keysData a ++ fillData l 0 xs ++ returnData e

def footprint (e : Env) (_a : Args) (l : Layout) (xs : List (Nat × Lantern.Reference.Address)) :=
  introLog e ++ clearLog e l.slots ++ keysLog e ++
    fillLog e l 0 xs ++ exitPath e 131

theorem execution (he : Entry m a) (ha : admitted e m a) (pr : Fill (layout m a) 0 empty xs U) :
    Runs e m a e.cpu (footprint e a (layout m a) xs) (footprintData e a (layout m a) xs) := by
  obtain ⟨s₁,b₁,mem,p₁⟩ := prepare he ha
  obtain ⟨s₂,b₂,c₂,p₂⟩ := clearAll he.valid ha (Nat.le_refl _) b₁
    (by rw [mem];exact Cleared.init _ _ _)
  obtain ⟨s₃,b₃,c₃,p₃⟩ := beginKeys he ha rfl b₂ c₂
  obtain ⟨s₄,b₄,c₄,p₄⟩ := rebuild he ha rfl pr b₃ c₃
  have post := finishIndex he pr c₄
  simp only [footprint,footprintData,List.append_assoc]

  have endRun := finish he ha b₄.live b₄.code (enc131 _) (enc133 _) post
  exact p₁ _ _ (p₂ _ _ (p₃ _ _ (p₄ _ _ endRun)))

end Lantern.X86_64.SeenIndex
