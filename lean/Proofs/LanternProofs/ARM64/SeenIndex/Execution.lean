import LanternProofs.ARM64.SeenIndex.Loop

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


variable {l : Layout} {T : Index}
variable {stop : Lantern.Reference.Address} {U : Index} {xs : List (Nat × Lantern.Reference.Address)}

def footprint (e : Env) (a : Args) (l : Layout) (xs : List (Nat × Lantern.Reference.Address)) :=
  introLog e a ++ clearLog e l 0 l.slots ++ keysLog e a ++
    fillLog e l 0 xs ++ [quiet e 34,quiet e 35]

theorem execution (he : Entry m a) (ha : admitted e m a) (pr : Fill (layout m a) 0 empty xs U) :
    Runs e m a e.state (footprint e a (layout m a) xs) := by
  obtain ⟨s₁,b₁,mem,p₁⟩ := prepare he ha
  obtain ⟨s₂,b₂,c₂,p₂⟩ := clearAll he ha rfl (Nat.zero_add _) b₁
    (by rw [mem];exact Cleared.init _ _ _)
  obtain ⟨s₃,b₃,c₃,p₃⟩ := beginKeys he ha rfl b₂ c₂
  obtain ⟨s₄,b₄,c₄,p₄⟩ := rebuild he ha rfl pr b₃ c₃
  have post := finishIndex he pr c₄
  simp only [footprint,List.append_assoc]

  have H := b₄.live
  obtain ⟨f,w,ret,out⟩ := finish (c := s₄) (k := 34) ha H.run H.pc H.code H.sp H.fp H.saved
    0 (op _ ⟨34,by decide⟩) (op _ ⟨35,by decide⟩) post
  exact ⟨_,p₁ _ _ (p₂ _ _ (p₃ _ _ (p₄ _ _ w))),ret,out⟩

end Lantern.ARM64.SeenIndex
