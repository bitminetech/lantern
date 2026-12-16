import LanternProofs.ARM64.SeenFindKey.Compare

namespace Lantern.ARM64.SeenFindKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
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


def compareLog (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (h : Lantern.Reference.Address) :=
  quiet e 20 :: (pairLog e m a h 21 0 ++
    if same m a h 0 then pairLog e m a h 25 8 ++
      if same m a h 8 then pairLog e m a h 29 16 ++
        if same m a h 16 then pairLog e m a h 33 24 else []
      else []
    else [])

theorem compareRun (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e m a (slot m a h) s 20) (p : get s 8 = addr (pos m a h)) :
    ∃ u, Row e m a (slot m a h) u
      (if candidate m a h = query m a then 41 else 37) ∧
      Path e s u (compareLog e m a h) := by
  obtain ⟨s21,h21,p21,f20⟩ := follow ha hn b p
  simp only [compareLog,candidate_eq]
  obtain ⟨s25,h25,p25,f21⟩ := checkWord he ha hn h21 p21 0 (by decide)
    (op _ ⟨21,by decide⟩) (op _ ⟨22,by decide⟩) (op _ ⟨23,by decide⟩) false (by decide) 52 (op _ ⟨24,by decide⟩) (by decide)
  by_cases e0 : same m a h 0
  case neg =>
    simp only [e0,false_and,↓reduceIte] at h25 ⊢
    exact ⟨s25,h25,fun _ _ walk => f20 _ _ (f21 _ _ (walk))⟩
  simp only [e0,true_and,↓reduceIte] at h25 ⊢
  obtain ⟨s29,h29,p29,f25⟩ := checkWord he ha hn h25 p25 8 (by decide)
    (op _ ⟨25,by decide⟩) (op _ ⟨26,by decide⟩) (op _ ⟨27,by decide⟩) false (by decide) 36 (op _ ⟨28,by decide⟩) (by decide)
  by_cases e1 : same m a h 8
  case neg =>
    simp only [e1,false_and,↓reduceIte] at h29 ⊢
    exact ⟨s29,h29,fun _ _ walk => f20 _ _ (f21 _ _ (f25 _ _ (walk)))⟩
  simp only [e1,true_and,↓reduceIte] at h29 ⊢
  obtain ⟨s33,h33,p33,f29⟩ := checkWord he ha hn h29 p29 16 (by decide)
    (op _ ⟨29,by decide⟩) (op _ ⟨30,by decide⟩) (op _ ⟨31,by decide⟩) false (by decide) 20 (op _ ⟨32,by decide⟩) (by decide)
  by_cases e2 : same m a h 16
  case neg =>
    simp only [e2,false_and,↓reduceIte] at h33 ⊢
    exact ⟨s33,h33,fun _ _ walk => f20 _ _ (f21 _ _ (f25 _ _ (f29 _ _ (walk))))⟩
  simp only [e2,true_and,↓reduceIte] at h33 ⊢
  obtain ⟨s37,h37,p37,f33⟩ := checkWord he ha hn h33 p33 24 (by decide)
    (op _ ⟨33,by decide⟩) (op _ ⟨34,by decide⟩) (op _ ⟨35,by decide⟩) true (by decide) 20 (op _ ⟨36,by decide⟩) (by decide)
  exact ⟨s37,h37,fun _ _ walk => f20 _ _ (f21 _ _ (f25 _ _ (f29 _ _ (f33 _ _ (walk)))))⟩

end Lantern.ARM64.SeenFindKey
