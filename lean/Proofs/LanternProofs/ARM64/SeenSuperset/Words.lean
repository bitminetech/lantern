import LanternProofs.ARM64.SeenSuperset.Compare

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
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


def compareLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n : Nat) :=
  pairLog e m a n 4 0 (a.selector+0) ++
    (if same m a n 0 (a.selector+0) then pairLog e m a n 8 40 (a.selector+8) ++
    (if same m a n 40 (a.selector+8) then pairLog e m a n 12 48 (a.selector+16) ++
    (if same m a n 48 (a.selector+16) then pairLog e m a n 16 56 (a.selector+24) ++
    (if same m a n 56 (a.selector+24) then pairLog e m a n 20 8 (a.root+0) ++
    (if same m a n 8 (a.root+0) then pairLog e m a n 24 16 (a.root+8) ++
    (if same m a n 16 (a.root+8) then pairLog e m a n 28 24 (a.root+16) ++
    (if same m a n 24 (a.root+16) then pairLog e m a n 32 32 (a.root+24) else []) else []) else []) else []) else []) else []) else [])

attribute [local irreducible] u64At readLE same in
theorem compareRun (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (h4 : Row e m a n s 4) :
    ∃ u, Row e m a n u (if Matches m a n then 36 else 49) ∧
      Path e s u (compareLog e m a n) := by
  simp only [compareLog,match_iff,Nat.add_zero]
  obtain ⟨s8,h8,f4⟩ := checkWord he ha hn h4 0 (by decide) 1 a.selector 0 (by decide)
    h4.sel he.selFit (by decide) (fun _ q => Or.inr (Or.inl q))
    (op _ ⟨4,by decide⟩) (op _ ⟨5,by decide⟩) (op _ ⟨6,by decide⟩) 168 (op _ ⟨7,by decide⟩) (by decide)
  by_cases e0 : same m a n 0 (a.selector)
  case neg =>
    simp only [Nat.add_zero,e0,false_and,↓reduceIte] at h8 ⊢
    exact ⟨s8,h8,fun _ _ walk => f4 _ _ (walk)⟩
  simp only [Nat.add_zero,e0,true_and,↓reduceIte] at h8 ⊢
  obtain ⟨s12,h12,f8⟩ := checkWord he ha hn h8 40 (by decide) 1 a.selector 8 (by decide)
    h8.sel he.selFit (by decide) (fun _ q => Or.inr (Or.inl q))
    (op _ ⟨8,by decide⟩) (op _ ⟨9,by decide⟩) (op _ ⟨10,by decide⟩) 152 (op _ ⟨11,by decide⟩) (by decide)
  by_cases e1 : same m a n 40 (a.selector+8)
  case neg =>
    simp only [Nat.add_zero,e1,false_and,↓reduceIte] at h12 ⊢
    exact ⟨s12,h12,fun _ _ walk => f4 _ _ (f8 _ _ (walk))⟩
  simp only [Nat.add_zero,e1,true_and,↓reduceIte] at h12 ⊢
  obtain ⟨s16,h16,f12⟩ := checkWord he ha hn h12 48 (by decide) 1 a.selector 16 (by decide)
    h12.sel he.selFit (by decide) (fun _ q => Or.inr (Or.inl q))
    (op _ ⟨12,by decide⟩) (op _ ⟨13,by decide⟩) (op _ ⟨14,by decide⟩) 136 (op _ ⟨15,by decide⟩) (by decide)
  by_cases e2 : same m a n 48 (a.selector+16)
  case neg =>
    simp only [Nat.add_zero,e2,false_and,↓reduceIte] at h16 ⊢
    exact ⟨s16,h16,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (walk)))⟩
  simp only [Nat.add_zero,e2,true_and,↓reduceIte] at h16 ⊢
  obtain ⟨s20,h20,f16⟩ := checkWord he ha hn h16 56 (by decide) 1 a.selector 24 (by decide)
    h16.sel he.selFit (by decide) (fun _ q => Or.inr (Or.inl q))
    (op _ ⟨16,by decide⟩) (op _ ⟨17,by decide⟩) (op _ ⟨18,by decide⟩) 120 (op _ ⟨19,by decide⟩) (by decide)
  by_cases e3 : same m a n 56 (a.selector+24)
  case neg =>
    simp only [Nat.add_zero,e3,false_and,↓reduceIte] at h20 ⊢
    exact ⟨s20,h20,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (f16 _ _ (walk))))⟩
  simp only [Nat.add_zero,e3,true_and,↓reduceIte] at h20 ⊢
  obtain ⟨s24,h24,f20⟩ := checkWord he ha hn h20 8 (by decide) 2 a.root 0 (by decide)
    h20.root he.rootFit (by decide) (fun _ q => Or.inr (Or.inr (Or.inl q)))
    (op _ ⟨20,by decide⟩) (op _ ⟨21,by decide⟩) (op _ ⟨22,by decide⟩) 104 (op _ ⟨23,by decide⟩) (by decide)
  by_cases e4 : same m a n 8 (a.root)
  case neg =>
    simp only [Nat.add_zero,e4,false_and,↓reduceIte] at h24 ⊢
    exact ⟨s24,h24,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (f16 _ _ (f20 _ _ (walk)))))⟩
  simp only [Nat.add_zero,e4,true_and,↓reduceIte] at h24 ⊢
  obtain ⟨s28,h28,f24⟩ := checkWord he ha hn h24 16 (by decide) 2 a.root 8 (by decide)
    h24.root he.rootFit (by decide) (fun _ q => Or.inr (Or.inr (Or.inl q)))
    (op _ ⟨24,by decide⟩) (op _ ⟨25,by decide⟩) (op _ ⟨26,by decide⟩) 88 (op _ ⟨27,by decide⟩) (by decide)
  by_cases e5 : same m a n 16 (a.root+8)
  case neg =>
    simp only [Nat.add_zero,e5,false_and,↓reduceIte] at h28 ⊢
    exact ⟨s28,h28,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (f16 _ _ (f20 _ _ (f24 _ _ (walk))))))⟩
  simp only [Nat.add_zero,e5,true_and,↓reduceIte] at h28 ⊢
  obtain ⟨s32,h32,f28⟩ := checkWord he ha hn h28 24 (by decide) 2 a.root 16 (by decide)
    h28.root he.rootFit (by decide) (fun _ q => Or.inr (Or.inr (Or.inl q)))
    (op _ ⟨28,by decide⟩) (op _ ⟨29,by decide⟩) (op _ ⟨30,by decide⟩) 72 (op _ ⟨31,by decide⟩) (by decide)
  by_cases e6 : same m a n 24 (a.root+16)
  case neg =>
    simp only [Nat.add_zero,e6,false_and,↓reduceIte] at h32 ⊢
    exact ⟨s32,h32,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (f16 _ _ (f20 _ _ (f24 _ _ (f28 _ _ (walk)))))))⟩
  simp only [Nat.add_zero,e6,true_and,↓reduceIte] at h32 ⊢
  obtain ⟨s36,h36,f32⟩ := checkWord he ha hn h32 32 (by decide) 2 a.root 24 (by decide)
    h32.root he.rootFit (by decide) (fun _ q => Or.inr (Or.inr (Or.inl q)))
    (op _ ⟨32,by decide⟩) (op _ ⟨33,by decide⟩) (op _ ⟨34,by decide⟩) 56 (op _ ⟨35,by decide⟩) (by decide)
  exact ⟨s36,h36,fun _ _ walk => f4 _ _ (f8 _ _ (f12 _ _ (f16 _ _ (f20 _ _ (f24 _ _ (f28 _ _ (f32 _ _ (walk))))))))⟩

end Lantern.ARM64.SeenSuperset
