import LanternProofs.ARM64.SeenAddBlock.Limit

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}



theorem updated (v : Admit e m a) {p : Nat} (out : OutputWord m a p) {n : Lantern.Reference.Memory}
    (hm : FrameMemory e n s.mem) (kept : SavedWords e a s 2)
    (value : Lantern.Reference.Address) (mem : t.mem = s.mem.write64 (addr p) value) :
    FrameMemory e t.mem.read8 t.mem ∧ SavedWords e a t 2 := by
  have fit := out.fit
  constructor
  · rw [mem]
    refine ⟨fun _ _ => rfl,fun p h => readPerm64 _ _ _ _ (hm.readPerm p h),?_,?_,
      fun q => (perm_write64 ..).trans (hm.perm q),
      fun q h => isLazyFree_write64_false _ _ _ _ (hm.lazy q h)⟩
    · intro p h;rw [writePerm64];exact hm.writePerm p h
    · obtain ⟨x,pr⟩ := v.matching.words
      exact BaseReward.codeLoaded_write64_outside hm.loaded
        (show e.prog.base = e.base by rw [pr];rfl) v.codeSize.symm _ _ fit (fun q w => v.entry.dataApart q (out.wr q w))
  · intro k lt
    rw [mem]
    refine Eq.trans ?_ (kept k lt)
    apply readWordAgree
    intro j hj
    exact read8_write64_outside _ _ fit _ _ (fun hw => (v.entry.stackApart _
      (slotInside v (k:=8*k) (by omega) _ (within_addr (slotFits v (k:=8*k) (by omega)) hj))).2.2 (out.wr _ hw))


variable {p val : Nat}

theorem canStore (v : Admit e m a) (out : OutputWord m a p)
    {n} (fm : FrameMemory e n s.mem) : s.mem.canWrite (addr p) 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact fm.writePerm _ (v.entry.writePerm _ (out.wr _ (BaseReward.within_of_add out.fit hj))).2

theorem stored (mem : Arm64.Memory) (out : OutputWord m a p) (lt : val < 2^64) :
    SetWord mem.read8 p val (mem.write64 (addr p) (addr val)).read8 := by
  refine ⟨⟨lt,?_⟩,fun q hw => read8_write64_outside _ _ out.fit _ _ hw⟩
  rw [← read64_toNat_eq_u64At _ _ (fun _ => rfl),readStored _ _ _ out.fit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]

theorem readKey (v : Admit e m a) (ent : Entry m a) {i : Nat} (c : Cursor e m a s i)
    (j : Nat) (hj : j+8 ≤ 32) (al : j%8 = 0) :
    s.mem.canRead (addr (a.root+j)) 8 = true ∧
    s.mem.read64 (addr (a.root+j)) = addr (u64At m (a.root+j)) := by
  have info := ent.key j hj al
  have can : s.mem.canRead (addr (a.root+j)) 8 = true := by
    apply canRead8_of_canRead1
    intro k hk
    exact c.frame.readPerm _ (v.entry.readPerm _ (info.rd _ (by rw [← BitVec.ofNat_add];exact within_addr info.fit hk)))
  refine ⟨can,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At s.mem s.mem.read8 (fun _ => rfl),RootLookup.word]
  apply GetMaxPayloadGasLimit.u64At_congr
  intro k hk
  have w := within_addr info.fit hk
  apply c.outside
  · exact fun hs => (v.entry.stackApart _ hs).2.1 (info.rd _ w)
  exact ent.readKey (by unfold Within at *;omega)

end Lantern.Proofs.ARM64.SeenAddBlock
