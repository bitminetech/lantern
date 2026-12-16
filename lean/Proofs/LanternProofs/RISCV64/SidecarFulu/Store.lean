import LanternProofs.RISCV64.SidecarFulu.Moves
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

theorem slotDisjoint (v : Valid e m a) (j : Fin 11) (ha : FrameEntry g e.base l (buf e) e.cpu)
    (he : Entry m a) : Apart (buf e+8*savedIndex j) 8 a.out 8 :=
  BuilderPaymentQuorum.apart_of_not_both_within
    (stepSlotFits ha.fits (saveWordAt g l j).2.2.2.1) he.outFit (by decide) (by decide)
    (fun q hq => (v.stackApart _ ((frameStack v q).mp (stepSlotInside
      (saveWordAt g l j).2.2.2.1 hq))).2.2)

theorem storeOutput (h : Layout g e a l) (v : Valid e m a) (he : Entry m a)
    (p : Ready g e m a l u s i) (out : s.reg 19 = addr a.out) (src : Reg)
    (run : RAMWindow (s.reg 19 + 0#64) 8 → (s.reg 19 + 0#64).toNat%8 = 0 →
      Loaded g e.base l (cpuStep s (sd src 19 0)) → DoneStep g e.base l u s (sd src 19 0)) :
    ∃ w t, Ready g e m a l w t (i+4) ∧ HoldsU64 t.mem a.out (s.reg src).toNat ∧
      (∀ r, t.reg r = s.reg r) ∧ Segment u s w t [tick e i [⟨true,addr a.out,8⟩]] := by
  have ha := frameEntry h v
  have addrEq : s.reg 19 + 0#64 = addr a.out := by rw [out,BitVec.add_zero]
  have eq : cpuStep s (sd src 19 0) =
      {cpuAdvance s 4 with mem := store64Mem s.mem (addr a.out) (s.reg src)} := by
    change {cpuAdvance s 4 with mem := store64Mem s.mem (s.reg 19+0#64) (s.reg src)} = _
    rw [addrEq]
  have loaded : Loaded g e.base l (cpuStep s (sd src 19 0)) := by
    intro j hj
    rw [eq]
    apply Eq.trans _ (p.act.loaded j hj)
    apply store64Mem_outside _ _ _ he.outFit
    intro w
    apply v.dataApart _ w
    rw [image,h.text]
    exact imageOffset p.act.windowCode hj
  have al : (s.reg 19 + 0#64).toNat%8 = 0 := by
    have fit := he.outFit
    rw [addrEq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : a.out < 2^64)]
    exact he.outAlign
  have st := run (by rw [addrEq];exact h.out) al loaded
  obtain ⟨w,t,r,mem,regs,seg⟩ := p.store st 4 a.out _ he.outFit (fun j => slotDisjoint v j ha he)
    (fun _ q => .inr q) ha eq (by
      change Event.mk s.pc (s.reg 2#5) [⟨true,s.reg 19,8⟩] none = _
      rw [out])
  refine ⟨w,t,r,⟨BitVec.isLt _,?_⟩,regs,seg⟩
  rw [mem,u64At_store64Mem _ _ _ he.outFit]

theorem run62 (h : Layout g e a l) (v : Valid e m a)
    (p : Ready g e m a l u s 62) (arg : s.reg 6 = addr (epoch m a)) :
    ∃ w t, Ready g e m a l w t 64 ∧ u64At t.mem (buf e) = epoch m a ∧
      (∀ q, ¬Within (buf e) 128 q → t.mem q = s.mem q) ∧
      (∀ r, t.reg r = s.reg r) ∧ Segment u s w t [tick e 62 [⟨true,addr (buf e),8⟩]] := by
  have ha := frameEntry h v
  have fit : Fits (buf e) 8 := stepSlotFits (k := 0) ha.fits (by decide)
  have eq : cpuStep s i62 = {cpuAdvance s 2 with mem := store64Mem s.mem (addr (buf e)) (s.reg 6)} := by
    change {cpuAdvance s 2 with mem := store64Mem s.mem (s.reg 2#5 + 0#64) (s.reg 6)} = _
    rw [p.sp,BitVec.add_zero]
  have loaded : Loaded g e.base l (cpuStep s i62) := by
    intro j hj
    rw [eq]
    exact (store64Mem_outside _ _ _ fit _ (fun z =>
      (ha.imageApart _ (stepSlotInside (k := 0) (by decide) z)).2
        (imageOffset p.act.windowCode hj))).trans (p.act.loaded j hj)
  have ptr : s.reg 2 + 0#64 = addr (buf e) := by rw [BitVec.add_zero];exact p.sp
  have win : RAMWindow (s.reg 2 + 0#64) 8 := by
    rw [ptr]
    exact ⟨ha.room.1,by have := ha.room.2;omega⟩
  have al : (s.reg 2 + 0#64).toNat%8 = 0 := by
    rw [ptr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : buf e < 2^64)]
    have := ha.aligned;omega
  obtain ⟨w,t,r,mem,regs,seg⟩ := p.store (go62 p win al loaded) 2 (buf e) _ fit
    (by intro j;unfold Apart savedIndex;omega)
    (fun _ q => .inl (stepSlotInside (k := 0) (by decide) q)) ha eq (by
      change Event.mk s.pc (s.reg 2#5) [⟨true,s.reg 2 + 0#64,8⟩] none = _
      rw [ptr])
  refine ⟨w,t,r,?_,?_,regs,seg⟩
  · have lt : epoch m a < 2^64 :=
      ComputeEpochAtSlot.ref_lt _ _ (GetBlobParameters.u64At_lt _ _)
    rw [mem,u64At_store64Mem _ _ _ fit,arg,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt]
  · intro q hq
    rw [mem]
    exact store64Mem_outside _ _ _ fit _ (fun z => hq (stepSlotInside (k := 0) (by decide) z))

end Lantern.Proofs.RISCV64.SidecarFulu
