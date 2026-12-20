import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.CapacityOps


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

attribute [local irreducible] required

def capacityLog (e : Setup) (a : Args) := [
    quiet e (pc34 e),
    quiet e (pc38 e),
    quiet e (pc42 e),
    rwEvent e (pc44 e) false (countAddr a) 8,
    quiet e (beforeCopy e 10),
    quiet e (beforeCopy e 12),
    quiet e (beforeCopy e 14),
    quiet e (pc54 e),
    quiet e (pc58 e),
    quiet e (beforeCopy e 24),
    rwEvent e (beforeCopy e 26) false a.scratch 8,
    quiet e (pc68 e)]

theorem capacity (ha : Admitted e m a) (he : Entry m a)
    (h0 : Ready e 34 u s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem) (scratch : s.reg 19 = addr a.scratch) :
    ∃ v t, Ready e (if a.room < required m a then shortPC e else (beforeCopy e 34)) v t ∧
      Segment e u s v t (capacityLog e a) ∧ t.mem = s.mem ∧ Anchor e a t := by
  have sp0 := base.sp
  rw [show 34 = pc34 e by unfold pc34;cases e.pr <;> rfl] at h0
  obtain ⟨u1,s1,h1,l1,r1⟩ := exec34 ha h0 sp0
  have sp1 := (r1.other 2 (by decide)).trans sp0
  obtain ⟨u2,s2,h2,l2,r2⟩ := exec38 ha h1 sp1
  have sp2 := (r2.other 2 (by decide)).trans sp1
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec42 ha h2 sp2
  have sp3 := (r3.other 2 (by decide)).trans sp2
  obtain ⟨u4,s4,h4,l4,r4⟩ := load8 ha h3 sp3
    (by unfold pc44;cases e.pr <;> decide) (by unfold pc44;cases e.pr <;> decide) 5 (by decide) 17 0
    (by unfold pc44;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold pc44;cases e.pr <;> exact decode44 _ _ _ h3.board) (countAddr a)
    (countInput he).fit (countInput he).align (fun _ z => ha.entry.readPerm _ ((countInput he).readable _ z))
    (by
      rw [r3.value,r2.value,r1.value,r2.other _ (by decide),r1.other _ (by decide),base.state]
      rw [show (0 : BitVec 12).signExtend 64 = 0#64 from rfl,BitVec.add_zero]
      unfold countAddr countOffset
      rw [← ha.preset,addr,addr,addr,BitVec.ofNat_add,BitVec.add_comm]
      cases e.pr <;> rfl)
  have v4 := r4.value.trans (congrArg addr ((countInput he).agree (space ha)
    (by rw [r3.mem,r2.mem,r1.mem];exact before)))
  have sp4 := (r4.other 2 (by decide)).trans sp3
  rw [show pc44 e+4 = beforeCopy e 10 by unfold pc44 beforeCopy;cases e.pr <;> rfl] at h4
  obtain ⟨u5,s5,h5,l5,r5⟩ := exec48 ha h4 sp4
  have sp5 := (r5.other 2 (by decide)).trans sp4
  obtain ⟨u6,s6,h6,l6,r6⟩ := exec50 ha h5 sp5
  have sp6 := (r6.other 2 (by decide)).trans sp5
  obtain ⟨u7,s7,h7,l7,r7⟩ := exec52 ha h6 sp6
  have sp7 := (r7.other 2 (by decide)).trans sp6
  rw [show beforeCopy e 14+2 = pc54 e by unfold pc54 beforeCopy;cases e.pr <;> rfl] at h7
  obtain ⟨u8,s8,h8,l8,r8⟩ := exec54 ha h7 sp7
  have sp8 := (r8.other 2 (by decide)).trans sp7
  obtain ⟨u9,s9,h9,l9,r9⟩ := exec58 ha h8 sp8
  have sp9 := (r9.other 2 (by decide)).trans sp8
  obtain ⟨u10,s10,h10,l10,r10⟩ := exec62 ha h9 sp9
  have sp10 := (r10.other 2 (by decide)).trans sp9
  obtain ⟨u11,s11,h11,l11,r11⟩ := load8 ha h10 sp10
    (by unfold beforeCopy;cases e.pr <;> decide) (by unfold beforeCopy;cases e.pr <;> decide) 6 (by decide) 19 0
    (by unfold beforeCopy;cases e.pr <;> simp (config := {decide := true}) only
      [half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte]) (by unfold beforeCopy;cases e.pr <;> exact decode64 _ _ _ h10.board) (a.scratch)
    (scratchInput he).fit (scratchInput he).align (fun _ z => ha.entry.readPerm _ ((scratchInput he).readable _ z))
    (by rw [r10.other 19 (by decide),r9.other 19 (by decide),r8.other 19 (by decide),r7.other 19 (by decide),r6.other 19 (by decide),r5.other 19 (by decide),r4.other 19 (by decide),r3.other 19 (by decide),r2.other 19 (by decide),r1.other 19 (by decide),scratch];exact BitVec.add_zero _)
  have v11 := r11.value.trans (congrArg addr ((scratchInput he).agree (space ha)
    (by rw [r10.mem,r9.mem,r8.mem,r7.mem,r6.mem,r5.mem,r4.mem,r3.mem,r2.mem,r1.mem];exact before)))
  have sp11 := (r11.other 2 (by decide)).trans sp10
  have need : s11.reg 5 = addr (required m a) := by
    rw [r11.other _ (by decide),r10.value,r9.other _ (by decide),r8.value,
      r7.other _ (by decide),r6.value,r5.value,v4,r7.value,r9.value]
    change (addr (total m a) <<< (3 : Nat) + 24) * 1#64 + 1048576 = _
    rw [BitVec.mul_one]
    exact needShift m a
  rw [show beforeCopy e 24+2+4 = pc68 e by unfold beforeCopy pc68;cases e.pr <;> rfl] at h11
  obtain ⟨v,t,ht,l12,mt,stay⟩ := branchShort ha he h11 sp11 v11 need
  rw [show pc72 e = beforeCopy e 34 by unfold pc72 beforeCopy;cases e.pr <;> rfl] at ht
  have keep_sp : s11.reg 2 = addr (frame e) := by rw [r11.other 2 (by decide),r10.other 2 (by decide),r9.other 2 (by decide),r8.other 2 (by decide),r7.other 2 (by decide),r6.other 2 (by decide),r5.other 2 (by decide),r4.other 2 (by decide),r3.other 2 (by decide),r2.other 2 (by decide),r1.other 2 (by decide),base.sp]
  have keep_state : s11.reg 9 = addr a.state := by rw [r11.other 9 (by decide),r10.other 9 (by decide),r9.other 9 (by decide),r8.other 9 (by decide),r7.other 9 (by decide),r6.other 9 (by decide),r5.other 9 (by decide),r4.other 9 (by decide),r3.other 9 (by decide),r2.other 9 (by decide),r1.other 9 (by decide),base.state]
  have keep_ep : s11.reg 18 = addr a.epoch := by rw [r11.other 18 (by decide),r10.other 18 (by decide),r9.other 18 (by decide),r8.other 18 (by decide),r7.other 18 (by decide),r6.other 18 (by decide),r5.other 18 (by decide),r4.other 18 (by decide),r3.other 18 (by decide),r2.other 18 (by decide),r1.other 18 (by decide),base.ep]
  have keep_cache : s11.reg 22 = addr a.cache := by rw [r11.other 22 (by decide),r10.other 22 (by decide),r9.other 22 (by decide),r8.other 22 (by decide),r7.other 22 (by decide),r6.other 22 (by decide),r5.other 22 (by decide),r4.other 22 (by decide),r3.other 22 (by decide),r2.other 22 (by decide),r1.other 22 (by decide),base.cache]
  have keep_out : s11.reg 20 = addr a.out := by rw [r11.other 20 (by decide),r10.other 20 (by decide),r9.other 20 (by decide),r8.other 20 (by decide),r7.other 20 (by decide),r6.other 20 (by decide),r5.other 20 (by decide),r4.other 20 (by decide),r3.other 20 (by decide),r2.other 20 (by decide),r1.other 20 (by decide),base.out]
  have keep_k3 : s11.reg 3 = e.cpu.reg 3 := by rw [r11.other 3 (by decide),r10.other 3 (by decide),r9.other 3 (by decide),r8.other 3 (by decide),r7.other 3 (by decide),r6.other 3 (by decide),r5.other 3 (by decide),r4.other 3 (by decide),r3.other 3 (by decide),r2.other 3 (by decide),r1.other 3 (by decide),base.k3]
  have keep_k4 : s11.reg 4 = e.cpu.reg 4 := by rw [r11.other 4 (by decide),r10.other 4 (by decide),r9.other 4 (by decide),r8.other 4 (by decide),r7.other 4 (by decide),r6.other 4 (by decide),r5.other 4 (by decide),r4.other 4 (by decide),r3.other 4 (by decide),r2.other 4 (by decide),r1.other 4 (by decide),base.k4]
  have keep_k8 : s11.reg 8 = e.cpu.reg 8 := by rw [r11.other 8 (by decide),r10.other 8 (by decide),r9.other 8 (by decide),r8.other 8 (by decide),r7.other 8 (by decide),r6.other 8 (by decide),r5.other 8 (by decide),r4.other 8 (by decide),r3.other 8 (by decide),r2.other 8 (by decide),r1.other 8 (by decide),base.k8]
  have keep_k27 : s11.reg 27 = e.cpu.reg 27 := by rw [r11.other 27 (by decide),r10.other 27 (by decide),r9.other 27 (by decide),r8.other 27 (by decide),r7.other 27 (by decide),r6.other 27 (by decide),r5.other 27 (by decide),r4.other 27 (by decide),r3.other 27 (by decide),r2.other 27 (by decide),r1.other 27 (by decide),base.k27]
  have same : s11.mem = s.mem := by rw [r11.mem,r10.mem,r9.mem,r8.mem,r7.mem,r6.mem,r5.mem,r4.mem,r3.mem,r2.mem,r1.mem]
  exact ⟨_,_,ht,(((((((((((l1.join l2).join l3).join l4).join l5).join l6).join l7).join l8).join l9).join l10).join l11).join l12),mt.trans same,⟨(stay 2).trans keep_sp,
      (stay 9).trans keep_state,
      (stay 18).trans keep_ep,
      (stay 22).trans keep_cache,
      (stay 20).trans keep_out,
      (stay 3).trans keep_k3,
      (stay 4).trans keep_k4,
      (stay 8).trans keep_k8,
      (stay 27).trans keep_k27⟩⟩

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
