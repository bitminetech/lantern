import LanternProofs.RISCV64.NodePeerRoom.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodePeerRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePeerRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (accesses alu retireAdd)

theorem advanceAt {s : CPU} {base : Addr} {i : Nat} (h : s.pc = base + addr i) (n : Nat) :
    (cpuAdvance s n).pc = base + addr (i + n) := by rw [cpuAdvance_pc, h, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem putOther (s : CPU) (bytes : Nat) (rd r : Reg) (v : Addr) (h : r ≠ rd) :
    (cpuPut (cpuAdvance s bytes) rd v).reg r = s.reg r := by
  rw [cpuPut_reg]
  by_cases hr : r = 0
  · subst r; rfl
  · have hz : r ≠ 0#5 := hr
    simp [hz, h]

theorem putSelf (s : CPU) (bytes : Nat) (rd : Reg) (v : Addr) (h : rd ≠ 0) :
    (cpuPut (cpuAdvance s bytes) rd v).reg rd = v := by
  have hz : rd ≠ 0#5 := h
  rw [cpuPut_reg]
  simp [hz]

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr i
private theorem exec_DIVU (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (hrs2 : s.reg rs2 ≠ 0#64) :
    (executeSupported (.Make_instruction_D (.DIV (.Regidx rs2, .Regidx rs1, .Regidx rd, true)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat))) := by
  have hnz : (s.reg rs2).toNat ≠ 0 := by
    intro hz; apply hrs2; exact BitVec.eq_of_toNat_eq (by simpa using hz)
  have hne0 : (Sail.BitVec.toNatInt (s.reg rs2) == (0 : Int)) = false := by
    simp [Sail.BitVec.toNatInt, BEq.beq, hnz]
  have htb : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt (s.reg rs1)) (Sail.BitVec.toNatInt (s.reg rs2))) =
      BitVec.ofNat 64 ((s.reg rs1).toNat / (s.reg rs2).toNat) := by
    simp only [Sail.BitVec.toNatInt]
    have ht : (Int.ofNat (s.reg rs1).toNat).tdiv (Int.ofNat (s.reg rs2).toNat) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) := rfl
    rw [ht]
    apply BitVec.eq_of_toNat_eq
    simp only [to_bits_truncate, Sail.get_slice_int, BitVec.extractLsb'_toNat,
      BitVec.toNat_ofInt, BitVec.toNat_ofNat]
    have hq : (s.reg rs1).toNat / (s.reg rs2).toNat < 2 ^ (0 + 64 + 1) := by
      have := Nat.div_le_self (s.reg rs1).toNat (s.reg rs2).toNat
      have := (s.reg rs1).isLt
      omega
    have hcast : (Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) : Int) % ((2 ^ (0 + 64 + 1) : Nat) : Int) =
        Int.ofNat ((s.reg rs1).toNat / (s.reg rs2).toNat) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hq)
    rw [hcast]
    rfl
  simp only [executeSupported, executeScalar, Option.getD_some, execute_DIV,
    run_bind, run_readGpr m s hagree, ↓reduceIte, hne0, Bool.false_eq_true,
    Functions.not, Bool.not_true, Bool.false_and, htb, run_writeGpr, RETIRE_SUCCESS, run_pure]

def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.cpu.reg 2,
    if i = 0 then [⟨false, addr (a.view+136), 8⟩] else
    if i = 4 then [⟨false, addr (a.view+120), 8⟩] else
    if i = 28 then [⟨false, addr (a.view+128), 8⟩] else
    if i = 32 then [⟨false, addr (a.view+432), 8⟩] else
    if i = 40 then [⟨true, addr a.out, 8⟩] else
    if i = 44 then [⟨true, addr (a.out+8), 8⟩] else
    if i = 48 then [⟨true, addr (a.out+16), 8⟩] else [], none⟩

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24,28,32,36,40,44,48,52,54].map (atStep e a)


structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : spec.result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬spec.writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬spec.writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
  refine ⟨hs.window, hs.aligned, ?_, hs.mapped⟩
  intro j hj
  have hi : image e (e.base + addr j) := by
    have hw := hs.window.noWrap
    unfold image Within
    rw [ha.1.size, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
        Nat.mod_eq_of_lt (by omega)]
    omega
  exact (h _ (fun hw => ha.2.1.dataApart _ hw hi)).trans (hs.loaded j hj)

private theorem toNext {e : Env} {m n : SailMachine} {s t : CPU} {i : instruction}
    (step : stepScalar.run m = .ok (some i) n) (ag : StateAgrees e.canRead n t)
    (ht : cpuStep s i = t) (nr : isRetIns i = false) {ev : Event}
    (obs : (⟨s.pc, s.reg 2, accesses s i, none⟩ : Event) = ev)
    {mf sf es} (rest : SailWalk e.canRead n t mf sf es) :
    SailWalk e.canRead m s mf sf (ev :: es) := by
  rw [← obs]
  exact .step nr step ht.symm ag rest

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 10 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 5 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 6 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 7 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ 440) (choices : off = 120 ∨ off = 128 ∨ off = 136 ∨ off = 432) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.view + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.view + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases choices with rfl|rfl|rfl|rfl <;> rfl
  have ptr : s.reg 10 + imm.signExtend 64 = addr (a.view + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (a.view + off) 8 := by
    have hf := he.viewFit
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact ha.2.2.1.offset ok
  have hal : (s.reg 10 + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.view + off < 2^64)]
    have := he.viewAligned
    omega
  have hr : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (addr_within_sub he.viewFit ok hj))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 10 rd imm win hal hr
  have val : read64Mem s.mem (s.reg 10 + imm.signExtend 64) = addr (u64At m (a.view + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  have outOk : a.out < 2^64 := by
    have := he.outFits
    unfold Fits at this
    omega
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  let s1 := cpuPut (cpuAdvance s0 4) 5 (field m a 136)
  obtain ⟨m1,rt1,bd1,ag1,sys1,cpu1,acc1⟩ := loadField ha he ag0 bd0 input mem0 5 136 (by decide) (by decide) (by decide)
  change StateAgrees e.canRead m1 s1 at ag1
  have step1 := step32 ag0 bd0 code 0 (by decide) (by decide) pc0
    (readAt 5 136) (by decide) (decode0 m0 bd0) rt1
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have obs1 : (⟨s0.pc, s0.reg 2, accesses s0 (readAt 5 136), none⟩ : Event) = atStep e a 0 := by
    rw [pc0];exact Event.mk.injEq .. |>.mpr ⟨rfl,rfl,acc1,rfl⟩
  let s2 := cpuPut (cpuAdvance s1 4) 6 (field m a 120)
  obtain ⟨m2,rt2,bd2,ag2,sys2,cpu2,acc2⟩ := loadField ha he ag1 bd1 input mem0 6 120 (by decide) (by decide) (by decide)
  change StateAgrees e.canRead m2 s2 at ag2
  have step2 := step32 ag1 bd1 code 4 (by decide) (by decide) pc1
    (readAt 6 120) (by decide) (decode4 m1 bd1) rt2
  have pc2 : s2.pc = pcAt e 8 := advanceAt (s := s1) (i := 4) pc1 4
  have obs2 : (⟨s1.pc, s1.reg 2, accesses s1 (readAt 6 120), none⟩ : Event) = atStep e a 4 := by
    rw [pc1];exact Event.mk.injEq .. |>.mpr ⟨rfl,rfl,acc2,rfl⟩
  let s3 := cpuPut (cpuAdvance s2 4) 5 (span m a)
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireGpr ag2 bd2 4 (alu 5 5 6 .SUB) 5 _ (exec_RTYPE _ s2 (ag2.regs.next _) 6 5 5 .SUB)
  have cpu3 : cpuStep s2 (alu 5 5 6 .SUB) = s3 := rfl
  change StateAgrees e.canRead m3 s3 at ag3
  have step3 := step32 ag2 bd2 code 8 (by decide) (by decide) pc2
    (alu 5 5 6 .SUB) (by decide) (decode8 m2 bd2) rt3
  have pc3 : s3.pc = pcAt e 12 := advanceAt (s := s2) (i := 8) pc2 4
  have obs3 : (⟨s2.pc, s2.reg 2, accesses s2 (alu 5 5 6 .SUB), none⟩ : Event) = atStep e a 8 := by
    rw [pc2];rfl
  let s4 := cpuPut (cpuAdvance s3 4) 6 (240)
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireAddi m3 s3 ag3 bd3 6 0 240
  have cpu4 : cpuStep s3 (addi 6 0 240) = s4 := rfl
  change StateAgrees e.canRead m4 s4 at ag4
  have step4 := step32 ag3 bd3 code 12 (by decide) (by decide) pc3
    (addi 6 0 240) (by decide) (decode12 m3 bd3) rt4
  have pc4 : s4.pc = pcAt e 16 := advanceAt (s := s3) (i := 12) pc3 4
  have obs4 : (⟨s3.pc, s3.reg 2, accesses s3 (addi 6 0 240), none⟩ : Event) = atStep e a 12 := by
    rw [pc3];rfl
  let b5 := cpuPut (cpuAdvance s4 4) 5 (slots m a)
  obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retireGpr ag4 bd4 4 quotient 5 _ (exec_DIVU _ s4 (ag4.regs.next _) 6 5 5 (by change (240#64) ≠ 0;decide))
  have divEq : addr ((s4.reg 5).toNat / (s4.reg 6).toNat) = slots m a := by
    change addr ((span m a).toNat / (240#64).toNat) = _
    exact BitVec.eq_of_toNat_eq (by rw [slots,BitVec.toNat_udiv,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (span m a).isLt)];rfl)
  have cpu5 : cpuStep s4 quotient = b5 := congrArg (cpuPut (cpuAdvance s4 4) 5) divEq
  change StateAgrees e.canRead m5 (cpuStep s4 quotient) at ag5
  rw [cpu5] at ag5
  change StateAgrees e.canRead m5 b5 at ag5
  obtain ⟨s5,hs5⟩ : ∃ y, b5 = y := ⟨_,rfl⟩
  have keep5 (r : Reg) (hr : r ≠ 5 ∧ r ≠ 6) : s5.reg r = e.cpu.reg r := by
    rw [← hs5]
    simp only [b5,s4,s3,s2,s1,s0,putOther _ _ _ _ _ hr.1,putOther _ _ _ _ _ hr.2]
  have cap5 : s5.reg 5 = slots m a := by rw [← hs5];exact putSelf _ _ _ _ (by decide)
  have mem5 : s5.mem = e.cpu.mem := by rw [← hs5];rfl
  have step5 := step32 ag4 bd4 code 16 (by decide) (by decide) pc4
    (quotient) (by decide) (decode16 m4 bd4) rt5
  have pc5 : b5.pc = pcAt e 20 := advanceAt (s := s4) (i := 16) pc4 4
  have obs5 : (⟨s4.pc, s4.reg 2, accesses s4 (quotient), none⟩ : Event) = atStep e a 16 := by
    rw [pc4];rfl
  rw [hs5] at ag5 cpu5 pc5
  have loaded5 : Placed e.canRead e.base s5.mem := mem5.symm ▸ code
  have arg5 := (keep5 10 (by decide)).trans input
  have bytes5 := mem5.trans mem0
  have sp5 := keep5 2 (by decide)
  let s6 := cpuPut (cpuAdvance s5 4) 6 (slots m a >>> 3)
  obtain ⟨m6,rt6,bd6,ag6,sys6⟩ := retireSrl m5 s5 ag5 bd5 6 5 3
  have cpu6 : cpuStep s5 (shift 6 5 3 .SRLI) = s6 := by
    change cpuPut (cpuAdvance s5 4) 6 (s5.reg 5 >>> 3) = _
    rw [cap5]
  change StateAgrees e.canRead m6 (cpuStep s5 (shift 6 5 3 .SRLI)) at ag6
  rw [cpu6] at ag6
  change StateAgrees e.canRead m6 s6 at ag6
  have step6 := step32 ag5 bd5 loaded5 20 (by decide) (by decide) pc5
    (shift 6 5 3 .SRLI) (by decide) (decode20 m5 bd5) rt6
  have pc6 : s6.pc = pcAt e 24 := advanceAt (s := s5) (i := 20) pc5 4
  have obs6 : (⟨s5.pc, s5.reg 2, accesses s5 (shift 6 5 3 .SRLI), none⟩ : Event) = atStep e a 20 := by
    rw [pc5];exact Event.mk.injEq .. |>.mpr ⟨rfl,sp5,rfl,rfl⟩
  let s7 := cpuPut (cpuAdvance s6 4) 6 (available m a)
  obtain ⟨m7,rt7,bd7,ag7,sys7⟩ := retireGpr ag6 bd6 4 (alu 6 5 6 .SUB) 6 _ (exec_RTYPE _ s6 (ag6.regs.next _) 6 5 6 .SUB)
  have cpu7 : cpuStep s6 (alu 6 5 6 .SUB) = s7 := by
    change cpuPut (cpuAdvance s6 4) 6 (s5.reg 5 - (slots m a >>> 3)) = _
    rw [cap5]
  change StateAgrees e.canRead m7 (cpuStep s6 (alu 6 5 6 .SUB)) at ag7
  rw [cpu7] at ag7
  change StateAgrees e.canRead m7 s7 at ag7
  have step7 := step32 ag6 bd6 loaded5 24 (by decide) (by decide) pc6
    (alu 6 5 6 .SUB) (by decide) (decode24 m6 bd6) rt7
  have pc7 : s7.pc = pcAt e 28 := advanceAt (s := s6) (i := 24) pc6 4
  have obs7 : (⟨s6.pc, s6.reg 2, accesses s6 (alu 6 5 6 .SUB), none⟩ : Event) = atStep e a 24 := by
    rw [pc6];exact Event.mk.injEq .. |>.mpr ⟨rfl,sp5,rfl,rfl⟩
  let s8 := cpuPut (cpuAdvance s7 4) 7 (field m a 128)
  obtain ⟨m8,rt8,bd8,ag8,sys8,cpu8,acc8⟩ := loadField ha he ag7 bd7 arg5 bytes5 7 128 (by decide) (by decide) (by decide)
  change StateAgrees e.canRead m8 s8 at ag8
  have step8 := step32 ag7 bd7 loaded5 28 (by decide) (by decide) pc7
    (readAt 7 128) (by decide) (decode28 m7 bd7) rt8
  have pc8 : s8.pc = pcAt e 32 := advanceAt (s := s7) (i := 28) pc7 4
  have obs8 : (⟨s7.pc, s7.reg 2, accesses s7 (readAt 7 128), none⟩ : Event) = atStep e a 28 := by
    rw [pc7];exact Event.mk.injEq .. |>.mpr ⟨rfl,sp5,acc8,rfl⟩
  let s9 := cpuPut (cpuAdvance s8 4) 28 (field m a 432)
  obtain ⟨m9,rt9,bd9,ag9,sys9,cpu9,acc9⟩ := loadField ha he ag8 bd8 arg5 bytes5 28 432 (by decide) (by decide) (by decide)
  change StateAgrees e.canRead m9 s9 at ag9
  have step9 := step32 ag8 bd8 loaded5 32 (by decide) (by decide) pc8
    (readAt 28 432) (by decide) (decode32 m8 bd8) rt9
  have pc9 : s9.pc = pcAt e 36 := advanceAt (s := s8) (i := 32) pc8 4
  have obs9 : (⟨s8.pc, s8.reg 2, accesses s8 (readAt 28 432), none⟩ : Event) = atStep e a 32 := by
    rw [pc8];exact Event.mk.injEq .. |>.mpr ⟨rfl,sp5,acc9,rfl⟩
  let s10 := cpuPut (cpuAdvance s9 4) 7 (used m a)
  obtain ⟨m10,rt10,bd10,ag10,sys10⟩ := retireAdd m9 s9 ag9 bd9 7 7 28
  have cpu10 : cpuStep s9 (alu 7 7 28 .ADD) = s10 := rfl
  change StateAgrees e.canRead m10 s10 at ag10
  have step10 := step32 ag9 bd9 loaded5 36 (by decide) (by decide) pc9
    (alu 7 7 28 .ADD) (by decide) (decode36 m9 bd9) rt10
  have pc10 : s10.pc = pcAt e 40 := advanceAt (s := s9) (i := 36) pc9 4
  have obs10 : (⟨s9.pc, s9.reg 2, accesses s9 (alu 7 7 28 .ADD), none⟩ : Event) = atStep e a 36 := by
    rw [pc9];exact Event.mk.injEq .. |>.mpr ⟨rfl,sp5,rfl,rfl⟩
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s10.reg r = e.cpu.reg r := by
    simp only [s10,s9,s8,s7,s6,putOther _ _ _ _ _ hr.2.1,
      putOther _ _ _ _ _ hr.2.2.1,putOther _ _ _ _ _ hr.2.2.2.1,putOther _ _ _ _ _ hr.2.2.2.2]
    exact keep5 _ ⟨hr.2.1,hr.2.2.1⟩
  have cap : s10.reg 5 = slots m a := cap5
  have avail : s10.reg 6 = available m a := rfl
  have usage : s10.reg 7 = used m a := rfl
  have mem10 : s10.mem = e.cpu.mem := mem5
  obtain ⟨v10,h10⟩ : ∃ y, s10 = y := ⟨_,rfl⟩
  rw [h10] at ag10 cpu10 pc10 cap avail usage mem10 keep
  have code10 : Placed e.canRead e.base v10.mem := mem10.symm ▸ code
  have out := (keep 11 (by decide)).trans output
  let mid := store64Mem e.cpu.mem (addr (a.out+0)) (slots m a)
  let s11 := { cpuAdvance v10 4 with mem := mid }
  have frame11 (q) (hq : ¬spec.writable m a q) : mid q = e.cpu.mem q :=
    (store64Mem_outside e.cpu.mem (a.out+0) (slots m a) he.first _ (fun hx => hq (left (a := a) hx)))
  have code11 := keepCode ha code frame11
  have ptr10 : v10.reg 11 + (0#12).signExtend 64 = addr (a.out+0) := by
    change v10.reg 11 + addr 0 = _
    rw [out,← BitVec.ofNat_add]
  have win10 : RAMWindow (v10.reg 11 + (0#12).signExtend 64) 8 := by
    change RAMWindow (v10.reg 11 + addr 0) 8
    rw [out]
    exact ha.2.2.2.offset (k := 0) (by decide)
  have align10 : (v10.reg 11 + (0#12).signExtend 64).toNat % 8 = 0 := by
    have fits := he.outFits
    unfold Fits at fits
    rw [ptr10,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+0 < 2^64)]
    have := he.outAligned
    omega
  obtain ⟨m11,rt11,bd11,ag11,sys11⟩ := NodeForkLimit.retire_store_8 m10 v10 ag10 bd10 4 5 11 0 win10 align10
  have step11 := step32 ag10 bd10 code10 40 (by decide) (by decide) pc10
    (publish 5 0) (by decide) (decode40 m10 bd10) rt11
  have cpu11 : cpuStep v10 (publish 5 0) = s11 := by
    change {cpuAdvance v10 4 with mem := store64Mem v10.mem (v10.reg 11 + (0#12).signExtend 64) (v10.reg 5)} = _
    rw [ptr10,mem10,cap]
    <;> rfl
  change StateAgrees e.canRead m11 (cpuStep v10 (publish 5 0)) at ag11
  rw [cpu11] at ag11
  have pc11 : s11.pc = pcAt e 44 := advanceAt (s := v10) (i := 40) pc10 4
  have obs11 : (⟨v10.pc, v10.reg 2, accesses v10 (publish 5 0), none⟩ : Event) = atStep e a 40 :=
    Event.mk.injEq .. |>.mpr ⟨pc10, keep 2 (by decide), congrArg (fun p => [DataAccess.mk true p 8]) ptr10, rfl⟩
  let mid2 := store64Mem mid (addr (a.out+8)) (available m a)
  let s12 := { cpuAdvance s11 4 with mem := mid2 }
  have frame12 (q) (hq : ¬spec.writable m a q) : mid2 q = e.cpu.mem q :=
    (store64Mem_outside mid (a.out+8) (available m a) he.second _ (fun hx => hq (right (a := a) hx))).trans (frame11 q hq)
  have code12 := keepCode ha code frame12
  have ptr11 : s11.reg 11 + (8#12).signExtend 64 = addr (a.out+8) := by
    change v10.reg 11 + addr 8 = _
    rw [out,← BitVec.ofNat_add]
  have win11 : RAMWindow (s11.reg 11 + (8#12).signExtend 64) 8 := by
    change RAMWindow (v10.reg 11 + addr 8) 8
    rw [out]
    exact ha.2.2.2.offset (k := 8) (by decide)
  have align11 : (s11.reg 11 + (8#12).signExtend 64).toNat % 8 = 0 := by
    have fits := he.outFits
    unfold Fits at fits
    rw [ptr11,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+8 < 2^64)]
    have := he.outAligned
    omega
  obtain ⟨m12,rt12,bd12,ag12,sys12⟩ := NodeForkLimit.retire_store_8 m11 s11 ag11 bd11 4 6 11 8 win11 align11
  have step12 := step32 ag11 bd11 code11 44 (by decide) (by decide) pc11
    (publish 6 8) (by decide) (decode44 m11 bd11) rt12
  have cpu12 : cpuStep s11 (publish 6 8) = s12 := by
    change {cpuAdvance s11 4 with mem := store64Mem mid (s11.reg 11 + (8#12).signExtend 64) (s11.reg 6)} = _
    have v : s11.reg 6 = available m a := avail
    rw [ptr11,v]
    <;> rfl
  change StateAgrees e.canRead m12 (cpuStep s11 (publish 6 8)) at ag12
  rw [cpu12] at ag12
  have pc12 : s12.pc = pcAt e 48 := advanceAt (s := s11) (i := 44) pc11 4
  have obs12 : (⟨s11.pc, s11.reg 2, accesses s11 (publish 6 8), none⟩ : Event) = atStep e a 44 :=
    Event.mk.injEq .. |>.mpr ⟨pc11, keep 2 (by decide), congrArg (fun p => [DataAccess.mk true p 8]) ptr11, rfl⟩
  let post := store64Mem mid2 (addr (a.out+16)) (used m a)
  let s13 := { cpuAdvance s12 4 with mem := post }
  have frame13 (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    (store64Mem_outside mid2 (a.out+16) (used m a) he.third _ (fun hx => hq (lastWord (a := a) hx))).trans (frame12 q hq)
  have code13 := keepCode ha code frame13
  have ptr12 : s12.reg 11 + (16#12).signExtend 64 = addr (a.out+16) := by
    change v10.reg 11 + addr 16 = _
    rw [out,← BitVec.ofNat_add]
  have win12 : RAMWindow (s12.reg 11 + (16#12).signExtend 64) 8 := by
    change RAMWindow (v10.reg 11 + addr 16) 8
    rw [out]
    exact ha.2.2.2.offset (k := 16) (by decide)
  have align12 : (s12.reg 11 + (16#12).signExtend 64).toNat % 8 = 0 := by
    have fits := he.outFits
    unfold Fits at fits
    rw [ptr12,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.out+16 < 2^64)]
    have := he.outAligned
    omega
  obtain ⟨m13,rt13,bd13,ag13,sys13⟩ := NodeForkLimit.retire_store_8 m12 s12 ag12 bd12 4 7 11 16 win12 align12
  have step13 := step32 ag12 bd12 code12 48 (by decide) (by decide) pc12
    (publish 7 16) (by decide) (decode48 m12 bd12) rt13
  have cpu13 : cpuStep s12 (publish 7 16) = s13 := by
    change {cpuAdvance s12 4 with mem := store64Mem mid2 (s12.reg 11 + (16#12).signExtend 64) (s12.reg 7)} = _
    have v : s12.reg 7 = used m a := usage
    rw [ptr12,v]
    <;> rfl
  change StateAgrees e.canRead m13 (cpuStep s12 (publish 7 16)) at ag13
  rw [cpu13] at ag13
  have pc13 : s13.pc = pcAt e 52 := advanceAt (s := s12) (i := 48) pc12 4
  have obs13 : (⟨s12.pc, s12.reg 2, accesses s12 (publish 7 16), none⟩ : Event) = atStep e a 48 :=
    Event.mk.injEq .. |>.mpr ⟨pc12, keep 2 (by decide), congrArg (fun p => [DataAccess.mk true p 8]) ptr12, rfl⟩
  let s14 := cpuPut (cpuAdvance s13 2) 10 0
  obtain ⟨m14,rt14,bd14,ag14,sys14⟩ := retireStatus m13 s13 ag13 bd13 0 (by decide)
  have step14 := step16 ag13 bd13 code13 52 (by decide) (by decide) pc13 (by decide)
    (cStatus 0) (by decide) (decodeStatus m13 bd13) rt14
  have cpu14 : cpuStep s13 (cStatus 0) = s14 := rfl
  change StateAgrees e.canRead m14 s14 at ag14
  have pc14 : s14.pc = pcAt e 54 := advanceAt (s := s13) (i := 52) pc13 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28) : s14.reg r = e.cpu.reg r :=
    (putOther s13 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s14.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt15,_,ag15,sys15⟩ := retireReturn m14 s14 ag14 bd14 even
  have step15 := step16 ag14 bd14 code13 54 (by decide) (by decide) pc14 (by decide)
    returnInst (by decide) (decodeRet m14 bd14) rt15
  let final : Final := ⟨mf, cpuStep s14 returnInst⟩
  have obs14 : (⟨s13.pc, s13.reg 2, accesses s13 (cStatus 0), none⟩ : Event) = atStep e a 52 := by
    rw [pc13];exact Event.mk.injEq .. |>.mpr ⟨rfl,keep 2 (by decide),rfl,rfl⟩
  have obs15 : (⟨s14.pc, s14.reg 2, accesses s14 returnInst, none⟩ : Event) = atStep e a 54 := by
    rw [pc14, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m14 s14 mf final.cpu [atStep e a 54] := by
    rw [← obs15]
    exact .last rfl step15 rfl ag15
  have walk := toNext (e := e) step1 ag1 cpu1 rfl obs1
    (toNext (e := e) step2 ag2 cpu2 rfl obs2
    (toNext (e := e) step3 ag3 cpu3 rfl obs3
    (toNext (e := e) step4 ag4 cpu4 rfl obs4
    (toNext (e := e) step5 ag5 cpu5 rfl obs5
    (toNext (e := e) step6 ag6 cpu6 rfl obs6
    (toNext (e := e) step7 ag7 cpu7 rfl obs7
    (toNext (e := e) step8 ag8 cpu8 rfl obs8
    (toNext (e := e) step9 ag9 cpu9 rfl obs9
    (toNext (e := e) step10 ag10 cpu10 rfl obs10
    (toNext (e := e) step11 ag11 cpu11 rfl obs11
    (toNext (e := e) step12 ag12 cpu12 rfl obs12
    (toNext (e := e) step13 ag13 cpu13 rfl obs13
    (toNext (e := e) step14 ag14 cpu14 rfl obs14 last)))))))))))))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    exact walk
  have sys := sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans (sys6.trans (sys7.trans (sys8.trans (sys9.trans (sys10.trans (sys11.trans (sys12.trans (sys13.trans (sys14.trans (sys15))))))))))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩⟩
  · change s14.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s13 2 10 0 (by decide)
    rw [hz]; rfl
  · rw [ref_eq he]
    exact retainLast (a := a) (d := 0) (before := mid2) (after := post) he.outFits (by decide)
      (retained (a := a) (before := mid) he.first
        ⟨(slots m a).isLt,u64At_store64Mem e.cpu.mem a.out _ he.first⟩
        (store64Mem_outside mid _ (available m a) he.second))
      (store64Mem_outside mid2 _ (used m a) he.third)
  · rw [ref_eq he]
    exact retainLast (a := a) (d := 8) (before := mid2) (after := post) he.outFits (by decide)
      ⟨(available m a).isLt,u64At_store64Mem mid _ _ he.second⟩
      (store64Mem_outside mid2 _ (used m a) he.third)
  · rw [ref_eq he]
    exact ⟨(used m a).isLt,u64At_store64Mem mid2 _ _ he.third⟩
  · intro q hq
    exact (frame13 q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.NodePeerRoom
