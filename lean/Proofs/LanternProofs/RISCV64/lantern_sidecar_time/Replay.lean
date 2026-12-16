import LanternProofs.RISCV64.lantern_sidecar_time.Arithmetic
import LanternProofs.SidecarTime.Arithmetic

noncomputable section
namespace Lantern.Proofs.RISCV64.lantern_sidecar_time

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option pp.proofs false
set_option maxHeartbeats 16000000

open Lantern.Proofs.SidecarTime
open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions alu accesses mulOp mulhuOp)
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
def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.cpu.reg 2,
    if i = 0 then [⟨false, addr (a.view + 0), 8⟩] else
    if i = 4 then [⟨false, addr (a.view + 8), 8⟩] else
    if i = 16 then [⟨false, addr (a.view + 16), 8⟩] else
    if i = 44 then [⟨false, addr (a.view + 24), 8⟩] else
    if i = 48 then [⟨false, addr (a.view + 32), 8⟩] else
    if i = 72 then [⟨false, addr (a.view + 40), 8⟩] else
    if i = 76 then [⟨false, addr (a.view + 48), 8⟩] else
    if i = 104 then [⟨true, addr a.out, 8⟩] else [], none⟩

def footprint (e : Env) (_m : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,68,72,76,80,84,88,92,96,100,104,108,110].map (atStep e a)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : result m a (final.cpu.reg 10).toNat final.cpu.mem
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


def Saved (r : Reg) := r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29 ∧ r ≠ 30
instance (r : Reg) : Decidable (Saved r) := by unfold Saved; infer_instance

private theorem avoid : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    Saved (BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]) := by decide

theorem mulhu_product (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Unsigned .Unsigned x y .High =
      BitVec.ofNat 64 ((x.toNat * y.toNat) / 2 ^ 64) := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hprod : x.toNat * y.toNat < 2 ^ 128 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
    exact h
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [Sail.BitVec.toNatInt, to_bits_truncate, Sail.get_slice_int,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', BitVec.toNat_ofNat,
    Nat.shiftRight_zero, BitVec.toNat_ofInt]
  have hmul_int : Int.ofNat x.toNat * Int.ofNat y.toNat = Int.ofNat (x.toNat * y.toNat) := rfl
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (2 * ((64 : Nat) : Int) - 1).toNat - 64 + 1 = 64 := by decide
  rw [hmul_int, hexp129, hexp128, hexp64]
  have hmod129 : Int.ofNat (x.toNat * y.toNat) % ↑(2 ^ 129 : Nat) = Int.ofNat (x.toNat * y.toNat) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))
  rw [hmod129, show (Int.ofNat (x.toNat * y.toNat)).toNat = x.toNat * y.toNat from rfl,
    Nat.mod_eq_of_lt hprod, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hdiv64 : (x.toNat * y.toNat) / 2 ^ 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hdiv64, Nat.mod_eq_of_lt hdiv64]


theorem mul_product (x y : BitVec 64) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x * y := by
  have eq : x * y = BitVec.ofInt 64 (x.toInt * y.toInt) := by
    rw [BitVec.ofInt_mul, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  unfold mult_to_bits_half
  simp only [to_bits_truncate, Sail.get_slice_int, Sail.BitVec.extractLsb, BitVec.extractLsb,
    BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero, BitVec.toNat_ofInt,
    BitVec.toNat_setWidth]
  have hexp129 : (0 + (2 * ((64 : Nat) : Int)).toNat + 1 : Nat) = 129 := by decide
  have hexp128 : (2 * ((64 : Nat) : Int)).toNat = 128 := by decide
  have hexp64 : (((64 : Nat) : Int) - 1).toNat - 0 + 1 = 64 := by decide
  rw [hexp129, hexp128, hexp64]

  have dvd : (↑(2 ^ 64 : Nat) : Int) ∣ ↑(2 ^ 129 : Nat) := by decide
  have eq' := Int.emod_emod_of_dvd (x.toInt * y.toInt) dvd
  have nn : 0 ≤ x.toInt * y.toInt % (2 ^ 129 : Int) := Int.emod_nonneg _ (by decide)
  omega


private theorem retReg (s : CPU) (r : Reg) :
    (cpuStep s returnInst).reg r = s.reg r := rfl

private theorem sameStore (s : CPU) (m : Lantern.Reference.Memory) (r : Reg) :
    ({ cpuAdvance s 4 with mem := m } : CPU).reg r = s.reg r := rfl

private theorem loadFacts {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) (off : Nat)
    (small : off + 8 ≤ viewBytes) (multiple : off % 8 = 0) :
    Fits (a.view+off) 8 ∧ RAMWindow (addr (a.view+off)) 8 ∧
    (addr (a.view+off)).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr (a.view+off)) 8 = true := by
  have hf := he.viewFit
  have hw := ha.2.2.1
  have al := he.viewAligned
  refine ⟨?_, ?_, ?_, bytePermissions fun _ hj => ha.2.1.readPerm _ (addr_within_sub he.viewFit small hj)⟩
  · unfold Fits at hf ⊢
    omega
  · unfold Fits viewBytes at hf
    unfold viewBytes at small
    unfold RAMWindow at hw ⊢
    rw [exactWord (by omega : a.view < 2^64)] at hw
    rw [exactWord (by omega : a.view+off < 2^64)]
    omega
  · unfold Fits viewBytes at hf
    unfold viewBytes at small
    rw [exactWord (by omega : a.view+off < 2^64)]
    omega

theorem endStatus {m : SailMachine} {s : CPU} {e : Env}
    (ag : StateAgrees e.canRead m s) (bd : ScalarBoard m) (hc : Placed e.canRead e.base s.mem)
    (pc : s.pc = pcAt e 108) :
    ∃ n, stepScalar.run m = .ok (some (cStatus 0)) n ∧ ScalarBoard n ∧
      StateAgrees e.canRead n (cpuPut (cpuAdvance s 2) 10 0) ∧ SystemRegistersAgree m n := by
  obtain ⟨n,rt,b,a,sys⟩ := retireStatus m s ag bd 0 (by decide)
  exact ⟨n, step16 ag bd hc 108 (by decide) (by decide) pc (by decide)
    (cStatus 0) (by decide) (decode108 m bd) rt, b,a,sys⟩

theorem endReturn {m : SailMachine} {s : CPU} {e : Env}
    (ag : StateAgrees e.canRead m s) (bd : ScalarBoard m) (hc : Placed e.canRead e.base s.mem)
    (pc : s.pc = pcAt e 110) (even : (s.reg 1).toNat % 2 = 0) :
    ∃ n, stepScalar.run m = .ok (some returnInst) n ∧
      StateAgrees e.canRead n (cpuStep s returnInst) ∧ SystemRegistersAgree m n := by
  obtain ⟨n,rt,_,a,sys⟩ := retireReturn m s ag bd even
  exact ⟨n, step16 ag bd hc 110 (by decide) (by decide) pc (by decide)
    returnInst (by decide) (decode110 m bd) rt, a,sys⟩

attribute [local irreducible] field ref sat flag later finalizedHit

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl
  have input : s0.reg 10 = addr a.view := h.argRegs 0 (by simp [argsList])
  have output : s0.reg 11 = addr a.out := h.argRegs 1 (by simp [argsList])
  have saved0 (r : Reg) (_ : Saved r) : s0.reg r = e.cpu.reg r := rfl
  have memory0 : s0.mem = e.cpu.mem := rfl
  have code0 : Placed e.canRead e.base s0.mem := code
  have ptr0 : s0.reg 10 = addr a.view := input

  let v1 : Addr := addr (field m a 0)
  let s1 := cpuPut (cpuAdvance s0 4) 5 v1
  obtain ⟨fit1,win1,al1,hr1⟩ := loadFacts ha he 0 (by decide) (by decide)
  have src1 : s0.reg 10 + (0#12).signExtend 64 = addr (a.view + 0) := by
    rw [ptr0, show addr (a.view+0) = addr a.view + addr 0 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m1,rt1,bd1,ag1,sys1⟩ := retire_load_8 m0 s0 ag0 bd0 4 10 5 0
    (src1.symm ▸ win1) (src1.symm ▸ al1) (src1.symm ▸ hr1)
  have cpu1 : cpuStep s0 (readAt 5 10 0) = s1 := by
    change cpuPut (cpuAdvance s0 4) 5 (read64Mem s0.mem (s0.reg 10 + (0#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s0 4) 5) ?_
    rw [src1, show s0.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit1]
    simp only [v1,field,addr]
  change StateAgrees e.canRead m1 (cpuStep s0 (readAt 5 10 0)) at ag1
  rw [cpu1] at ag1
  have step1 := step32 ag0 bd0 code0 0 (by decide) (by decide) pc0 (readAt 5 10 0)
    (by decide) (decode0 m0 bd0) rt1
  have memory1 : s1.mem = e.cpu.mem := by
    simp only [s1,cpuPut_mem,cpuAdvance_mem,memory0]
  have code1 : Placed e.canRead e.base s1.mem := by rw [memory1]; exact code
  have pc1 : s1.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have obs1 : (⟨s0.pc, s0.reg 2, accesses s0 (readAt 5 10 0), none⟩ : Event) = atStep e a 0 :=
    Event.mk.injEq .. |>.mpr ⟨pc0, saved0 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src1, rfl⟩
  have saved1 (r : Reg) (hr : Saved r) : s1.reg r = e.cpu.reg r :=
    (putOther s0 4 5 r v1 hr.2.1).trans (saved0 r hr)
  have ptr1 : s1.reg 10 = addr a.view := (putOther s0 4 5 10 v1 (by decide)).trans ptr0
  have g1_5 : s1.reg 5 = v1 := putSelf s0 4 5 v1 (by decide)

  let v2 : Addr := addr (field m a 8)
  let s2 := cpuPut (cpuAdvance s1 4) 6 v2
  obtain ⟨fit2,win2,al2,hr2⟩ := loadFacts ha he 8 (by decide) (by decide)
  have src2 : s1.reg 10 + (8#12).signExtend 64 = addr (a.view + 8) := by
    rw [ptr1, show addr (a.view+8) = addr a.view + addr 8 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m2,rt2,bd2,ag2,sys2⟩ := retire_load_8 m1 s1 ag1 bd1 4 10 6 8
    (src2.symm ▸ win2) (src2.symm ▸ al2) (src2.symm ▸ hr2)
  have cpu2 : cpuStep s1 (readAt 6 10 8) = s2 := by
    change cpuPut (cpuAdvance s1 4) 6 (read64Mem s1.mem (s1.reg 10 + (8#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s1 4) 6) ?_
    rw [src2, memory1, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit2]
    simp only [v2,field,addr]
  change StateAgrees e.canRead m2 (cpuStep s1 (readAt 6 10 8)) at ag2
  rw [cpu2] at ag2
  have step2 := step32 ag1 bd1 code1 4 (by decide) (by decide) pc1 (readAt 6 10 8)
    (by decide) (decode4 m1 bd1) rt2
  have memory2 : s2.mem = e.cpu.mem := by
    simp only [s2,cpuPut_mem,cpuAdvance_mem,memory1]
  have code2 : Placed e.canRead e.base s2.mem := by rw [memory2]; exact code
  have pc2 : s2.pc = pcAt e 8 := advanceAt (s := s1) (i := 4) pc1 4
  have obs2 : (⟨s1.pc, s1.reg 2, accesses s1 (readAt 6 10 8), none⟩ : Event) = atStep e a 4 :=
    Event.mk.injEq .. |>.mpr ⟨pc1, saved1 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src2, rfl⟩
  have saved2 (r : Reg) (hr : Saved r) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 6 r v2 hr.2.2.1).trans (saved1 r hr)
  have ptr2 : s2.reg 10 = addr a.view := (putOther s1 4 6 10 v2 (by decide)).trans ptr1
  have g2_5 : s2.reg 5 = v1 := (putOther s1 4 6 5 v2 (by decide)).trans g1_5
  have g2_6 : s2.reg 6 = v2 := putSelf s1 4 6 v2 (by decide)

  let v3 : Addr := addr (field m a 0 * field m a 8 / 2^64)
  let s3 := cpuPut (cpuAdvance s2 4) 7 v3
  obtain ⟨m3,rt3,bd3,ag3,sys3⟩ := retireMultiply m2 s2 ag2 bd2 7 5 6 mulhuOp
  have cpu3 : cpuStep s2 (mulReg 7 5 6 mulhuOp) = s3 := by
    change cpuPut (cpuAdvance s2 4) 7 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s2.reg 5) (s2.reg 6) .High) = _
    refine congrArg (cpuPut (cpuAdvance s2 4) 7) ?_
    simp only [g2_5, g2_6, mulhu_product, v1, v2, exactWord (fieldLt m a 0), exactWord (fieldLt m a 8)]
    rfl
  change StateAgrees e.canRead m3 (cpuStep s2 (mulReg 7 5 6 mulhuOp)) at ag3
  rw [cpu3] at ag3
  have step3 := step32 ag2 bd2 code2 8 (by decide) (by decide) pc2 (mulReg 7 5 6 mulhuOp)
    (by decide) (decode8 m2 bd2) rt3
  have memory3 : s3.mem = e.cpu.mem := by
    simp only [s3,cpuPut_mem,cpuAdvance_mem,memory2]
  have code3 : Placed e.canRead e.base s3.mem := by rw [memory3]; exact code
  have pc3 : s3.pc = pcAt e 12 := advanceAt (s := s2) (i := 8) pc2 4
  have obs3 : (⟨s2.pc, s2.reg 2, accesses s2 (mulReg 7 5 6 mulhuOp), none⟩ : Event) = atStep e a 8 :=
    Event.mk.injEq .. |>.mpr ⟨pc2, saved2 2 (by decide), rfl, rfl⟩
  have saved3 (r : Reg) (hr : Saved r) : s3.reg r = e.cpu.reg r :=
    (putOther s2 4 7 r v3 hr.2.2.2.1).trans (saved2 r hr)
  have ptr3 : s3.reg 10 = addr a.view := (putOther s2 4 7 10 v3 (by decide)).trans ptr2
  have g3_5 : s3.reg 5 = v1 := (putOther s2 4 7 5 v3 (by decide)).trans g2_5
  have g3_6 : s3.reg 6 = v2 := (putOther s2 4 7 6 v3 (by decide)).trans g2_6
  have g3_7 : s3.reg 7 = v3 := putSelf s2 4 7 v3 (by decide)

  let v4 : Addr := addr (field m a 0 * field m a 8)
  let s4 := cpuPut (cpuAdvance s3 4) 28 v4
  obtain ⟨m4,rt4,bd4,ag4,sys4⟩ := retireMultiply m3 s3 ag3 bd3 28 5 6 mulOp
  have cpu4 : cpuStep s3 (mulReg 28 5 6 mulOp) = s4 := by
    change cpuPut (cpuAdvance s3 4) 28 (mult_to_bits_half (l := 64) .Signed .Signed (s3.reg 5) (s3.reg 6) .Low) = _
    refine congrArg (cpuPut (cpuAdvance s3 4) 28) ?_
    simp only [g3_5, g3_6, mul_product, v1, v2, addr, ← BitVec.ofNat_mul] <;> rfl
  change StateAgrees e.canRead m4 (cpuStep s3 (mulReg 28 5 6 mulOp)) at ag4
  rw [cpu4] at ag4
  have step4 := step32 ag3 bd3 code3 12 (by decide) (by decide) pc3 (mulReg 28 5 6 mulOp)
    (by decide) (decode12 m3 bd3) rt4
  have memory4 : s4.mem = e.cpu.mem := by
    simp only [s4,cpuPut_mem,cpuAdvance_mem,memory3]
  have code4 : Placed e.canRead e.base s4.mem := by rw [memory4]; exact code
  have pc4 : s4.pc = pcAt e 16 := advanceAt (s := s3) (i := 12) pc3 4
  have obs4 : (⟨s3.pc, s3.reg 2, accesses s3 (mulReg 28 5 6 mulOp), none⟩ : Event) = atStep e a 12 :=
    Event.mk.injEq .. |>.mpr ⟨pc3, saved3 2 (by decide), rfl, rfl⟩
  have saved4 (r : Reg) (hr : Saved r) : s4.reg r = e.cpu.reg r :=
    (putOther s3 4 28 r v4 hr.2.2.2.2.1).trans (saved3 r hr)
  have ptr4 : s4.reg 10 = addr a.view := (putOther s3 4 28 10 v4 (by decide)).trans ptr3
  have g4_5 : s4.reg 5 = v1 := (putOther s3 4 28 5 v4 (by decide)).trans g3_5
  have g4_7 : s4.reg 7 = v3 := (putOther s3 4 28 7 v4 (by decide)).trans g3_7
  have g4_28 : s4.reg 28 = v4 := putSelf s3 4 28 v4 (by decide)

  let v5 : Addr := addr (field m a 16)
  let s5 := cpuPut (cpuAdvance s4 4) 29 v5
  obtain ⟨fit5,win5,al5,hr5⟩ := loadFacts ha he 16 (by decide) (by decide)
  have src5 : s4.reg 10 + (16#12).signExtend 64 = addr (a.view + 16) := by
    rw [ptr4, show addr (a.view+16) = addr a.view + addr 16 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m5,rt5,bd5,ag5,sys5⟩ := retire_load_8 m4 s4 ag4 bd4 4 10 29 16
    (src5.symm ▸ win5) (src5.symm ▸ al5) (src5.symm ▸ hr5)
  have cpu5 : cpuStep s4 (readAt 29 10 16) = s5 := by
    change cpuPut (cpuAdvance s4 4) 29 (read64Mem s4.mem (s4.reg 10 + (16#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s4 4) 29) ?_
    rw [src5, memory4, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit5]
    simp only [v5,field,addr]
  change StateAgrees e.canRead m5 (cpuStep s4 (readAt 29 10 16)) at ag5
  rw [cpu5] at ag5
  have step5 := step32 ag4 bd4 code4 16 (by decide) (by decide) pc4 (readAt 29 10 16)
    (by decide) (decode16 m4 bd4) rt5
  have memory5 : s5.mem = e.cpu.mem := by
    simp only [s5,cpuPut_mem,cpuAdvance_mem,memory4]
  have code5 : Placed e.canRead e.base s5.mem := by rw [memory5]; exact code
  have pc5 : s5.pc = pcAt e 20 := advanceAt (s := s4) (i := 16) pc4 4
  have obs5 : (⟨s4.pc, s4.reg 2, accesses s4 (readAt 29 10 16), none⟩ : Event) = atStep e a 16 :=
    Event.mk.injEq .. |>.mpr ⟨pc4, saved4 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src5, rfl⟩
  have saved5 (r : Reg) (hr : Saved r) : s5.reg r = e.cpu.reg r :=
    (putOther s4 4 29 r v5 hr.2.2.2.2.2.1).trans (saved4 r hr)
  have ptr5 : s5.reg 10 = addr a.view := (putOther s4 4 29 10 v5 (by decide)).trans ptr4
  have g5_5 : s5.reg 5 = v1 := (putOther s4 4 29 5 v5 (by decide)).trans g4_5
  have g5_7 : s5.reg 7 = v3 := (putOther s4 4 29 7 v5 (by decide)).trans g4_7
  have g5_28 : s5.reg 28 = v4 := (putOther s4 4 29 28 v5 (by decide)).trans g4_28
  have g5_29 : s5.reg 29 = v5 := putSelf s4 4 29 v5 (by decide)

  let v6 : Addr := addr (field m a 0 * field m a 8 + field m a 16)
  let s6 := cpuPut (cpuAdvance s5 4) 30 v6
  obtain ⟨m6,rt6,bd6,ag6,sys6⟩ := retireADD m5 s5 ag5 bd5 30 28 29
  have cpu6 : cpuStep s5 (alu 30 28 29 .ADD) = s6 := by
    change cpuPut (cpuAdvance s5 4) 30 (s5.reg 28 + s5.reg 29) = _
    refine congrArg (cpuPut (cpuAdvance s5 4) 30) ?_
    simp only [g5_28, g5_29, v4, v5, addr, ← BitVec.ofNat_add] <;> rfl
  change StateAgrees e.canRead m6 (cpuStep s5 (alu 30 28 29 .ADD)) at ag6
  rw [cpu6] at ag6
  have step6 := step32 ag5 bd5 code5 20 (by decide) (by decide) pc5 (alu 30 28 29 .ADD)
    (by decide) (decode20 m5 bd5) rt6
  have memory6 : s6.mem = e.cpu.mem := by
    simp only [s6,cpuPut_mem,cpuAdvance_mem,memory5]
  have code6 : Placed e.canRead e.base s6.mem := by rw [memory6]; exact code
  have pc6 : s6.pc = pcAt e 24 := advanceAt (s := s5) (i := 20) pc5 4
  have obs6 : (⟨s5.pc, s5.reg 2, accesses s5 (alu 30 28 29 .ADD), none⟩ : Event) = atStep e a 20 :=
    Event.mk.injEq .. |>.mpr ⟨pc5, saved5 2 (by decide), rfl, rfl⟩
  have saved6 (r : Reg) (hr : Saved r) : s6.reg r = e.cpu.reg r :=
    (putOther s5 4 30 r v6 hr.2.2.2.2.2.2).trans (saved5 r hr)
  have ptr6 : s6.reg 10 = addr a.view := (putOther s5 4 30 10 v6 (by decide)).trans ptr5
  have g6_5 : s6.reg 5 = v1 := (putOther s5 4 30 5 v6 (by decide)).trans g5_5
  have g6_7 : s6.reg 7 = v3 := (putOther s5 4 30 7 v6 (by decide)).trans g5_7
  have g6_28 : s6.reg 28 = v4 := (putOther s5 4 30 28 v6 (by decide)).trans g5_28
  have g6_30 : s6.reg 30 = v6 := putSelf s5 4 30 v6 (by decide)

  let v7 : Addr := if v6.toNat < v4.toNat then 1 else 0
  let s7 := cpuPut (cpuAdvance s6 4) 29 v7
  obtain ⟨m7,rt7,bd7,ag7,sys7⟩ := retireSLTU m6 s6 ag6 bd6 29 30 28
  have cpu7 : cpuStep s6 (alu 29 30 28 .SLTU) = s7 := by
    change cpuPut (cpuAdvance s6 4) 29 (if (s6.reg 30).toNat < (s6.reg 28).toNat then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s6 4) 29) ?_
    rw [g6_30, g6_28] <;> rfl
  change StateAgrees e.canRead m7 (cpuStep s6 (alu 29 30 28 .SLTU)) at ag7
  rw [cpu7] at ag7
  have step7 := step32 ag6 bd6 code6 24 (by decide) (by decide) pc6 (alu 29 30 28 .SLTU)
    (by decide) (decode24 m6 bd6) rt7
  have memory7 : s7.mem = e.cpu.mem := by
    simp only [s7,cpuPut_mem,cpuAdvance_mem,memory6]
  have code7 : Placed e.canRead e.base s7.mem := by rw [memory7]; exact code
  have pc7 : s7.pc = pcAt e 28 := advanceAt (s := s6) (i := 24) pc6 4
  have obs7 : (⟨s6.pc, s6.reg 2, accesses s6 (alu 29 30 28 .SLTU), none⟩ : Event) = atStep e a 24 :=
    Event.mk.injEq .. |>.mpr ⟨pc6, saved6 2 (by decide), rfl, rfl⟩
  have saved7 (r : Reg) (hr : Saved r) : s7.reg r = e.cpu.reg r :=
    (putOther s6 4 29 r v7 hr.2.2.2.2.2.1).trans (saved6 r hr)
  have ptr7 : s7.reg 10 = addr a.view := (putOther s6 4 29 10 v7 (by decide)).trans ptr6
  have g7_5 : s7.reg 5 = v1 := (putOther s6 4 29 5 v7 (by decide)).trans g6_5
  have g7_7 : s7.reg 7 = v3 := (putOther s6 4 29 7 v7 (by decide)).trans g6_7
  have g7_30 : s7.reg 30 = v6 := (putOther s6 4 29 30 v7 (by decide)).trans g6_30
  have g7_29 : s7.reg 29 = v7 := putSelf s6 4 29 v7 (by decide)

  let v8 : Addr := v3 ||| v7
  let s8 := cpuPut (cpuAdvance s7 4) 7 v8
  obtain ⟨m8,rt8,bd8,ag8,sys8⟩ := retireOr m7 s7 ag7 bd7 7 7 29
  have cpu8 : cpuStep s7 (alu 7 7 29 .OR) = s8 := by
    change cpuPut (cpuAdvance s7 4) 7 (s7.reg 7 ||| s7.reg 29) = _
    refine congrArg (cpuPut (cpuAdvance s7 4) 7) ?_
    rw [g7_7, g7_29] <;> rfl
  change StateAgrees e.canRead m8 (cpuStep s7 (alu 7 7 29 .OR)) at ag8
  rw [cpu8] at ag8
  have step8 := step32 ag7 bd7 code7 28 (by decide) (by decide) pc7 (alu 7 7 29 .OR)
    (by decide) (decode28 m7 bd7) rt8
  have memory8 : s8.mem = e.cpu.mem := by
    simp only [s8,cpuPut_mem,cpuAdvance_mem,memory7]
  have code8 : Placed e.canRead e.base s8.mem := by rw [memory8]; exact code
  have pc8 : s8.pc = pcAt e 32 := advanceAt (s := s7) (i := 28) pc7 4
  have obs8 : (⟨s7.pc, s7.reg 2, accesses s7 (alu 7 7 29 .OR), none⟩ : Event) = atStep e a 28 :=
    Event.mk.injEq .. |>.mpr ⟨pc7, saved7 2 (by decide), rfl, rfl⟩
  have saved8 (r : Reg) (hr : Saved r) : s8.reg r = e.cpu.reg r :=
    (putOther s7 4 7 r v8 hr.2.2.2.1).trans (saved7 r hr)
  have ptr8 : s8.reg 10 = addr a.view := (putOther s7 4 7 10 v8 (by decide)).trans ptr7
  have g8_5 : s8.reg 5 = v1 := (putOther s7 4 7 5 v8 (by decide)).trans g7_5
  have g8_7 : s8.reg 7 = v8 := putSelf s7 4 7 v8 (by decide)
  have g8_30 : s8.reg 30 = v6 := (putOther s7 4 7 30 v8 (by decide)).trans g7_30

  let v9 : Addr := if 0 < v8.toNat then 1 else 0
  let s9 := cpuPut (cpuAdvance s8 4) 7 v9
  obtain ⟨m9,rt9,bd9,ag9,sys9⟩ := retireSLTU m8 s8 ag8 bd8 7 0 7
  have cpu9 : cpuStep s8 (alu 7 0 7 .SLTU) = s9 := by
    change cpuPut (cpuAdvance s8 4) 7 (if (s8.reg 0).toNat < (s8.reg 7).toNat then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s8 4) 7) ?_
    rw [show (s8.reg 0).toNat = 0 by rfl, g8_7] <;> rfl
  change StateAgrees e.canRead m9 (cpuStep s8 (alu 7 0 7 .SLTU)) at ag9
  rw [cpu9] at ag9
  have step9 := step32 ag8 bd8 code8 32 (by decide) (by decide) pc8 (alu 7 0 7 .SLTU)
    (by decide) (decode32 m8 bd8) rt9
  have memory9 : s9.mem = e.cpu.mem := by
    simp only [s9,cpuPut_mem,cpuAdvance_mem,memory8]
  have code9 : Placed e.canRead e.base s9.mem := by rw [memory9]; exact code
  have pc9 : s9.pc = pcAt e 36 := advanceAt (s := s8) (i := 32) pc8 4
  have obs9 : (⟨s8.pc, s8.reg 2, accesses s8 (alu 7 0 7 .SLTU), none⟩ : Event) = atStep e a 32 :=
    Event.mk.injEq .. |>.mpr ⟨pc8, saved8 2 (by decide), rfl, rfl⟩
  have saved9 (r : Reg) (hr : Saved r) : s9.reg r = e.cpu.reg r :=
    (putOther s8 4 7 r v9 hr.2.2.2.1).trans (saved8 r hr)
  have ptr9 : s9.reg 10 = addr a.view := (putOther s8 4 7 10 v9 (by decide)).trans ptr8
  have g9_5 : s9.reg 5 = v1 := (putOther s8 4 7 5 v9 (by decide)).trans g8_5
  have g9_7 : s9.reg 7 = v9 := putSelf s8 4 7 v9 (by decide)
  have g9_30 : s9.reg 30 = v6 := (putOther s8 4 7 30 v9 (by decide)).trans g8_30

  let v10 : Addr := 0#64 - v9
  let s10 := cpuPut (cpuAdvance s9 4) 7 v10
  obtain ⟨m10,rt10,bd10,ag10,sys10⟩ := retireSUB m9 s9 ag9 bd9 7 0 7
  have cpu10 : cpuStep s9 (alu 7 0 7 .SUB) = s10 := by
    change cpuPut (cpuAdvance s9 4) 7 (s9.reg 0 - s9.reg 7) = _
    refine congrArg (cpuPut (cpuAdvance s9 4) 7) ?_
    rw [show s9.reg 0 = 0#64 by rfl, g9_7] <;> rfl
  change StateAgrees e.canRead m10 (cpuStep s9 (alu 7 0 7 .SUB)) at ag10
  rw [cpu10] at ag10
  have step10 := step32 ag9 bd9 code9 36 (by decide) (by decide) pc9 (alu 7 0 7 .SUB)
    (by decide) (decode36 m9 bd9) rt10
  have memory10 : s10.mem = e.cpu.mem := by
    simp only [s10,cpuPut_mem,cpuAdvance_mem,memory9]
  have code10 : Placed e.canRead e.base s10.mem := by rw [memory10]; exact code
  have pc10 : s10.pc = pcAt e 40 := advanceAt (s := s9) (i := 36) pc9 4
  have obs10 : (⟨s9.pc, s9.reg 2, accesses s9 (alu 7 0 7 .SUB), none⟩ : Event) = atStep e a 36 :=
    Event.mk.injEq .. |>.mpr ⟨pc9, saved9 2 (by decide), rfl, rfl⟩
  have saved10 (r : Reg) (hr : Saved r) : s10.reg r = e.cpu.reg r :=
    (putOther s9 4 7 r v10 hr.2.2.2.1).trans (saved9 r hr)
  have ptr10 : s10.reg 10 = addr a.view := (putOther s9 4 7 10 v10 (by decide)).trans ptr9
  have g10_5 : s10.reg 5 = v1 := (putOther s9 4 7 5 v10 (by decide)).trans g9_5
  have g10_7 : s10.reg 7 = v10 := putSelf s9 4 7 v10 (by decide)
  have g10_30 : s10.reg 30 = v6 := (putOther s9 4 7 30 v10 (by decide)).trans g9_30

  let v11 : Addr := addr (sat (field m a 0 * field m a 8 + field m a 16))
  let s11 := cpuPut (cpuAdvance s10 4) 30 v11
  obtain ⟨m11,rt11,bd11,ag11,sys11⟩ := retireOr m10 s10 ag10 bd10 30 30 7
  have cpu11 : cpuStep s10 (alu 30 30 7 .OR) = s11 := by
    change cpuPut (cpuAdvance s10 4) 30 (s10.reg 30 ||| s10.reg 7) = _
    refine congrArg (cpuPut (cpuAdvance s10 4) 30) ?_
    simp only [g10_30, g10_7]
    unfold v10 v9 v8 v7 v3 v6 v4 v11
    exact productMask (fieldLt m a 0) (fieldLt m a 8) (fieldLt m a 16)
  change StateAgrees e.canRead m11 (cpuStep s10 (alu 30 30 7 .OR)) at ag11
  rw [cpu11] at ag11
  have step11 := step32 ag10 bd10 code10 40 (by decide) (by decide) pc10 (alu 30 30 7 .OR)
    (by decide) (decode40 m10 bd10) rt11
  have memory11 : s11.mem = e.cpu.mem := by
    simp only [s11,cpuPut_mem,cpuAdvance_mem,memory10]
  have code11 : Placed e.canRead e.base s11.mem := by rw [memory11]; exact code
  have pc11 : s11.pc = pcAt e 44 := advanceAt (s := s10) (i := 40) pc10 4
  have obs11 : (⟨s10.pc, s10.reg 2, accesses s10 (alu 30 30 7 .OR), none⟩ : Event) = atStep e a 40 :=
    Event.mk.injEq .. |>.mpr ⟨pc10, saved10 2 (by decide), rfl, rfl⟩
  have saved11 (r : Reg) (hr : Saved r) : s11.reg r = e.cpu.reg r :=
    (putOther s10 4 30 r v11 hr.2.2.2.2.2.2).trans (saved10 r hr)
  have ptr11 : s11.reg 10 = addr a.view := (putOther s10 4 30 10 v11 (by decide)).trans ptr10
  have g11_5 : s11.reg 5 = v1 := (putOther s10 4 30 5 v11 (by decide)).trans g10_5
  have g11_30 : s11.reg 30 = v11 := putSelf s10 4 30 v11 (by decide)

  let v12 : Addr := addr (field m a 24)
  let s12 := cpuPut (cpuAdvance s11 4) 6 v12
  obtain ⟨fit12,win12,al12,hr12⟩ := loadFacts ha he 24 (by decide) (by decide)
  have src12 : s11.reg 10 + (24#12).signExtend 64 = addr (a.view + 24) := by
    rw [ptr11, show addr (a.view+24) = addr a.view + addr 24 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m12,rt12,bd12,ag12,sys12⟩ := retire_load_8 m11 s11 ag11 bd11 4 10 6 24
    (src12.symm ▸ win12) (src12.symm ▸ al12) (src12.symm ▸ hr12)
  have cpu12 : cpuStep s11 (readAt 6 10 24) = s12 := by
    change cpuPut (cpuAdvance s11 4) 6 (read64Mem s11.mem (s11.reg 10 + (24#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s11 4) 6) ?_
    rw [src12, memory11, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit12]
    simp only [v12,field,addr]
  change StateAgrees e.canRead m12 (cpuStep s11 (readAt 6 10 24)) at ag12
  rw [cpu12] at ag12
  have step12 := step32 ag11 bd11 code11 44 (by decide) (by decide) pc11 (readAt 6 10 24)
    (by decide) (decode44 m11 bd11) rt12
  have memory12 : s12.mem = e.cpu.mem := by
    simp only [s12,cpuPut_mem,cpuAdvance_mem,memory11]
  have code12 : Placed e.canRead e.base s12.mem := by rw [memory12]; exact code
  have pc12 : s12.pc = pcAt e 48 := advanceAt (s := s11) (i := 44) pc11 4
  have obs12 : (⟨s11.pc, s11.reg 2, accesses s11 (readAt 6 10 24), none⟩ : Event) = atStep e a 44 :=
    Event.mk.injEq .. |>.mpr ⟨pc11, saved11 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src12, rfl⟩
  have saved12 (r : Reg) (hr : Saved r) : s12.reg r = e.cpu.reg r :=
    (putOther s11 4 6 r v12 hr.2.2.1).trans (saved11 r hr)
  have ptr12 : s12.reg 10 = addr a.view := (putOther s11 4 6 10 v12 (by decide)).trans ptr11
  have g12_5 : s12.reg 5 = v1 := (putOther s11 4 6 5 v12 (by decide)).trans g11_5
  have g12_30 : s12.reg 30 = v11 := (putOther s11 4 6 30 v12 (by decide)).trans g11_30
  have g12_6 : s12.reg 6 = v12 := putSelf s11 4 6 v12 (by decide)

  let v13 : Addr := addr (field m a 32)
  let s13 := cpuPut (cpuAdvance s12 4) 7 v13
  obtain ⟨fit13,win13,al13,hr13⟩ := loadFacts ha he 32 (by decide) (by decide)
  have src13 : s12.reg 10 + (32#12).signExtend 64 = addr (a.view + 32) := by
    rw [ptr12, show addr (a.view+32) = addr a.view + addr 32 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m13,rt13,bd13,ag13,sys13⟩ := retire_load_8 m12 s12 ag12 bd12 4 10 7 32
    (src13.symm ▸ win13) (src13.symm ▸ al13) (src13.symm ▸ hr13)
  have cpu13 : cpuStep s12 (readAt 7 10 32) = s13 := by
    change cpuPut (cpuAdvance s12 4) 7 (read64Mem s12.mem (s12.reg 10 + (32#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s12 4) 7) ?_
    rw [src13, memory12, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit13]
    simp only [v13,field,addr]
  change StateAgrees e.canRead m13 (cpuStep s12 (readAt 7 10 32)) at ag13
  rw [cpu13] at ag13
  have step13 := step32 ag12 bd12 code12 48 (by decide) (by decide) pc12 (readAt 7 10 32)
    (by decide) (decode48 m12 bd12) rt13
  have memory13 : s13.mem = e.cpu.mem := by
    simp only [s13,cpuPut_mem,cpuAdvance_mem,memory12]
  have code13 : Placed e.canRead e.base s13.mem := by rw [memory13]; exact code
  have pc13 : s13.pc = pcAt e 52 := advanceAt (s := s12) (i := 48) pc12 4
  have obs13 : (⟨s12.pc, s12.reg 2, accesses s12 (readAt 7 10 32), none⟩ : Event) = atStep e a 48 :=
    Event.mk.injEq .. |>.mpr ⟨pc12, saved12 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src13, rfl⟩
  have saved13 (r : Reg) (hr : Saved r) : s13.reg r = e.cpu.reg r :=
    (putOther s12 4 7 r v13 hr.2.2.2.1).trans (saved12 r hr)
  have ptr13 : s13.reg 10 = addr a.view := (putOther s12 4 7 10 v13 (by decide)).trans ptr12
  have g13_5 : s13.reg 5 = v1 := (putOther s12 4 7 5 v13 (by decide)).trans g12_5
  have g13_30 : s13.reg 30 = v11 := (putOther s12 4 7 30 v13 (by decide)).trans g12_30
  have g13_6 : s13.reg 6 = v12 := (putOther s12 4 7 6 v13 (by decide)).trans g12_6
  have g13_7 : s13.reg 7 = v13 := putSelf s12 4 7 v13 (by decide)

  let v14 : Addr := addr (field m a 24 + field m a 32)
  let s14 := cpuPut (cpuAdvance s13 4) 28 v14
  obtain ⟨m14,rt14,bd14,ag14,sys14⟩ := retireADD m13 s13 ag13 bd13 28 6 7
  have cpu14 : cpuStep s13 (alu 28 6 7 .ADD) = s14 := by
    change cpuPut (cpuAdvance s13 4) 28 (s13.reg 6 + s13.reg 7) = _
    refine congrArg (cpuPut (cpuAdvance s13 4) 28) ?_
    simp only [g13_6, g13_7, v12, v13, addr, ← BitVec.ofNat_add] <;> rfl
  change StateAgrees e.canRead m14 (cpuStep s13 (alu 28 6 7 .ADD)) at ag14
  rw [cpu14] at ag14
  have step14 := step32 ag13 bd13 code13 52 (by decide) (by decide) pc13 (alu 28 6 7 .ADD)
    (by decide) (decode52 m13 bd13) rt14
  have memory14 : s14.mem = e.cpu.mem := by
    simp only [s14,cpuPut_mem,cpuAdvance_mem,memory13]
  have code14 : Placed e.canRead e.base s14.mem := by rw [memory14]; exact code
  have pc14 : s14.pc = pcAt e 56 := advanceAt (s := s13) (i := 52) pc13 4
  have obs14 : (⟨s13.pc, s13.reg 2, accesses s13 (alu 28 6 7 .ADD), none⟩ : Event) = atStep e a 52 :=
    Event.mk.injEq .. |>.mpr ⟨pc13, saved13 2 (by decide), rfl, rfl⟩
  have saved14 (r : Reg) (hr : Saved r) : s14.reg r = e.cpu.reg r :=
    (putOther s13 4 28 r v14 hr.2.2.2.2.1).trans (saved13 r hr)
  have ptr14 : s14.reg 10 = addr a.view := (putOther s13 4 28 10 v14 (by decide)).trans ptr13
  have g14_5 : s14.reg 5 = v1 := (putOther s13 4 28 5 v14 (by decide)).trans g13_5
  have g14_30 : s14.reg 30 = v11 := (putOther s13 4 28 30 v14 (by decide)).trans g13_30
  have g14_6 : s14.reg 6 = v12 := (putOther s13 4 28 6 v14 (by decide)).trans g13_6
  have g14_28 : s14.reg 28 = v14 := putSelf s13 4 28 v14 (by decide)

  let v15 : Addr := if v14.toNat < v12.toNat then 1 else 0
  let s15 := cpuPut (cpuAdvance s14 4) 7 v15
  obtain ⟨m15,rt15,bd15,ag15,sys15⟩ := retireSLTU m14 s14 ag14 bd14 7 28 6
  have cpu15 : cpuStep s14 (alu 7 28 6 .SLTU) = s15 := by
    change cpuPut (cpuAdvance s14 4) 7 (if (s14.reg 28).toNat < (s14.reg 6).toNat then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s14 4) 7) ?_
    rw [g14_28, g14_6] <;> rfl
  change StateAgrees e.canRead m15 (cpuStep s14 (alu 7 28 6 .SLTU)) at ag15
  rw [cpu15] at ag15
  have step15 := step32 ag14 bd14 code14 56 (by decide) (by decide) pc14 (alu 7 28 6 .SLTU)
    (by decide) (decode56 m14 bd14) rt15
  have memory15 : s15.mem = e.cpu.mem := by
    simp only [s15,cpuPut_mem,cpuAdvance_mem,memory14]
  have code15 : Placed e.canRead e.base s15.mem := by rw [memory15]; exact code
  have pc15 : s15.pc = pcAt e 60 := advanceAt (s := s14) (i := 56) pc14 4
  have obs15 : (⟨s14.pc, s14.reg 2, accesses s14 (alu 7 28 6 .SLTU), none⟩ : Event) = atStep e a 56 :=
    Event.mk.injEq .. |>.mpr ⟨pc14, saved14 2 (by decide), rfl, rfl⟩
  have saved15 (r : Reg) (hr : Saved r) : s15.reg r = e.cpu.reg r :=
    (putOther s14 4 7 r v15 hr.2.2.2.1).trans (saved14 r hr)
  have ptr15 : s15.reg 10 = addr a.view := (putOther s14 4 7 10 v15 (by decide)).trans ptr14
  have g15_5 : s15.reg 5 = v1 := (putOther s14 4 7 5 v15 (by decide)).trans g14_5
  have g15_30 : s15.reg 30 = v11 := (putOther s14 4 7 30 v15 (by decide)).trans g14_30
  have g15_28 : s15.reg 28 = v14 := (putOther s14 4 7 28 v15 (by decide)).trans g14_28
  have g15_7 : s15.reg 7 = v15 := putSelf s14 4 7 v15 (by decide)

  let v16 : Addr := 0#64 - v15
  let s16 := cpuPut (cpuAdvance s15 4) 7 v16
  obtain ⟨m16,rt16,bd16,ag16,sys16⟩ := retireSUB m15 s15 ag15 bd15 7 0 7
  have cpu16 : cpuStep s15 (alu 7 0 7 .SUB) = s16 := by
    change cpuPut (cpuAdvance s15 4) 7 (s15.reg 0 - s15.reg 7) = _
    refine congrArg (cpuPut (cpuAdvance s15 4) 7) ?_
    rw [show s15.reg 0 = 0#64 by rfl, g15_7] <;> rfl
  change StateAgrees e.canRead m16 (cpuStep s15 (alu 7 0 7 .SUB)) at ag16
  rw [cpu16] at ag16
  have step16 := step32 ag15 bd15 code15 60 (by decide) (by decide) pc15 (alu 7 0 7 .SUB)
    (by decide) (decode60 m15 bd15) rt16
  have memory16 : s16.mem = e.cpu.mem := by
    simp only [s16,cpuPut_mem,cpuAdvance_mem,memory15]
  have code16 : Placed e.canRead e.base s16.mem := by rw [memory16]; exact code
  have pc16 : s16.pc = pcAt e 64 := advanceAt (s := s15) (i := 60) pc15 4
  have obs16 : (⟨s15.pc, s15.reg 2, accesses s15 (alu 7 0 7 .SUB), none⟩ : Event) = atStep e a 60 :=
    Event.mk.injEq .. |>.mpr ⟨pc15, saved15 2 (by decide), rfl, rfl⟩
  have saved16 (r : Reg) (hr : Saved r) : s16.reg r = e.cpu.reg r :=
    (putOther s15 4 7 r v16 hr.2.2.2.1).trans (saved15 r hr)
  have ptr16 : s16.reg 10 = addr a.view := (putOther s15 4 7 10 v16 (by decide)).trans ptr15
  have g16_5 : s16.reg 5 = v1 := (putOther s15 4 7 5 v16 (by decide)).trans g15_5
  have g16_30 : s16.reg 30 = v11 := (putOther s15 4 7 30 v16 (by decide)).trans g15_30
  have g16_28 : s16.reg 28 = v14 := (putOther s15 4 7 28 v16 (by decide)).trans g15_28
  have g16_7 : s16.reg 7 = v16 := putSelf s15 4 7 v16 (by decide)

  let v17 : Addr := addr (sat (field m a 24 + field m a 32))
  let s17 := cpuPut (cpuAdvance s16 4) 28 v17
  obtain ⟨m17,rt17,bd17,ag17,sys17⟩ := retireOr m16 s16 ag16 bd16 28 28 7
  have cpu17 : cpuStep s16 (alu 28 28 7 .OR) = s17 := by
    change cpuPut (cpuAdvance s16 4) 28 (s16.reg 28 ||| s16.reg 7) = _
    refine congrArg (cpuPut (cpuAdvance s16 4) 28) ?_
    simp only [g16_28,g16_7,v16,v15,v14,v12]
    simp only [carry (fieldLt m a 24) (fieldLt m a 32)]
    exact mask _
  change StateAgrees e.canRead m17 (cpuStep s16 (alu 28 28 7 .OR)) at ag17
  rw [cpu17] at ag17
  have step17 := step32 ag16 bd16 code16 64 (by decide) (by decide) pc16 (alu 28 28 7 .OR)
    (by decide) (decode64 m16 bd16) rt17
  have memory17 : s17.mem = e.cpu.mem := by
    simp only [s17,cpuPut_mem,cpuAdvance_mem,memory16]
  have code17 : Placed e.canRead e.base s17.mem := by rw [memory17]; exact code
  have pc17 : s17.pc = pcAt e 68 := advanceAt (s := s16) (i := 64) pc16 4
  have obs17 : (⟨s16.pc, s16.reg 2, accesses s16 (alu 28 28 7 .OR), none⟩ : Event) = atStep e a 64 :=
    Event.mk.injEq .. |>.mpr ⟨pc16, saved16 2 (by decide), rfl, rfl⟩
  have saved17 (r : Reg) (hr : Saved r) : s17.reg r = e.cpu.reg r :=
    (putOther s16 4 28 r v17 hr.2.2.2.2.1).trans (saved16 r hr)
  have ptr17 : s17.reg 10 = addr a.view := (putOther s16 4 28 10 v17 (by decide)).trans ptr16
  have g17_5 : s17.reg 5 = v1 := (putOther s16 4 28 5 v17 (by decide)).trans g16_5
  have g17_30 : s17.reg 30 = v11 := (putOther s16 4 28 30 v17 (by decide)).trans g16_30
  have g17_28 : s17.reg 28 = v17 := putSelf s16 4 28 v17 (by decide)

  let v18 : Addr := if later m a then 1 else 0
  let s18 := cpuPut (cpuAdvance s17 4) 30 v18
  obtain ⟨m18,rt18,bd18,ag18,sys18⟩ := retireSLTU m17 s17 ag17 bd17 30 28 30
  have cpu18 : cpuStep s17 (alu 30 28 30 .SLTU) = s18 := by
    change cpuPut (cpuAdvance s17 4) 30 (if (s17.reg 28).toNat < (s17.reg 30).toNat then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s17 4) 30) ?_
    simp only [g17_28, g17_30, v17, v11, exactWord (capLt _),v18,later]
  change StateAgrees e.canRead m18 (cpuStep s17 (alu 30 28 30 .SLTU)) at ag18
  rw [cpu18] at ag18
  have step18 := step32 ag17 bd17 code17 68 (by decide) (by decide) pc17 (alu 30 28 30 .SLTU)
    (by decide) (decode68 m17 bd17) rt18
  have memory18 : s18.mem = e.cpu.mem := by
    simp only [s18,cpuPut_mem,cpuAdvance_mem,memory17]
  have code18 : Placed e.canRead e.base s18.mem := by rw [memory18]; exact code
  have pc18 : s18.pc = pcAt e 72 := advanceAt (s := s17) (i := 68) pc17 4
  have obs18 : (⟨s17.pc, s17.reg 2, accesses s17 (alu 30 28 30 .SLTU), none⟩ : Event) = atStep e a 68 :=
    Event.mk.injEq .. |>.mpr ⟨pc17, saved17 2 (by decide), rfl, rfl⟩
  have saved18 (r : Reg) (hr : Saved r) : s18.reg r = e.cpu.reg r :=
    (putOther s17 4 30 r v18 hr.2.2.2.2.2.2).trans (saved17 r hr)
  have ptr18 : s18.reg 10 = addr a.view := (putOther s17 4 30 10 v18 (by decide)).trans ptr17
  have g18_5 : s18.reg 5 = v1 := (putOther s17 4 30 5 v18 (by decide)).trans g17_5
  have g18_30 : s18.reg 30 = v18 := putSelf s17 4 30 v18 (by decide)

  let v19 : Addr := addr (field m a 40)
  let s19 := cpuPut (cpuAdvance s18 4) 6 v19
  obtain ⟨fit19,win19,al19,hr19⟩ := loadFacts ha he 40 (by decide) (by decide)
  have src19 : s18.reg 10 + (40#12).signExtend 64 = addr (a.view + 40) := by
    rw [ptr18, show addr (a.view+40) = addr a.view + addr 40 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m19,rt19,bd19,ag19,sys19⟩ := retire_load_8 m18 s18 ag18 bd18 4 10 6 40
    (src19.symm ▸ win19) (src19.symm ▸ al19) (src19.symm ▸ hr19)
  have cpu19 : cpuStep s18 (readAt 6 10 40) = s19 := by
    change cpuPut (cpuAdvance s18 4) 6 (read64Mem s18.mem (s18.reg 10 + (40#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s18 4) 6) ?_
    rw [src19, memory18, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit19]
    simp only [v19,field,addr]
  change StateAgrees e.canRead m19 (cpuStep s18 (readAt 6 10 40)) at ag19
  rw [cpu19] at ag19
  have step19 := step32 ag18 bd18 code18 72 (by decide) (by decide) pc18 (readAt 6 10 40)
    (by decide) (decode72 m18 bd18) rt19
  have memory19 : s19.mem = e.cpu.mem := by
    simp only [s19,cpuPut_mem,cpuAdvance_mem,memory18]
  have code19 : Placed e.canRead e.base s19.mem := by rw [memory19]; exact code
  have pc19 : s19.pc = pcAt e 76 := advanceAt (s := s18) (i := 72) pc18 4
  have obs19 : (⟨s18.pc, s18.reg 2, accesses s18 (readAt 6 10 40), none⟩ : Event) = atStep e a 72 :=
    Event.mk.injEq .. |>.mpr ⟨pc18, saved18 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src19, rfl⟩
  have saved19 (r : Reg) (hr : Saved r) : s19.reg r = e.cpu.reg r :=
    (putOther s18 4 6 r v19 hr.2.2.1).trans (saved18 r hr)
  have ptr19 : s19.reg 10 = addr a.view := (putOther s18 4 6 10 v19 (by decide)).trans ptr18
  have g19_5 : s19.reg 5 = v1 := (putOther s18 4 6 5 v19 (by decide)).trans g18_5
  have g19_30 : s19.reg 30 = v18 := (putOther s18 4 6 30 v19 (by decide)).trans g18_30
  have g19_6 : s19.reg 6 = v19 := putSelf s18 4 6 v19 (by decide)

  let v20 : Addr := addr (field m a 48)
  let s20 := cpuPut (cpuAdvance s19 4) 7 v20
  obtain ⟨fit20,win20,al20,hr20⟩ := loadFacts ha he 48 (by decide) (by decide)
  have src20 : s19.reg 10 + (48#12).signExtend 64 = addr (a.view + 48) := by
    rw [ptr19, show addr (a.view+48) = addr a.view + addr 48 from BitVec.ofNat_add _ _]
    rfl
  obtain ⟨m20,rt20,bd20,ag20,sys20⟩ := retire_load_8 m19 s19 ag19 bd19 4 10 7 48
    (src20.symm ▸ win20) (src20.symm ▸ al20) (src20.symm ▸ hr20)
  have cpu20 : cpuStep s19 (readAt 7 10 48) = s20 := by
    change cpuPut (cpuAdvance s19 4) 7 (read64Mem s19.mem (s19.reg 10 + (48#12).signExtend 64)) = _
    refine congrArg (cpuPut (cpuAdvance s19 4) 7) ?_
    rw [src20, memory19, show e.cpu.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit20]
    simp only [v20,field,addr]
  change StateAgrees e.canRead m20 (cpuStep s19 (readAt 7 10 48)) at ag20
  rw [cpu20] at ag20
  have step20 := step32 ag19 bd19 code19 76 (by decide) (by decide) pc19 (readAt 7 10 48)
    (by decide) (decode76 m19 bd19) rt20
  have memory20 : s20.mem = e.cpu.mem := by
    simp only [s20,cpuPut_mem,cpuAdvance_mem,memory19]
  have code20 : Placed e.canRead e.base s20.mem := by rw [memory20]; exact code
  have pc20 : s20.pc = pcAt e 80 := advanceAt (s := s19) (i := 76) pc19 4
  have obs20 : (⟨s19.pc, s19.reg 2, accesses s19 (readAt 7 10 48), none⟩ : Event) = atStep e a 76 :=
    Event.mk.injEq .. |>.mpr ⟨pc19, saved19 2 (by decide), congrArg (fun p => [DataAccess.mk false p 8]) src20, rfl⟩
  have saved20 (r : Reg) (hr : Saved r) : s20.reg r = e.cpu.reg r :=
    (putOther s19 4 7 r v20 hr.2.2.2.1).trans (saved19 r hr)
  have g20_5 : s20.reg 5 = v1 := (putOther s19 4 7 5 v20 (by decide)).trans g19_5
  have g20_30 : s20.reg 30 = v18 := (putOther s19 4 7 30 v20 (by decide)).trans g19_30
  have g20_6 : s20.reg 6 = v19 := (putOther s19 4 7 6 v20 (by decide)).trans g19_6
  have g20_7 : s20.reg 7 = v20 := putSelf s19 4 7 v20 (by decide)

  let v21 : Addr := addr (field m a 40 * field m a 48 / 2^64)
  let s21 := cpuPut (cpuAdvance s20 4) 28 v21
  obtain ⟨m21,rt21,bd21,ag21,sys21⟩ := retireMultiply m20 s20 ag20 bd20 28 6 7 mulhuOp
  have cpu21 : cpuStep s20 (mulReg 28 6 7 mulhuOp) = s21 := by
    change cpuPut (cpuAdvance s20 4) 28 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s20.reg 6) (s20.reg 7) .High) = _
    refine congrArg (cpuPut (cpuAdvance s20 4) 28) ?_
    simp only [g20_6, g20_7, mulhu_product, v19, v20, exactWord (fieldLt m a 40), exactWord (fieldLt m a 48)]
    rfl
  change StateAgrees e.canRead m21 (cpuStep s20 (mulReg 28 6 7 mulhuOp)) at ag21
  rw [cpu21] at ag21
  have step21 := step32 ag20 bd20 code20 80 (by decide) (by decide) pc20 (mulReg 28 6 7 mulhuOp)
    (by decide) (decode80 m20 bd20) rt21
  have memory21 : s21.mem = e.cpu.mem := by
    simp only [s21,cpuPut_mem,cpuAdvance_mem,memory20]
  have code21 : Placed e.canRead e.base s21.mem := by rw [memory21]; exact code
  have pc21 : s21.pc = pcAt e 84 := advanceAt (s := s20) (i := 80) pc20 4
  have obs21 : (⟨s20.pc, s20.reg 2, accesses s20 (mulReg 28 6 7 mulhuOp), none⟩ : Event) = atStep e a 80 :=
    Event.mk.injEq .. |>.mpr ⟨pc20, saved20 2 (by decide), rfl, rfl⟩
  have saved21 (r : Reg) (hr : Saved r) : s21.reg r = e.cpu.reg r :=
    (putOther s20 4 28 r v21 hr.2.2.2.2.1).trans (saved20 r hr)
  have g21_5 : s21.reg 5 = v1 := (putOther s20 4 28 5 v21 (by decide)).trans g20_5
  have g21_30 : s21.reg 30 = v18 := (putOther s20 4 28 30 v21 (by decide)).trans g20_30
  have g21_6 : s21.reg 6 = v19 := (putOther s20 4 28 6 v21 (by decide)).trans g20_6
  have g21_7 : s21.reg 7 = v20 := (putOther s20 4 28 7 v21 (by decide)).trans g20_7
  have g21_28 : s21.reg 28 = v21 := putSelf s20 4 28 v21 (by decide)

  let v22 : Addr := addr (field m a 40 * field m a 48)
  let s22 := cpuPut (cpuAdvance s21 4) 29 v22
  obtain ⟨m22,rt22,bd22,ag22,sys22⟩ := retireMultiply m21 s21 ag21 bd21 29 6 7 mulOp
  have cpu22 : cpuStep s21 (mulReg 29 6 7 mulOp) = s22 := by
    change cpuPut (cpuAdvance s21 4) 29 (mult_to_bits_half (l := 64) .Signed .Signed (s21.reg 6) (s21.reg 7) .Low) = _
    refine congrArg (cpuPut (cpuAdvance s21 4) 29) ?_
    simp only [g21_6, g21_7, mul_product, v19, v20, addr, ← BitVec.ofNat_mul] <;> rfl
  change StateAgrees e.canRead m22 (cpuStep s21 (mulReg 29 6 7 mulOp)) at ag22
  rw [cpu22] at ag22
  have step22 := step32 ag21 bd21 code21 84 (by decide) (by decide) pc21 (mulReg 29 6 7 mulOp)
    (by decide) (decode84 m21 bd21) rt22
  have memory22 : s22.mem = e.cpu.mem := by
    simp only [s22,cpuPut_mem,cpuAdvance_mem,memory21]
  have code22 : Placed e.canRead e.base s22.mem := by rw [memory22]; exact code
  have pc22 : s22.pc = pcAt e 88 := advanceAt (s := s21) (i := 84) pc21 4
  have obs22 : (⟨s21.pc, s21.reg 2, accesses s21 (mulReg 29 6 7 mulOp), none⟩ : Event) = atStep e a 84 :=
    Event.mk.injEq .. |>.mpr ⟨pc21, saved21 2 (by decide), rfl, rfl⟩
  have saved22 (r : Reg) (hr : Saved r) : s22.reg r = e.cpu.reg r :=
    (putOther s21 4 29 r v22 hr.2.2.2.2.2.1).trans (saved21 r hr)
  have g22_5 : s22.reg 5 = v1 := (putOther s21 4 29 5 v22 (by decide)).trans g21_5
  have g22_30 : s22.reg 30 = v18 := (putOther s21 4 29 30 v22 (by decide)).trans g21_30
  have g22_28 : s22.reg 28 = v21 := (putOther s21 4 29 28 v22 (by decide)).trans g21_28
  have g22_29 : s22.reg 29 = v22 := putSelf s21 4 29 v22 (by decide)

  let v23 : Addr := if v22.toNat < v1.toNat then 1 else 0
  let s23 := cpuPut (cpuAdvance s22 4) 29 v23
  obtain ⟨m23,rt23,bd23,ag23,sys23⟩ := retireSLTU m22 s22 ag22 bd22 29 29 5
  have cpu23 : cpuStep s22 (alu 29 29 5 .SLTU) = s23 := by
    change cpuPut (cpuAdvance s22 4) 29 (if (s22.reg 29).toNat < (s22.reg 5).toNat then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s22 4) 29) ?_
    rw [g22_29, g22_5] <;> rfl
  change StateAgrees e.canRead m23 (cpuStep s22 (alu 29 29 5 .SLTU)) at ag23
  rw [cpu23] at ag23
  have step23 := step32 ag22 bd22 code22 88 (by decide) (by decide) pc22 (alu 29 29 5 .SLTU)
    (by decide) (decode88 m22 bd22) rt23
  have memory23 : s23.mem = e.cpu.mem := by
    simp only [s23,cpuPut_mem,cpuAdvance_mem,memory22]
  have code23 : Placed e.canRead e.base s23.mem := by rw [memory23]; exact code
  have pc23 : s23.pc = pcAt e 92 := advanceAt (s := s22) (i := 88) pc22 4
  have obs23 : (⟨s22.pc, s22.reg 2, accesses s22 (alu 29 29 5 .SLTU), none⟩ : Event) = atStep e a 88 :=
    Event.mk.injEq .. |>.mpr ⟨pc22, saved22 2 (by decide), rfl, rfl⟩
  have saved23 (r : Reg) (hr : Saved r) : s23.reg r = e.cpu.reg r :=
    (putOther s22 4 29 r v23 hr.2.2.2.2.2.1).trans (saved22 r hr)
  have g23_30 : s23.reg 30 = v18 := (putOther s22 4 29 30 v23 (by decide)).trans g22_30
  have g23_28 : s23.reg 28 = v21 := (putOther s22 4 29 28 v23 (by decide)).trans g22_28
  have g23_29 : s23.reg 29 = v23 := putSelf s22 4 29 v23 (by decide)

  let v24 : Addr := v21 ||| v23
  let s24 := cpuPut (cpuAdvance s23 4) 28 v24
  obtain ⟨m24,rt24,bd24,ag24,sys24⟩ := retireOr m23 s23 ag23 bd23 28 28 29
  have cpu24 : cpuStep s23 (alu 28 28 29 .OR) = s24 := by
    change cpuPut (cpuAdvance s23 4) 28 (s23.reg 28 ||| s23.reg 29) = _
    refine congrArg (cpuPut (cpuAdvance s23 4) 28) ?_
    rw [g23_28, g23_29] <;> rfl
  change StateAgrees e.canRead m24 (cpuStep s23 (alu 28 28 29 .OR)) at ag24
  rw [cpu24] at ag24
  have step24 := step32 ag23 bd23 code23 92 (by decide) (by decide) pc23 (alu 28 28 29 .OR)
    (by decide) (decode92 m23 bd23) rt24
  have memory24 : s24.mem = e.cpu.mem := by
    simp only [s24,cpuPut_mem,cpuAdvance_mem,memory23]
  have code24 : Placed e.canRead e.base s24.mem := by rw [memory24]; exact code
  have pc24 : s24.pc = pcAt e 96 := advanceAt (s := s23) (i := 92) pc23 4
  have obs24 : (⟨s23.pc, s23.reg 2, accesses s23 (alu 28 28 29 .OR), none⟩ : Event) = atStep e a 92 :=
    Event.mk.injEq .. |>.mpr ⟨pc23, saved23 2 (by decide), rfl, rfl⟩
  have saved24 (r : Reg) (hr : Saved r) : s24.reg r = e.cpu.reg r :=
    (putOther s23 4 28 r v24 hr.2.2.2.2.1).trans (saved23 r hr)
  have g24_30 : s24.reg 30 = v18 := (putOther s23 4 28 30 v24 (by decide)).trans g23_30
  have g24_28 : s24.reg 28 = v24 := putSelf s23 4 28 v24 (by decide)

  let v25 : Addr := if finalizedHit m a then 1 else 0
  let s25 := cpuPut (cpuAdvance s24 4) 28 v25
  obtain ⟨m25,rt25,bd25,ag25,sys25⟩ := retireSLTIU m24 s24 ag24 bd24 28 28 1
  have cpu25 : cpuStep s24 (immediate 28 28 1 .SLTIU) = s25 := by
    change cpuPut (cpuAdvance s24 4) 28 (if (s24.reg 28).toNat < 1 then 1 else 0) = _
    refine congrArg (cpuPut (cpuAdvance s24 4) 28) ?_
    simp only [g24_28]
    unfold v24 v23 v21 v22 v1 v25
    exact epochBit m a
  change StateAgrees e.canRead m25 (cpuStep s24 (immediate 28 28 1 .SLTIU)) at ag25
  rw [cpu25] at ag25
  have step25 := step32 ag24 bd24 code24 96 (by decide) (by decide) pc24 (immediate 28 28 1 .SLTIU)
    (by decide) (decode96 m24 bd24) rt25
  have memory25 : s25.mem = e.cpu.mem := by
    simp only [s25,cpuPut_mem,cpuAdvance_mem,memory24]
  have code25 : Placed e.canRead e.base s25.mem := by rw [memory25]; exact code
  have pc25 : s25.pc = pcAt e 100 := advanceAt (s := s24) (i := 96) pc24 4
  have obs25 : (⟨s24.pc, s24.reg 2, accesses s24 (immediate 28 28 1 .SLTIU), none⟩ : Event) = atStep e a 96 :=
    Event.mk.injEq .. |>.mpr ⟨pc24, saved24 2 (by decide), rfl, rfl⟩
  have saved25 (r : Reg) (hr : Saved r) : s25.reg r = e.cpu.reg r :=
    (putOther s24 4 28 r v25 hr.2.2.2.2.1).trans (saved24 r hr)
  have g25_30 : s25.reg 30 = v18 := (putOther s24 4 28 30 v25 (by decide)).trans g24_30
  have g25_28 : s25.reg 28 = v25 := putSelf s24 4 28 v25 (by decide)

  let v26 : Addr := addr (ref m a)
  let s26 := cpuPut (cpuAdvance s25 4) 30 v26
  obtain ⟨m26,rt26,bd26,ag26,sys26⟩ := retireOr m25 s25 ag25 bd25 30 30 28
  have cpu26 : cpuStep s25 (alu 30 30 28 .OR) = s26 := by
    change cpuPut (cpuAdvance s25 4) 30 (s25.reg 30 ||| s25.reg 28) = _
    refine congrArg (cpuPut (cpuAdvance s25 4) 30) ?_
    simp only [g25_30, g25_28]
    unfold v25 v18 v26
    exact joinFlags he
  change StateAgrees e.canRead m26 (cpuStep s25 (alu 30 30 28 .OR)) at ag26
  rw [cpu26] at ag26
  have step26 := step32 ag25 bd25 code25 100 (by decide) (by decide) pc25 (alu 30 30 28 .OR)
    (by decide) (decode100 m25 bd25) rt26
  have memory26 : s26.mem = e.cpu.mem := by
    simp only [s26,cpuPut_mem,cpuAdvance_mem,memory25]
  have code26 : Placed e.canRead e.base s26.mem := by rw [memory26]; exact code
  have pc26 : s26.pc = pcAt e 104 := advanceAt (s := s25) (i := 100) pc25 4
  have obs26 : (⟨s25.pc, s25.reg 2, accesses s25 (alu 30 30 28 .OR), none⟩ : Event) = atStep e a 100 :=
    Event.mk.injEq .. |>.mpr ⟨pc25, saved25 2 (by decide), rfl, rfl⟩
  have saved26 (r : Reg) (hr : Saved r) : s26.reg r = e.cpu.reg r :=
    (putOther s25 4 30 r v26 hr.2.2.2.2.2.2).trans (saved25 r hr)
  have g26_30 : s26.reg 30 = v26 := putSelf s25 4 30 v26 (by decide)
  have outI : s26.reg 11 = addr a.out := (saved26 11 (by decide)).trans output
  have spI : s26.reg 2 = e.cpu.reg 2 := saved26 2 (by decide)
  have lenI : s26.reg 30 = v26 := g26_30
  have memI : s26.mem = e.cpu.mem := memory26
  let post := store64Mem e.cpu.mem (addr a.out) v26
  let s27 := { cpuAdvance s26 4 with mem := post }
  let s28 := cpuPut (cpuAdvance s27 2) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (s26.reg 11).toNat % 8 = 0 := by
    have hf := he.outFits
    unfold Fits at hf
    rw [outI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
    exact he.outAligned
  have dst : s26.reg 11 + (0#12).signExtend 64 = s26.reg 11 := BitVec.add_zero _
  obtain ⟨m27,rt27,bd27,ag27,sys27⟩ := retire_store_8 m26 s26 ag26 bd26 4 30 11 (0#12)
    (by rw [dst,outI]; exact ha.2.2.2) (by rw [dst]; exact align)
  have step27 := step32 ag26 bd26 code26 104 (by decide) (by decide) pc26
    (publish 30 11 0) (by decide) (decode104 m26 bd26) rt27
  have ptr : s26.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outI
  have cpu27 : cpuStep s26 (publish 30 11 0) = s27 := by
    change { cpuAdvance s26 4 with mem := store64Mem s26.mem (s26.reg 11 + (0#12).signExtend 64) (s26.reg 30) } = _
    rw [ptr, lenI, memI] <;> rfl
  change StateAgrees e.canRead m27 (cpuStep s26 (publish 30 11 0)) at ag27
  rw [cpu27] at ag27
  have pc27 : s27.pc = pcAt e 108 := advanceAt (s := s26) (i := 104) pc26 4
  have mapped27 : Placed e.canRead e.base s27.mem := updated
  obtain ⟨m28,step28,bd28,ag28,sys28⟩ := endStatus (e := e) (s := s27) ag27 bd27 mapped27 pc27
  change StateAgrees e.canRead m28 s28 at ag28
  have cpu28 : cpuStep s27 (cStatus 0) = s28 := rfl
  have pc28 : s28.pc = pcAt e 110 := advanceAt (s := s27) (i := 108) pc27 2

  have reg1 (r : Reg) : s27.reg r = s26.reg r := sameStore s26 post r
  have saved (r : Reg) (hr : Saved r) : s28.reg r = e.cpu.reg r :=
    (putOther s27 2 10 r 0 hr.1).trans ((reg1 r).trans (saved26 r hr))
  have obs27 : (⟨s26.pc, s26.reg 2, accesses s26 (publish 30 11 0), none⟩ : Event) = atStep e a 104 :=
    Event.mk.injEq .. |>.mpr ⟨pc26, spI, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs28 : (⟨s27.pc, s27.reg 2, accesses s27 (cStatus 0), none⟩ : Event) = atStep e a 108 := by
    rw [pc27, show s27.reg 2 = e.cpu.reg 2 from (reg1 2).trans spI]; rfl
  have even : (s28.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  have mapped28 : Placed e.canRead e.base s28.mem := by
    simp only [s28,cpuPut_mem,cpuAdvance_mem]
    exact mapped27
  obtain ⟨mf,step29,ag29,sys29⟩ := endReturn (e := e) (s := s28) ag28 bd28 mapped28 pc28 even
  let final : Final := ⟨mf, cpuStep s28 returnInst⟩
  have obs29 : (⟨s28.pc, s28.reg 2, accesses s28 returnInst, none⟩ : Event) = atStep e a 110 := by
    rw [pc28, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m28 s28 mf final.cpu [atStep e a 110] := by
    rw [← obs29]
    exact .last rfl step29 rfl ag29
  have walk := (toNext (e := e) step1 ag1 cpu1 rfl obs1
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
    (toNext (e := e) step14 ag14 cpu14 rfl obs14
    (toNext (e := e) step15 ag15 cpu15 rfl obs15
    (toNext (e := e) step16 ag16 cpu16 rfl obs16
    (toNext (e := e) step17 ag17 cpu17 rfl obs17
    (toNext (e := e) step18 ag18 cpu18 rfl obs18
    (toNext (e := e) step19 ag19 cpu19 rfl obs19
    (toNext (e := e) step20 ag20 cpu20 rfl obs20
    (toNext (e := e) step21 ag21 cpu21 rfl obs21
    (toNext (e := e) step22 ag22 cpu22 rfl obs22
    (toNext (e := e) step23 ag23 cpu23 rfl obs23
    (toNext (e := e) step24 ag24 cpu24 rfl obs24
    (toNext (e := e) step25 ag25 cpu25 rfl obs25
    (toNext (e := e) step26 ag26 cpu26 rfl obs26
    (toNext (e := e) step27 ag27 cpu27 rfl obs27
    (toNext (e := e) step28 ag28 cpu28 rfl obs28
    last))))))))))))))))))))))))))))
  have sys := (sys1.trans (sys2.trans (sys3.trans (sys4.trans (sys5.trans
    (sys6.trans (sys7.trans (sys8.trans (sys9.trans (sys10.trans
    (sys11.trans (sys12.trans (sys13.trans (sys14.trans (sys15.trans
    (sys16.trans (sys17.trans (sys18.trans (sys19.trans (sys20.trans
    (sys21.trans (sys22.trans (sys23.trans (sys24.trans (sys25.trans
    (sys26.trans (sys27.trans (sys28.trans sys29))))))))))))))))))))))))))))
  refine ⟨⟨final, walk, ⟨⟨?_, ?_⟩, sys⟩, ?_, ?_⟩⟩
  · change s28.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    refine (retReg s28 _).trans (saved _ ?_)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := (retReg s28 10).trans (putSelf s27 2 10 0 (by decide))
    refine ⟨by rw [hz]; rfl, bound m a, ?_⟩
    exact (u64At_store64Mem e.cpu.mem a.out v26 he.outFits).trans (exactWord (bound m a))
  · intro q hq
    exact (frame q hq).trans (h.memory q)
end Lantern.Proofs.RISCV64.lantern_sidecar_time
