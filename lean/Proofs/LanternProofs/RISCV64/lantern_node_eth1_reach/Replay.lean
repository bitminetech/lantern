import LanternProofs.RISCV64.lantern_node_eth1_reach.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_reach

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Reach
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (multiply mulhuOp mulOp alu retireMultiply retireBne retireAdd accesses)
open Lantern.Proofs.NodeEth1Reach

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
    if i = 0 then [⟨false, addr a.view, 8⟩] else
    if i = 4 then [⟨false, addr (a.view + 8), 8⟩] else
    if i = 36 then [⟨true, addr a.out, 8⟩] else [], none⟩

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24,28].map (atStep e a) ++
    (if seconds m a < 2 ^ 64 then [32,36,40,42] else [42]).map (atStep e a)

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


def Saved (r : Reg) := r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7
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

attribute [local irreducible] result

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
  have src : s0.reg 10 + (0#12).signExtend 64 = addr a.view := (BitVec.add_zero _).trans input
  have hal : (addr a.view).toNat % 8 = 0 := by
    have hf := he.viewFit
    unfold Fits viewBytes at hf
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.view < 2^64)]
    exact he.viewAligned
  have hr : canReadSpan e.canRead (addr a.view) 8 = true :=
    bytePermissions (fun _ hj => h.readPerm _ (by
      exact addr_within_sub he.viewFit (by decide : 0 + 8 ≤ 16) hj))

  have hf := he.viewFit
  unfold Fits viewBytes at hf
  have fit0 : Fits a.view 8 := by unfold Fits; omega
  have fit8 : Fits (a.view + 8) 8 := by unfold Fits; omega
  have win := ha.2.2.1
  have win0 : RAMWindow (addr a.view) 8 := by unfold RAMWindow at *; omega
  have off8 : (addr (a.view + 8)).toNat = (addr a.view).toNat + 8 := by
    rw [exactWord (by omega : a.view + 8 < 2^64), exactWord (by omega : a.view < 2^64)]
  have win8 : RAMWindow (addr (a.view + 8)) 8 := by
    unfold RAMWindow at win ⊢
    omega
  have hal8 : (addr (a.view + 8)).toNat % 8 = 0 := by omega
  have hr8 : canReadSpan e.canRead (addr (a.view + 8)) 8 = true :=
    bytePermissions (fun _ hj => h.readPerm _ (addr_within_sub he.viewFit (by decide : 8 + 8 ≤ 16) hj))
  let x := u64At m a.view
  let y := u64At m (a.view + 8)
  have hx : x < 2 ^ 64 := SeenSize.u64At_lt _ _
  have hy : y < 2 ^ 64 := SeenSize.u64At_lt _ _
  let hi := addr (x * y / 2 ^ 64)
  let lo := addr x * addr y
  let top := lo >>> (63 : Nat)
  let flags := hi ||| top
  let sA := cpuPut (cpuAdvance s0 4) 5 (addr x)
  obtain ⟨mA,rtA,bdA,agA,sysA⟩ := retireLoad m0 s0 ag0 bd0 0 (src.symm ▸ win0)
    (src.symm ▸ hal) (src.symm ▸ hr)
  have cpuA : cpuStep s0 (loadRoom 0) = sA := by
    change cpuPut (cpuAdvance s0 4) 5 (read64Mem s0.mem (s0.reg 10 + (0#12).signExtend 64)) = _
    rw [src, show s0.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit0]
  change StateAgrees e.canRead mA (cpuStep s0 (loadRoom 0)) at agA
  rw [cpuA] at agA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (loadRoom 0)
    (by decide) (decode0 m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4

  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (loadRoom 0), none⟩ : Event) = atStep e a 0 :=
    Event.mk.injEq .. |>.mpr ⟨pc0, rfl, congrArg (fun p => [DataAccess.mk false p 8]) src, rfl⟩
  have a5 : sA.reg 5 = addr x := putSelf s0 4 5 _ (by decide)
  have src8 : sA.reg 10 + (8#12).signExtend 64 = addr (a.view + 8) := by
    rw [show sA.reg 10 = addr a.view from (putOther s0 4 5 10 _ (by decide)).trans input,
        show addr (a.view + 8) = addr a.view + addr 8 from BitVec.ofNat_add _ _]
    rfl
  let sB := cpuPut (cpuAdvance sA 4) 6 (addr y)
  obtain ⟨mB,rtB,bdB,agB,sysB⟩ := retireDistance mA sA agA bdA (src8.symm ▸ win8) (src8.symm ▸ hal8) (src8.symm ▸ hr8)
  have cpuB : cpuStep sA (loadDistance) = sB := by
    change cpuPut (cpuAdvance sA 4) 6 (read64Mem sA.mem (sA.reg 10 + (8#12).signExtend 64)) = _
    rw [src8, show sA.mem = m from funext h.memory, read64Mem_eq_ofNat_u64At m _ fit8]
  change StateAgrees e.canRead mB (cpuStep sA (loadDistance)) at agB
  rw [cpuB] at agB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (loadDistance)
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (loadDistance), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, show sA.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, s0, putOther]]
    exact Event.mk.injEq .. |>.mpr ⟨rfl, rfl, congrArg (fun p => [DataAccess.mk false p 8]) src8, rfl⟩
  have b5 : sB.reg 5 = addr x := (putOther sA 4 6 5 _ (by decide)).trans a5
  have b6 : sB.reg 6 = addr y := putSelf sA 4 6 _ (by decide)
  let sC := cpuPut (cpuAdvance sB 4) 7 (hi)
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireMultiply mB sB agB bdB 7 mulhuOp
  have cpuC : cpuStep sB (multiply 7 mulhuOp) = sC := by
    change cpuPut (cpuAdvance sB 4) 7 (mult_to_bits_half (l := 64) .Unsigned .Unsigned (sB.reg 5) (sB.reg 6) .High) = _
    rw [b5, b6, mulhu_product, exactWord hx, exactWord hy]
  change StateAgrees e.canRead mC (cpuStep sB (multiply 7 mulhuOp)) at agC
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB (multiply 7 mulhuOp)
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (multiply 7 mulhuOp), none⟩ : Event) = atStep e a 8 := by
    rw [pcB, show sB.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, sB, s0, putOther]]
    rfl
  have c5 : sC.reg 5 = addr x := (putOther sB 4 7 5 _ (by decide)).trans b5
  have c6 : sC.reg 6 = addr y := (putOther sB 4 7 6 _ (by decide)).trans b6
  have c7 : sC.reg 7 = hi := putSelf sB 4 7 _ (by decide)
  let sD := cpuPut (cpuAdvance sC 4) 5 (lo)
  obtain ⟨mD,rtD,bdD,agD,sysD⟩ := retireMultiply mC sC agC bdC 5 mulOp
  have cpuD : cpuStep sC (multiply 5 mulOp) = sD := by
    change cpuPut (cpuAdvance sC 4) 5 (mult_to_bits_half (l := 64) .Signed .Signed (sC.reg 5) (sC.reg 6) .Low) = _
    rw [c5, c6, mul_product]
  change StateAgrees e.canRead mD (cpuStep sC (multiply 5 mulOp)) at agD
  rw [cpuD] at agD
  have stepD := step32 agC bdC code 12 (by decide) (by decide) pcC (multiply 5 mulOp)
    (by decide) (decode12 mC bdC) rtD
  have pcD : sD.pc = pcAt e 16 := advanceAt (s := sC) (i := 12) pcC 4
  have obsD : (⟨sC.pc, sC.reg 2, accesses sC (multiply 5 mulOp), none⟩ : Event) = atStep e a 12 := by
    rw [pcC, show sC.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, sB, sC, s0, putOther]]
    rfl
  have d5 : sD.reg 5 = lo := putSelf sC 4 5 _ (by decide)
  have d7 : sD.reg 7 = hi := (putOther sC 4 5 7 _ (by decide)).trans c7
  let sE := cpuPut (cpuAdvance sD 4) 6 (top)
  obtain ⟨mE,rtE,bdE,agE,sysE⟩ := retireSrl mD sD agD bdD 6 5 63
  have cpuE : cpuStep sD (shift 6 5 63 .SRLI) = sE := by
    change cpuPut (cpuAdvance sD 4) 6 (sD.reg 5 >>> (63 : Nat)) = _
    rw [d5]
  change StateAgrees e.canRead mE (cpuStep sD (shift 6 5 63 .SRLI)) at agE
  rw [cpuE] at agE
  have stepE := step32 agD bdD code 16 (by decide) (by decide) pcD (shift 6 5 63 .SRLI)
    (by decide) (decode16 mD bdD) rtE
  have pcE : sE.pc = pcAt e 20 := advanceAt (s := sD) (i := 16) pcD 4
  have obsE : (⟨sD.pc, sD.reg 2, accesses sD (shift 6 5 63 .SRLI), none⟩ : Event) = atStep e a 16 := by
    rw [pcD, show sD.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, sB, sC, sD, s0, putOther]]
    rfl
  have e5 : sE.reg 5 = lo := (putOther sD 4 6 5 _ (by decide)).trans d5
  have e6 : sE.reg 6 = top := putSelf sD 4 6 _ (by decide)
  have e7 : sE.reg 7 = hi := (putOther sD 4 6 7 _ (by decide)).trans d7
  let sF := cpuPut (cpuAdvance sE 4) 7 (flags)
  obtain ⟨mF,rtF,bdF,agF,sysF⟩ := retireOr mE sE agE bdE 7 7 6
  have cpuF : cpuStep sE (alu 7 7 6 .OR) = sF := by
    change cpuPut (cpuAdvance sE 4) 7 (sE.reg 7 ||| sE.reg 6) = _
    rw [e7, e6]
  change StateAgrees e.canRead mF (cpuStep sE (alu 7 7 6 .OR)) at agF
  rw [cpuF] at agF
  have stepF := step32 agE bdE code 20 (by decide) (by decide) pcE (alu 7 7 6 .OR)
    (by decide) (decode20 mE bdE) rtF
  have pcF : sF.pc = pcAt e 24 := advanceAt (s := sE) (i := 20) pcE 4
  have obsF : (⟨sE.pc, sE.reg 2, accesses sE (alu 7 7 6 .OR), none⟩ : Event) = atStep e a 20 := by
    rw [pcE, show sE.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, sB, sC, sD, sE, s0, putOther]]
    rfl
  have f5 : sF.reg 5 = lo := (putOther sE 4 7 5 _ (by decide)).trans e5
  have f7 : sF.reg 7 = flags := putSelf sE 4 7 _ (by decide)
  let sG := cpuPut (cpuAdvance sF 4) 10 (4)
  obtain ⟨mG,rtG,bdG,agG,sysG⟩ := retireAddi mF sF agF bdF 10 0 4
  have cpuG : cpuStep sF (addi 10 0 4) = sG := rfl
  change StateAgrees e.canRead mG (cpuStep sF (addi 10 0 4)) at agG
  rw [cpuG] at agG
  have stepG := step32 agF bdF code 24 (by decide) (by decide) pcF (addi 10 0 4)
    (by decide) (decode24 mF bdF) rtG
  have pcG : sG.pc = pcAt e 28 := advanceAt (s := sF) (i := 24) pcF 4
  have obsG : (⟨sF.pc, sF.reg 2, accesses sF (addi 10 0 4), none⟩ : Event) = atStep e a 24 := by
    rw [pcF, show sF.reg 2 = e.cpu.reg 2 by
      simp (config := {decide := true}) only [sA, sB, sC, sD, sE, sF, s0, putOther]]
    rfl
  have g5 : sG.reg 5 = lo := (putOther sF 4 10 5 _ (by decide)).trans f5
  have g7 : sG.reg 7 = flags := (putOther sF 4 10 7 _ (by decide)).trans f7
  have g10 : sG.reg 10 = 4 := putSelf sF 4 10 _ (by decide)

  have savedG (r : Reg) (hr : Saved r) : sG.reg r = e.cpu.reg r := by
    rcases hr with ⟨h₁,h₂,h₃,h₄⟩
    exact (putOther sF 4 10 r _ h₁).trans ((putOther sE 4 7 r _ h₄).trans
      ((putOther sD 4 6 r _ h₃).trans ((putOther sC 4 5 r _ h₂).trans
        ((putOther sB 4 7 r _ h₄).trans ((putOther sA 4 6 r _ h₃).trans (putOther s0 4 5 r _ h₂))))))
  have evenG : sG.pc.toNat % 2 = 0 := by
    rw [pcG, pcAt, pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨mH,rtH,bdH,agH,sysH⟩ := retireBne mG sG agG bdG 7 0 14 (by decide) evenG
  have stepH := step32 agG bdG code 28 (by decide) (by decide) pcG (br 7 0 14 .BNE)
    (by decide) (decode28 mG bdG) rtH
  have obsH : (⟨sG.pc, sG.reg 2, accesses sG (br 7 0 14 .BNE), none⟩ : Event) = atStep e a 28 := by
    rw [pcG, savedG 2 (by decide)]; rfl
  have test : flags = 0#64 ↔ seconds m a < 2 ^ 64 := large hx hy
  have cpuH : cpuStep sG (br 7 0 14 .BNE) =
      if seconds m a < 2 ^ 64 then cpuAdvance sG 4 else cpuAdvance sG 14 := by
    change (if decide (sG.reg 7 ≠ 0#64) then cpuAdvance sG 14 else cpuAdvance sG 4) = _
    simp only [g7, decide_eq_true_eq, ne_eq, test, ite_not]
  change StateAgrees e.canRead mH (cpuStep sG (br 7 0 14 .BNE)) at agH

  by_cases ok : seconds m a < 2 ^ 64
  · rw [ite_eq_left ok] at cpuH
    rw [cpuH] at agH
    let sH := cpuAdvance sG 4
    have pcH : sH.pc = pcAt e 32 := advanceAt (s := sG) (i := 28) pcG 4
    let val := addr (x * y * 2)
    let sI := cpuPut (cpuAdvance sH 4) 5 val
    obtain ⟨mI,rtI,bdI,agI,sysI⟩ := retireAdd mH sH agH bdH 5 5 5
    have cpuI : cpuStep sH (alu 5 5 5 .ADD) = sI := by
      change cpuPut (cpuAdvance sH 4) 5 (sH.reg 5 + sH.reg 5) = _
      exact congrArg (cpuPut (cpuAdvance sH 4) 5)
        ((congrArg (fun z : Addr => z + z) ((cpuAdvance_reg sG 4 5).trans g5)).trans (twice x y))
    change StateAgrees e.canRead mI (cpuStep sH (alu 5 5 5 .ADD)) at agI
    rw [cpuI] at agI
    have stepI := step32 agH bdH code 32 (by decide) (by decide) pcH (alu 5 5 5 .ADD)
      (by decide) (decode32 mH bdH) rtI
    have pcI : sI.pc = pcAt e 36 := advanceAt (s := sH) (i := 32) pcH 4
    have obsI : (⟨sH.pc, sH.reg 2, accesses sH (alu 5 5 5 .ADD), none⟩ : Event) = atStep e a 32 := by
      rw [pcH, show sH.reg 2 = e.cpu.reg 2 from (cpuAdvance_reg sG 4 2).trans (savedG 2 (by decide))]; rfl
    have savedI (r : Reg) (hr : Saved r) : sI.reg r = e.cpu.reg r :=
      (putOther sH 4 5 r val hr.2.1).trans ((cpuAdvance_reg sG 4 r).trans (savedG r hr))
    have outI : sI.reg 11 = addr a.out := (savedI 11 (by decide)).trans output
    have spI : sI.reg 2 = e.cpu.reg 2 := savedI 2 (by decide)
    have lenI : sI.reg 5 = val := putSelf sH 4 5 val (by decide)
    have memI : sI.mem = e.cpu.mem := rfl
    let post := store64Mem e.cpu.mem (addr a.out) val
    let s1 := { cpuAdvance sI 4 with mem := post }
    let s2 := cpuPut (cpuAdvance s1 2) 10 0
    have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
      store64Mem_outside _ _ _ he.outFits _ hq
    have updated := keepCode ha code frame
    have align : (sI.reg 11).toNat % 8 = 0 := by
      have hf := he.outFits
      unfold Fits at hf
      rw [outI, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.out < 2^64)]
      exact he.outAligned
    obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retirePublish mI sI agI bdI (outI.symm ▸ ha.2.2.2) align
    have step0 := step32 agI bdI (show Placed e.canRead e.base sI.mem by rw [memI]; exact code) 36 (by decide) (by decide) pcI
      publish (by decide) (decode36 mI bdI) rt0
    have ptr : sI.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outI
    have cpu0 : cpuStep sI publish = s1 := by
      change { cpuAdvance sI 4 with mem := store64Mem sI.mem (sI.reg 11 + (0#12).signExtend 64) (sI.reg 5) } = _
      rw [ptr, lenI, memI]
    rw [cpu0] at ag1
    have pc1 : s1.pc = pcAt e 40 := advanceAt (s := sI) (i := 36) pcI 4
    obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
    have step1 := step16 ag1 bd1 updated 40 (by decide) (by decide) pc1 (by decide)
      (cStatus 0) (by decide) (decode40 m1 bd1) rt1
    have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
    change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
    rw [cpu1] at ag2
    have pc2 : s2.pc = pcAt e 42 := advanceAt (s := s1) (i := 40) pc1 2

    have reg1 (r : Reg) : s1.reg r = sI.reg r := sameStore sI post r
    have saved (r : Reg) (hr : Saved r) : s2.reg r = e.cpu.reg r :=
      (putOther s1 2 10 r 0 hr.1).trans ((reg1 r).trans (savedI r hr))
    have obs0 : (⟨sI.pc, sI.reg 2, accesses sI publish, none⟩ : Event) = atStep e a 36 :=
      Event.mk.injEq .. |>.mpr ⟨pcI, spI, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
    have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 40 := by
      rw [pc1, show s1.reg 2 = e.cpu.reg 2 from (reg1 2).trans spI]; rfl
    have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
    obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
    have step2 := step16 ag2 bd2 updated 42 (by decide) (by decide) pc2 (by decide)
      returnInst (by decide) (decode42 m2 bd2) rt2
    let final : Final := ⟨mf, cpuStep s2 returnInst⟩
    have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 42 := by
      rw [pc2, saved 2 (by decide)]; rfl
    have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 42] := by
      rw [← obs2]
      exact .last rfl step2 rfl ag3
    have walk := (toNext (e := e) stepA agA cpuA rfl obsA
      (toNext (e := e) stepB agB cpuB rfl obsB
      (toNext (e := e) stepC agC cpuC rfl obsC
      (toNext (e := e) stepD agD cpuD rfl obsD
      (toNext (e := e) stepE agE cpuE rfl obsE
      (toNext (e := e) stepF agF cpuF rfl obsF
      (toNext (e := e) stepG agG cpuG rfl obsG
      (toNext (e := e) stepH agH cpuH rfl obsH
      (toNext (e := e) stepI agI cpuI rfl obsI
      (toNext (e := e) step0 ag1 cpu0 rfl obs0
      (toNext (e := e) step1 ag2 cpu1 rfl obs1
      last)))))))))))
    have sys := (sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysE.trans (sysF.trans (sysG.trans (sysH.trans (sysI.trans (sys0.trans (sys1.trans sys2)))))))))))
    have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
      rw [footprint, ite_eq_left ok]
      exact walk
    refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, ?_, ?_⟩⟩
    · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ even, saved 1 (by decide)]
    · intro r hr
      refine (retReg s2 _).trans (saved _ ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact avoid ⟨i,hi⟩

    · apply (result_ok (status := (final.cpu.reg 10).toNat) (m' := final.cpu.mem) ok).mpr
      have hz : final.cpu.reg 10 = 0 := (retReg s2 10).trans (putSelf s1 2 10 0 (by decide))
      refine ⟨by rw [hz]; rfl, ok, ?_⟩
      exact (u64At_store64Mem e.cpu.mem a.out val he.outFits).trans (exactWord ok)
    · intro q hq
      exact (frame q hq).trans (h.memory q)

  · rw [ite_eq_right ok] at cpuH
    rw [cpuH] at agH
    let s2 := cpuAdvance sG 14
    have pc2 : s2.pc = pcAt e 42 := advanceAt (s := sG) (i := 28) pcG 14
    have saved (r : Reg) (hr : Saved r) : s2.reg r = e.cpu.reg r := (cpuAdvance_reg sG 14 r).trans (savedG r hr)
    have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
    obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn mH s2 agH bdH even
    have step2 := step16 agH bdH code 42 (by decide) (by decide) pc2 (by decide)
      returnInst (by decide) (decode42 mH bdH) rt2
    let final : Final := ⟨mf, cpuStep s2 returnInst⟩
    have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 42 := by
      rw [pc2, saved 2 (by decide)]; rfl
    have last : SailWalk e.canRead mH s2 mf final.cpu [atStep e a 42] := by
      rw [← obs2]
      exact .last rfl step2 rfl ag3
    have walk := (toNext (e := e) stepA agA cpuA rfl obsA
      (toNext (e := e) stepB agB cpuB rfl obsB
      (toNext (e := e) stepC agC cpuC rfl obsC
      (toNext (e := e) stepD agD cpuD rfl obsD
      (toNext (e := e) stepE agE cpuE rfl obsE
      (toNext (e := e) stepF agF cpuF rfl obsF
      (toNext (e := e) stepG agG cpuG rfl obsG
      (toNext (e := e) stepH agH cpuH rfl obsH
      last))))))))
    have sys := (sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysE.trans (sysF.trans (sysG.trans (sysH.trans sys2))))))))
    have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
      rw [footprint, ite_eq_right ok]
      exact walk
    refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, ?_, ?_⟩⟩
    · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
      rw [evenMask _ even, saved 1 (by decide)]
    · intro r hr
      refine (retReg s2 _).trans (saved _ ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact avoid ⟨i,hi⟩

    · apply (result_overflow (status := (final.cpu.reg 10).toNat) (m' := final.cpu.mem)
        (Nat.le_of_not_gt ok)).mpr
      have hz : final.cpu.reg 10 = 4 := (retReg s2 10).trans ((cpuAdvance_reg sG 14 10).trans g10)
      exact ⟨by rw [hz]; rfl, h.memory⟩
    · exact fun q _ => h.memory q

end Lantern.Proofs.RISCV64.lantern_node_eth1_reach
