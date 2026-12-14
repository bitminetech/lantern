import LanternProofs.RISCV64.lantern_app_hex_digit.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_app_hex_digit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppHexDigit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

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
def atStep (e : Env) (a : Args) (i : Nat) : Event :=
  ⟨pcAt e i, e.cpu.reg 2,
    if i = 0 then [⟨false, addr a.view, 8⟩] else
    if i = 60 then [⟨true, addr a.out, 8⟩] else [], none⟩

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56,60,64,66].map (atStep e a)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 17 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ 8) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.view + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.view + off), 8⟩] := by
  intro imm i dest
  have choices : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 := by
    change off + 8 ≤ 8 at ok
    omega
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

private theorem compute (v : Addr) :
    let a := (v ||| 32) + 0xffffffffffffff9f
    let d := v + 0xffffffffffffffd0
    let letter := (((a + 10) ^^^ 16) &&& (0 - (if a.toNat < 6 then 1 else 0))) ^^^ 16
    letter ^^^ ((d ^^^ letter) &&& (0 - (if d.toNat < 10 then 1 else 0))) = decodeByte v := by
  have allBits : (0 - 1 : Addr) = BitVec.allOnes 64 := by decide
  have cancel (x y : Addr) : x ^^^ (y ^^^ x) = y := by
    rw [BitVec.xor_comm y x, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  have tail (x y : Addr) : (x ^^^ y) ^^^ y = x := by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have h (x : Addr) : x + 0xffffffffffffff9f = x - 97 := by bv_omega
  have hh : v + 0xffffffffffffffd0 = v - 48 := by bv_omega
  simp only [h, hh, decodeByte, BitVec.lt_def, show (6 : Addr).toNat = 6 from rfl,
    show (10 : Addr).toNat = 10 from rfl]
  by_cases dec : (v - 48).toNat < 10 <;> by_cases alpha : ((v ||| 32) - 97).toNat < 6 <;>
    simp only [dec, alpha, ite_true, ite_false, allBits, BitVec.and_allOnes, BitVec.sub_zero,
      BitVec.and_zero, BitVec.xor_zero, BitVec.zero_xor, cancel, tail] <;> simp [BitVec.xor_assoc]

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
  let val := pick m a
  have input0 : s0.reg 10 = addr a.view := by
    simp (config := {decide := true}) only [putOther, input]
  let sA := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m (a.view + 0)))
  obtain ⟨mA,rtA,bdA,agA,sysA,cpuA,accessA⟩ :=
    loadField ha he (s := s0) ag0 bd0 input0 mem0 5 0 (by decide) (by decide)
  change StateAgrees e.canRead mA sA at agA
  change cpuStep s0 (readAt 5 0) = sA at cpuA
  change accesses s0 (readAt 5 0) = _ at accessA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (readAt 5 0)
    (by decide) (decode0 m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have stackA : sA.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans rfl
  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (readAt 5 0), none⟩ : Event) = atStep e a 0 := by
    rw [pc0, accessA]; rfl
  obtain ⟨sB, hB⟩ : ∃ v, v = cpuPut (cpuAdvance sA 4) 6 (sA.reg 5 + ((4048#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mB,rtB,bdB,agB,sysB⟩ := retireADDI mA sA agA bdA 6 5 4048
  have cpuB : cpuStep sA (immediate 6 5 4048 .ADDI) = sB := hB.symm
  rw [cpuB] at agB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (immediate 6 5 4048 .ADDI)
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := by rw [hB]; exact advanceAt (s := sA) (i := 4) pcA 4
  have stackB : sB.reg 2 = e.cpu.reg 2 := by rw [hB]; exact (putOther sA 4 6 2 _ (by decide)).trans stackA
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (immediate 6 5 4048 .ADDI), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, stackA]; rfl
  have memB : sB.mem = e.cpu.mem := by rw [hB]; exact rfl
  have codeB : Placed e.canRead e.base sB.mem := by rw [memB]; exact code
  obtain ⟨sC, hC⟩ : ∃ v, v = cpuPut (cpuAdvance sB 4) 5 (sB.reg 5 ||| ((32#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireORI mB sB agB bdB 5 5 32
  have cpuC : cpuStep sB (immediate 5 5 32 .ORI) = sC := hC.symm
  rw [cpuC] at agC
  have stepC := step32 agB bdB codeB 8 (by decide) (by decide) pcB (immediate 5 5 32 .ORI)
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := by rw [hC]; exact advanceAt (s := sB) (i := 8) pcB 4
  have stackC : sC.reg 2 = e.cpu.reg 2 := by rw [hC]; exact (putOther sB 4 5 2 _ (by decide)).trans stackB
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (immediate 5 5 32 .ORI), none⟩ : Event) = atStep e a 8 := by
    rw [pcB, stackB]; rfl
  have memC : sC.mem = e.cpu.mem := by rw [hC]; exact memB
  have codeC : Placed e.canRead e.base sC.mem := by rw [memC]; exact code
  obtain ⟨sD, hD⟩ : ∃ v, v = cpuPut (cpuAdvance sC 4) 5 (sC.reg 5 + ((3999#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mD,rtD,bdD,agD,sysD⟩ := retireADDI mC sC agC bdC 5 5 3999
  have cpuD : cpuStep sC (immediate 5 5 3999 .ADDI) = sD := hD.symm
  rw [cpuD] at agD
  have stepD := step32 agC bdC codeC 12 (by decide) (by decide) pcC (immediate 5 5 3999 .ADDI)
    (by decide) (decode12 mC bdC) rtD
  have pcD : sD.pc = pcAt e 16 := by rw [hD]; exact advanceAt (s := sC) (i := 12) pcC 4
  have stackD : sD.reg 2 = e.cpu.reg 2 := by rw [hD]; exact (putOther sC 4 5 2 _ (by decide)).trans stackC
  have obsD : (⟨sC.pc, sC.reg 2, accesses sC (immediate 5 5 3999 .ADDI), none⟩ : Event) = atStep e a 12 := by
    rw [pcC, stackC]; rfl
  have memD : sD.mem = e.cpu.mem := by rw [hD]; exact memC
  have codeD : Placed e.canRead e.base sD.mem := by rw [memD]; exact code
  obtain ⟨sE, hE⟩ : ∃ v, v = cpuPut (cpuAdvance sD 4) 7 (if (sD.reg 5).toNat < (((6#12).signExtend 64)).toNat then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨mE,rtE,bdE,agE,sysE⟩ := retireSLTIU mD sD agD bdD 7 5 6
  have cpuE : cpuStep sD (immediate 7 5 6 .SLTIU) = sE := hE.symm
  rw [cpuE] at agE
  have stepE := step32 agD bdD codeD 16 (by decide) (by decide) pcD (immediate 7 5 6 .SLTIU)
    (by decide) (decode16 mD bdD) rtE
  have pcE : sE.pc = pcAt e 20 := by rw [hE]; exact advanceAt (s := sD) (i := 16) pcD 4
  have stackE : sE.reg 2 = e.cpu.reg 2 := by rw [hE]; exact (putOther sD 4 7 2 _ (by decide)).trans stackD
  have obsE : (⟨sD.pc, sD.reg 2, accesses sD (immediate 7 5 6 .SLTIU), none⟩ : Event) = atStep e a 16 := by
    rw [pcD, stackD]; rfl
  have memE : sE.mem = e.cpu.mem := by rw [hE]; exact memD
  have codeE : Placed e.canRead e.base sE.mem := by rw [memE]; exact code
  obtain ⟨sF, hF⟩ : ∃ v, v = cpuPut (cpuAdvance sE 4) 7 (sE.reg 0 - sE.reg 7) := ⟨_, rfl⟩
  obtain ⟨mF,rtF,bdF,agF,sysF⟩ := retireSUB mE sE agE bdE 7 0 7
  have cpuF : cpuStep sE (alu 7 0 7 .SUB) = sF := hF.symm
  rw [cpuF] at agF
  have stepF := step32 agE bdE codeE 20 (by decide) (by decide) pcE (alu 7 0 7 .SUB)
    (by decide) (decode20 mE bdE) rtF
  have pcF : sF.pc = pcAt e 24 := by rw [hF]; exact advanceAt (s := sE) (i := 20) pcE 4
  have stackF : sF.reg 2 = e.cpu.reg 2 := by rw [hF]; exact (putOther sE 4 7 2 _ (by decide)).trans stackE
  have obsF : (⟨sE.pc, sE.reg 2, accesses sE (alu 7 0 7 .SUB), none⟩ : Event) = atStep e a 20 := by
    rw [pcE, stackE]; rfl
  have memF : sF.mem = e.cpu.mem := by rw [hF]; exact memE
  have codeF : Placed e.canRead e.base sF.mem := by rw [memF]; exact code
  obtain ⟨sG, hG⟩ : ∃ v, v = cpuPut (cpuAdvance sF 4) 5 (sF.reg 5 + ((10#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mG,rtG,bdG,agG,sysG⟩ := retireADDI mF sF agF bdF 5 5 10
  have cpuG : cpuStep sF (immediate 5 5 10 .ADDI) = sG := hG.symm
  rw [cpuG] at agG
  have stepG := step32 agF bdF codeF 24 (by decide) (by decide) pcF (immediate 5 5 10 .ADDI)
    (by decide) (decode24 mF bdF) rtG
  have pcG : sG.pc = pcAt e 28 := by rw [hG]; exact advanceAt (s := sF) (i := 24) pcF 4
  have stackG : sG.reg 2 = e.cpu.reg 2 := by rw [hG]; exact (putOther sF 4 5 2 _ (by decide)).trans stackF
  have obsG : (⟨sF.pc, sF.reg 2, accesses sF (immediate 5 5 10 .ADDI), none⟩ : Event) = atStep e a 24 := by
    rw [pcF, stackF]; rfl
  have memG : sG.mem = e.cpu.mem := by rw [hG]; exact memF
  have codeG : Placed e.canRead e.base sG.mem := by rw [memG]; exact code
  obtain ⟨sH, hH⟩ : ∃ v, v = cpuPut (cpuAdvance sG 4) 5 (sG.reg 5 ^^^ ((16#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mH,rtH,bdH,agH,sysH⟩ := retireXORI mG sG agG bdG 5 5 16
  have cpuH : cpuStep sG (immediate 5 5 16 .XORI) = sH := hH.symm
  rw [cpuH] at agH
  have stepH := step32 agG bdG codeG 28 (by decide) (by decide) pcG (immediate 5 5 16 .XORI)
    (by decide) (decode28 mG bdG) rtH
  have pcH : sH.pc = pcAt e 32 := by rw [hH]; exact advanceAt (s := sG) (i := 28) pcG 4
  have stackH : sH.reg 2 = e.cpu.reg 2 := by rw [hH]; exact (putOther sG 4 5 2 _ (by decide)).trans stackG
  have obsH : (⟨sG.pc, sG.reg 2, accesses sG (immediate 5 5 16 .XORI), none⟩ : Event) = atStep e a 28 := by
    rw [pcG, stackG]; rfl
  have memH : sH.mem = e.cpu.mem := by rw [hH]; exact memG
  have codeH : Placed e.canRead e.base sH.mem := by rw [memH]; exact code
  obtain ⟨sI, hI⟩ : ∃ v, v = cpuPut (cpuAdvance sH 4) 5 (sH.reg 5 &&& sH.reg 7) := ⟨_, rfl⟩
  obtain ⟨mI,rtI,bdI,agI,sysI⟩ := retireAND mH sH agH bdH 5 5 7
  have cpuI : cpuStep sH (alu 5 5 7 .AND) = sI := hI.symm
  rw [cpuI] at agI
  have stepI := step32 agH bdH codeH 32 (by decide) (by decide) pcH (alu 5 5 7 .AND)
    (by decide) (decode32 mH bdH) rtI
  have pcI : sI.pc = pcAt e 36 := by rw [hI]; exact advanceAt (s := sH) (i := 32) pcH 4
  have stackI : sI.reg 2 = e.cpu.reg 2 := by rw [hI]; exact (putOther sH 4 5 2 _ (by decide)).trans stackH
  have obsI : (⟨sH.pc, sH.reg 2, accesses sH (alu 5 5 7 .AND), none⟩ : Event) = atStep e a 32 := by
    rw [pcH, stackH]; rfl
  have memI : sI.mem = e.cpu.mem := by rw [hI]; exact memH
  have codeI : Placed e.canRead e.base sI.mem := by rw [memI]; exact code
  obtain ⟨sJ, hJ⟩ : ∃ v, v = cpuPut (cpuAdvance sI 4) 5 (sI.reg 5 ^^^ ((16#12).signExtend 64)) := ⟨_, rfl⟩
  obtain ⟨mJ,rtJ,bdJ,agJ,sysJ⟩ := retireXORI mI sI agI bdI 5 5 16
  have cpuJ : cpuStep sI (immediate 5 5 16 .XORI) = sJ := hJ.symm
  rw [cpuJ] at agJ
  have stepJ := step32 agI bdI codeI 36 (by decide) (by decide) pcI (immediate 5 5 16 .XORI)
    (by decide) (decode36 mI bdI) rtJ
  have pcJ : sJ.pc = pcAt e 40 := by rw [hJ]; exact advanceAt (s := sI) (i := 36) pcI 4
  have stackJ : sJ.reg 2 = e.cpu.reg 2 := by rw [hJ]; exact (putOther sI 4 5 2 _ (by decide)).trans stackI
  have obsJ : (⟨sI.pc, sI.reg 2, accesses sI (immediate 5 5 16 .XORI), none⟩ : Event) = atStep e a 36 := by
    rw [pcI, stackI]; rfl
  have memJ : sJ.mem = e.cpu.mem := by rw [hJ]; exact memI
  have codeJ : Placed e.canRead e.base sJ.mem := by rw [memJ]; exact code
  obtain ⟨sK, hK⟩ : ∃ v, v = cpuPut (cpuAdvance sJ 4) 7 (if (sJ.reg 6).toNat < (((10#12).signExtend 64)).toNat then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨mK,rtK,bdK,agK,sysK⟩ := retireSLTIU mJ sJ agJ bdJ 7 6 10
  have cpuK : cpuStep sJ (immediate 7 6 10 .SLTIU) = sK := hK.symm
  rw [cpuK] at agK
  have stepK := step32 agJ bdJ codeJ 40 (by decide) (by decide) pcJ (immediate 7 6 10 .SLTIU)
    (by decide) (decode40 mJ bdJ) rtK
  have pcK : sK.pc = pcAt e 44 := by rw [hK]; exact advanceAt (s := sJ) (i := 40) pcJ 4
  have stackK : sK.reg 2 = e.cpu.reg 2 := by rw [hK]; exact (putOther sJ 4 7 2 _ (by decide)).trans stackJ
  have obsK : (⟨sJ.pc, sJ.reg 2, accesses sJ (immediate 7 6 10 .SLTIU), none⟩ : Event) = atStep e a 40 := by
    rw [pcJ, stackJ]; rfl
  have memK : sK.mem = e.cpu.mem := by rw [hK]; exact memJ
  have codeK : Placed e.canRead e.base sK.mem := by rw [memK]; exact code
  obtain ⟨sM, hM⟩ : ∃ v, v = cpuPut (cpuAdvance sK 4) 7 (sK.reg 0 - sK.reg 7) := ⟨_, rfl⟩
  obtain ⟨mM,rtM,bdM,agM,sysM⟩ := retireSUB mK sK agK bdK 7 0 7
  have cpuM : cpuStep sK (alu 7 0 7 .SUB) = sM := hM.symm
  rw [cpuM] at agM
  have stepM := step32 agK bdK codeK 44 (by decide) (by decide) pcK (alu 7 0 7 .SUB)
    (by decide) (decode44 mK bdK) rtM
  have pcM : sM.pc = pcAt e 48 := by rw [hM]; exact advanceAt (s := sK) (i := 44) pcK 4
  have stackM : sM.reg 2 = e.cpu.reg 2 := by rw [hM]; exact (putOther sK 4 7 2 _ (by decide)).trans stackK
  have obsM : (⟨sK.pc, sK.reg 2, accesses sK (alu 7 0 7 .SUB), none⟩ : Event) = atStep e a 44 := by
    rw [pcK, stackK]; rfl
  have memM : sM.mem = e.cpu.mem := by rw [hM]; exact memK
  have codeM : Placed e.canRead e.base sM.mem := by rw [memM]; exact code
  obtain ⟨sN, hN⟩ : ∃ v, v = cpuPut (cpuAdvance sM 4) 6 (sM.reg 6 ^^^ sM.reg 5) := ⟨_, rfl⟩
  obtain ⟨mN,rtN,bdN,agN,sysN⟩ := retireXOR mM sM agM bdM 6 6 5
  have cpuN : cpuStep sM (alu 6 6 5 .XOR) = sN := hN.symm
  rw [cpuN] at agN
  have stepN := step32 agM bdM codeM 48 (by decide) (by decide) pcM (alu 6 6 5 .XOR)
    (by decide) (decode48 mM bdM) rtN
  have pcN : sN.pc = pcAt e 52 := by rw [hN]; exact advanceAt (s := sM) (i := 48) pcM 4
  have stackN : sN.reg 2 = e.cpu.reg 2 := by rw [hN]; exact (putOther sM 4 6 2 _ (by decide)).trans stackM
  have obsN : (⟨sM.pc, sM.reg 2, accesses sM (alu 6 6 5 .XOR), none⟩ : Event) = atStep e a 48 := by
    rw [pcM, stackM]; rfl
  have memN : sN.mem = e.cpu.mem := by rw [hN]; exact memM
  have codeN : Placed e.canRead e.base sN.mem := by rw [memN]; exact code
  obtain ⟨sO, hO⟩ : ∃ v, v = cpuPut (cpuAdvance sN 4) 6 (sN.reg 6 &&& sN.reg 7) := ⟨_, rfl⟩
  obtain ⟨mO,rtO,bdO,agO,sysO⟩ := retireAND mN sN agN bdN 6 6 7
  have cpuO : cpuStep sN (alu 6 6 7 .AND) = sO := hO.symm
  rw [cpuO] at agO
  have stepO := step32 agN bdN codeN 52 (by decide) (by decide) pcN (alu 6 6 7 .AND)
    (by decide) (decode52 mN bdN) rtO
  have pcO : sO.pc = pcAt e 56 := by rw [hO]; exact advanceAt (s := sN) (i := 52) pcN 4
  have stackO : sO.reg 2 = e.cpu.reg 2 := by rw [hO]; exact (putOther sN 4 6 2 _ (by decide)).trans stackN
  have obsO : (⟨sN.pc, sN.reg 2, accesses sN (alu 6 6 7 .AND), none⟩ : Event) = atStep e a 52 := by
    rw [pcN, stackN]; rfl
  have memO : sO.mem = e.cpu.mem := by rw [hO]; exact memN
  have codeO : Placed e.canRead e.base sO.mem := by rw [memO]; exact code
  obtain ⟨sL, hL⟩ : ∃ v, v = cpuPut (cpuAdvance sO 4) 5 (sO.reg 5 ^^^ sO.reg 6) := ⟨_, rfl⟩
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireXOR mO sO agO bdO 5 5 6
  have cpuL : cpuStep sO (alu 5 5 6 .XOR) = sL := hL.symm
  rw [cpuL] at agL
  have stepL := step32 agO bdO codeO 56 (by decide) (by decide) pcO (alu 5 5 6 .XOR)
    (by decide) (decode56 mO bdO) rtL
  have pcL : sL.pc = pcAt e 60 := by rw [hL]; exact advanceAt (s := sO) (i := 56) pcO 4
  have stackL : sL.reg 2 = e.cpu.reg 2 := by rw [hL]; exact (putOther sO 4 5 2 _ (by decide)).trans stackO
  have obsL : (⟨sO.pc, sO.reg 2, accesses sO (alu 5 5 6 .XOR), none⟩ : Event) = atStep e a 56 := by
    rw [pcO, stackO]; rfl
  have memL : sL.mem = e.cpu.mem := by rw [hL]; exact memO
  have lenL : sL.reg 5 = val := by
    simp (config := {decide := true}) only [hL,hO,hN,hM,hK,hJ,hI,hH,hG,hF,hE,hD,hC,hB,sA,putSelf,putOther]
    exact compute (addr (u64At m a.view))
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r := by
    simp only [hL,hO,hN,hM,hK,hJ,hI,hH,hG,hF,hE,hD,hC,hB,sA,s0,putOther _ _ _ _ _ hr.2.1,putOther _ _ _ _ _ hr.2.2.1,
      putOther _ _ _ _ _ hr.2.2.2.1]
  have outL := (keep 11 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast := memL
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 11).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 60 (by decide) (by decide) pcL
    publish (by decide) (decode60 mL bdL) rt0
  have ptr : sL.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 11 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, lenL, memLast]
    <;> rfl
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 64 := advanceAt (s := sL) (i := 60) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 64 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 66 := advanceAt (s := s1) (i := 64) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans
      ((show s1.reg r = sL.reg r from rfl).trans (keep r hr))
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 66 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 60 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 64 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 66 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 66] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have walk := toNext (e := e) stepA agA cpuA rfl obsA
    (toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC
    (toNext (e := e) stepD agD cpuD rfl obsD
    (toNext (e := e) stepE agE cpuE rfl obsE
    (toNext (e := e) stepF agF cpuF rfl obsF
    (toNext (e := e) stepG agG cpuG rfl obsG
    (toNext (e := e) stepH agH cpuH rfl obsH
    (toNext (e := e) stepI agI cpuI rfl obsI
    (toNext (e := e) stepJ agJ cpuJ rfl obsJ
    (toNext (e := e) stepK agK cpuK rfl obsK
    (toNext (e := e) stepM agM cpuM rfl obsM
    (toNext (e := e) stepN agN cpuN rfl obsN
    (toNext (e := e) stepO agO cpuO rfl obsO
    (toNext (e := e) stepL agL cpuL rfl obsL tail))))))))))))))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysE.trans (sysF.trans (sysG.trans (sysH.trans (sysI.trans (sysJ.trans (sysK.trans (sysM.trans (sysN.trans (sysO.trans (sysL.trans (sys0.trans (sys1.trans (sys2)))))))))))))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, (result_iff he).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = room m a := rfl
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.lantern_app_hex_digit
