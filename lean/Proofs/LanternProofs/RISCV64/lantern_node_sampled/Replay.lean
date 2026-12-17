import LanternProofs.RISCV64.lantern_node_sampled.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_sampled

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSampled
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 64000
set_option maxHeartbeats 9000000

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
    if i = 4 then [⟨false, addr (a.view + 8), 8⟩] else
    if i = 8 then [⟨false, addr a.index, 8⟩] else
    if i = 48 then [⟨true, addr a.out, 8⟩] else [], none⟩

def footprint (e : Env) (_ : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24,28,32,36,40,44,48,52,56].map (atStep e a)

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
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 28 ∧
      BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val] ≠ 29 := by decide

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ 16) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.view + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.view + off), 8⟩] := by
  intro imm i dest
  have choices : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 := by
    change off + 8 ≤ 16 at ok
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
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (.inl (addr_within_sub he.viewFit ok hj)))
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

private theorem compute (lo hi i : Addr) :
    let l : Addr := if i.toNat < 64 then 1 else 0
    let h : Addr := if i.toNat < 128 then 1 else 0
    (((lo &&& (0-l)) ||| (hi &&& (l-h))) >>> (i.toNat % 64)) &&& 1 = sample lo hi i := by
  have a : i < 64 ↔ i.toNat < 64 := Iff.rfl
  have b : i < 128 ↔ i.toNat < 128 := Iff.rfl
  have ones : (0 : Addr) - 1 = BitVec.allOnes 64 := by decide
  dsimp only [sample,select]
  simp only [a,b]
  have mask (v : Addr) : v &&& (0xffffffffffffffff#64) = v := BitVec.and_allOnes
  by_cases h : i.toNat < 64
  · simp [sample, select, a, b, h, show i.toNat < 128 by omega, ones,mask]
  · by_cases k : i.toNat < 128 <;> simp [sample, select, a, b, h, k, ones,mask]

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
  have index : s0.reg 11 = addr a.index := h.argRegs 1 (by simp [argsList])
  have output : s0.reg 12 = addr a.out := h.argRegs 2 (by simp [argsList])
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
  have inputA : sA.reg 10 = addr a.view := by
    simp (config := {decide := true}) only [sA, putOther, input]
  let sB := cpuPut (cpuAdvance sA 4) 6 (addr (u64At m (a.view + 8)))
  obtain ⟨mB,rtB,bdB,agB,sysB,cpuB,accessB⟩ :=
    loadField ha he (s := sA) agA bdA inputA mem0 6 8 (by decide) (by decide)
  change StateAgrees e.canRead mB sB at agB
  change cpuStep sA (readAt 6 8) = sB at cpuB
  change accesses sA (readAt 6 8) = _ at accessB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (readAt 6 8)
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  have stackB : sB.reg 2 = e.cpu.reg 2 := (putOther sA 4 6 2 _ (by decide)).trans stackA
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (readAt 6 8), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, stackA, accessB]; rfl

  have inputB : sB.reg 11 = addr a.index := by
    simp (config := {decide := true}) only [sB,sA,putOther,index]
  have ptrB : sB.reg 11 + (0#12).signExtend 64 = addr a.index := (BitVec.add_zero _).trans inputB
  have winB : RAMWindow (sB.reg 11 + (0#12).signExtend 64) 8 := ptrB.symm ▸ ha.2.2.2.1
  have alignB : (sB.reg 11 + (0#12).signExtend 64).toNat % 8 = 0 := by
    have := he.indexFit
    unfold Fits at this
    rw [ptrB,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : a.index < 2^64)]
    exact he.indexAligned
  have permB : canReadSpan e.canRead (sB.reg 11 + (0#12).signExtend 64) 8 = true := by
    rw [ptrB]
    exact bytePermissions (fun _ hj => h.readPerm _ (.inr (addr_within_sub he.indexFit (by decide : 0+8 ≤ 8) hj)))
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := NodeForkLimit.retire_load_8 mB sB agB bdB 4 11 7 0 winB alignB permB
  have readC : read64Mem sB.mem (sB.reg 11 + (0#12).signExtend 64) = addr (u64At m a.index) := by
    rw [ptrB,show sB.mem = m from mem0, read64Mem_eq_ofNat_u64At m _ he.indexFit]
  let sC := cpuPut (cpuAdvance sB 4) 7 (addr (u64At m a.index))
  have cpuC : cpuStep sB readIndex = sC := by unfold sC;rw [←readC];rfl
  change StateAgrees e.canRead mC (cpuStep sB readIndex) at agC
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB readIndex
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  have stackC : sC.reg 2 = e.cpu.reg 2 := (putOther sB 4 7 2 _ (by decide)).trans stackB
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB readIndex, none⟩ : Event) = atStep e a 8 :=
    Event.mk.injEq .. |>.mpr ⟨pcB, stackB, congrArg (fun p => [DataAccess.mk false p 8]) ptrB, rfl⟩
  have memC : sC.mem = e.cpu.mem := rfl
  have codeC : Placed e.canRead e.base sC.mem := code
  obtain ⟨sD, hD⟩ : ∃ v, v = cpuPut (cpuAdvance sC 4) 28 (if (sC.reg 7).toNat < 64 then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨mD,rtD,bdD,agD,sysD⟩ := retireSLTIU mC sC agC bdC 28 7 64
  have cpuD : cpuStep sC (immediate 28 7 64 .SLTIU) = sD := hD.symm
  rw [cpuD] at agD
  have stepD := step32 agC bdC codeC 12 (by decide) (by decide) pcC (immediate 28 7 64 .SLTIU)
    (by decide) (decode12 mC bdC) rtD
  have pcD : sD.pc = pcAt e 16 := by rw [hD]; exact advanceAt (s := sC) (i := 12) pcC 4
  have stackD : sD.reg 2 = e.cpu.reg 2 := by rw [hD]; exact (putOther sC 4 28 2 _ (by decide)).trans stackC
  have obsD : (⟨sC.pc, sC.reg 2, accesses sC (immediate 28 7 64 .SLTIU), none⟩ : Event) = atStep e a 12 := by
    rw [pcC, stackC]; rfl
  have memD : sD.mem = e.cpu.mem := by rw [hD]; exact memC
  have codeD : Placed e.canRead e.base sD.mem := by rw [memD]; exact code
  obtain ⟨sE, hE⟩ : ∃ v, v = cpuPut (cpuAdvance sD 4) 29 (if (sD.reg 7).toNat < 128 then 1 else 0) := ⟨_, rfl⟩
  obtain ⟨mE,rtE,bdE,agE,sysE⟩ := retireSLTIU mD sD agD bdD 29 7 128
  have cpuE : cpuStep sD (immediate 29 7 128 .SLTIU) = sE := hE.symm
  rw [cpuE] at agE
  have stepE := step32 agD bdD codeD 16 (by decide) (by decide) pcD (immediate 29 7 128 .SLTIU)
    (by decide) (decode16 mD bdD) rtE
  have pcE : sE.pc = pcAt e 20 := by rw [hE]; exact advanceAt (s := sD) (i := 16) pcD 4
  have stackE : sE.reg 2 = e.cpu.reg 2 := by rw [hE]; exact (putOther sD 4 29 2 _ (by decide)).trans stackD
  have obsE : (⟨sD.pc, sD.reg 2, accesses sD (immediate 29 7 128 .SLTIU), none⟩ : Event) = atStep e a 16 := by
    rw [pcD, stackD]; rfl
  have memE : sE.mem = e.cpu.mem := by rw [hE]; exact memD
  have codeE : Placed e.canRead e.base sE.mem := by rw [memE]; exact code
  obtain ⟨sF, hF⟩ : ∃ v, v = cpuPut (cpuAdvance sE 4) 29 (sE.reg 28 - sE.reg 29) := ⟨_, rfl⟩
  obtain ⟨mF,rtF,bdF,agF,sysF⟩ := retireSUB mE sE agE bdE 29 28 29
  have cpuF : cpuStep sE (alu 29 28 29 .SUB) = sF := hF.symm
  rw [cpuF] at agF
  have stepF := step32 agE bdE codeE 20 (by decide) (by decide) pcE (alu 29 28 29 .SUB)
    (by decide) (decode20 mE bdE) rtF
  have pcF : sF.pc = pcAt e 24 := by rw [hF]; exact advanceAt (s := sE) (i := 20) pcE 4
  have stackF : sF.reg 2 = e.cpu.reg 2 := by rw [hF]; exact (putOther sE 4 29 2 _ (by decide)).trans stackE
  have obsF : (⟨sE.pc, sE.reg 2, accesses sE (alu 29 28 29 .SUB), none⟩ : Event) = atStep e a 20 := by
    rw [pcE, stackE]; rfl
  have memF : sF.mem = e.cpu.mem := by rw [hF]; exact memE
  have codeF : Placed e.canRead e.base sF.mem := by rw [memF]; exact code
  obtain ⟨sG, hG⟩ : ∃ v, v = cpuPut (cpuAdvance sF 4) 28 (sF.reg 0 - sF.reg 28) := ⟨_, rfl⟩
  obtain ⟨mG,rtG,bdG,agG,sysG⟩ := retireSUB mF sF agF bdF 28 0 28
  have cpuG : cpuStep sF (alu 28 0 28 .SUB) = sG := hG.symm
  rw [cpuG] at agG
  have stepG := step32 agF bdF codeF 24 (by decide) (by decide) pcF (alu 28 0 28 .SUB)
    (by decide) (decode24 mF bdF) rtG
  have pcG : sG.pc = pcAt e 28 := by rw [hG]; exact advanceAt (s := sF) (i := 24) pcF 4
  have stackG : sG.reg 2 = e.cpu.reg 2 := by rw [hG]; exact (putOther sF 4 28 2 _ (by decide)).trans stackF
  have obsG : (⟨sF.pc, sF.reg 2, accesses sF (alu 28 0 28 .SUB), none⟩ : Event) = atStep e a 24 := by
    rw [pcF, stackF]; rfl
  have memG : sG.mem = e.cpu.mem := by rw [hG]; exact memF
  have codeG : Placed e.canRead e.base sG.mem := by rw [memG]; exact code
  obtain ⟨sH, hH⟩ : ∃ v, v = cpuPut (cpuAdvance sG 4) 5 (sG.reg 5 &&& sG.reg 28) := ⟨_, rfl⟩
  obtain ⟨mH,rtH,bdH,agH,sysH⟩ := retireAND mG sG agG bdG 5 5 28
  have cpuH : cpuStep sG (alu 5 5 28 .AND) = sH := hH.symm
  rw [cpuH] at agH
  have stepH := step32 agG bdG codeG 28 (by decide) (by decide) pcG (alu 5 5 28 .AND)
    (by decide) (decode28 mG bdG) rtH
  have pcH : sH.pc = pcAt e 32 := by rw [hH]; exact advanceAt (s := sG) (i := 28) pcG 4
  have stackH : sH.reg 2 = e.cpu.reg 2 := by rw [hH]; exact (putOther sG 4 5 2 _ (by decide)).trans stackG
  have obsH : (⟨sG.pc, sG.reg 2, accesses sG (alu 5 5 28 .AND), none⟩ : Event) = atStep e a 28 := by
    rw [pcG, stackG]; rfl
  have memH : sH.mem = e.cpu.mem := by rw [hH]; exact memG
  have codeH : Placed e.canRead e.base sH.mem := by rw [memH]; exact code
  obtain ⟨sI, hI⟩ : ∃ v, v = cpuPut (cpuAdvance sH 4) 6 (sH.reg 6 &&& sH.reg 29) := ⟨_, rfl⟩
  obtain ⟨mI,rtI,bdI,agI,sysI⟩ := retireAND mH sH agH bdH 6 6 29
  have cpuI : cpuStep sH (alu 6 6 29 .AND) = sI := hI.symm
  rw [cpuI] at agI
  have stepI := step32 agH bdH codeH 32 (by decide) (by decide) pcH (alu 6 6 29 .AND)
    (by decide) (decode32 mH bdH) rtI
  have pcI : sI.pc = pcAt e 36 := by rw [hI]; exact advanceAt (s := sH) (i := 32) pcH 4
  have stackI : sI.reg 2 = e.cpu.reg 2 := by rw [hI]; exact (putOther sH 4 6 2 _ (by decide)).trans stackH
  have obsI : (⟨sH.pc, sH.reg 2, accesses sH (alu 6 6 29 .AND), none⟩ : Event) = atStep e a 32 := by
    rw [pcH, stackH]; rfl
  have memI : sI.mem = e.cpu.mem := by rw [hI]; exact memH
  have codeI : Placed e.canRead e.base sI.mem := by rw [memI]; exact code
  obtain ⟨sJ, hJ⟩ : ∃ v, v = cpuPut (cpuAdvance sI 4) 5 (sI.reg 5 ||| sI.reg 6) := ⟨_, rfl⟩
  obtain ⟨mJ,rtJ,bdJ,agJ,sysJ⟩ := retireOR mI sI agI bdI 5 5 6
  have cpuJ : cpuStep sI (alu 5 5 6 .OR) = sJ := hJ.symm
  rw [cpuJ] at agJ
  have stepJ := step32 agI bdI codeI 36 (by decide) (by decide) pcI (alu 5 5 6 .OR)
    (by decide) (decode36 mI bdI) rtJ
  have pcJ : sJ.pc = pcAt e 40 := by rw [hJ]; exact advanceAt (s := sI) (i := 36) pcI 4
  have stackJ : sJ.reg 2 = e.cpu.reg 2 := by rw [hJ]; exact (putOther sI 4 5 2 _ (by decide)).trans stackI
  have obsJ : (⟨sI.pc, sI.reg 2, accesses sI (alu 5 5 6 .OR), none⟩ : Event) = atStep e a 36 := by
    rw [pcI, stackI]; rfl
  have memJ : sJ.mem = e.cpu.mem := by rw [hJ]; exact memI
  have codeJ : Placed e.canRead e.base sJ.mem := by rw [memJ]; exact code
  obtain ⟨sK, hK⟩ : ∃ v, v = cpuPut (cpuAdvance sJ 4) 5 (sJ.reg 5 >>> ((sJ.reg 7).toNat % 64)) := ⟨_, rfl⟩
  obtain ⟨mK,rtK,bdK,agK,sysK⟩ := retireSRL mJ sJ agJ bdJ 5 5 7
  have cpuK : cpuStep sJ (alu 5 5 7 .SRL) = sK := hK.symm
  rw [cpuK] at agK
  have stepK := step32 agJ bdJ codeJ 40 (by decide) (by decide) pcJ (alu 5 5 7 .SRL)
    (by decide) (decode40 mJ bdJ) rtK
  have pcK : sK.pc = pcAt e 44 := by rw [hK]; exact advanceAt (s := sJ) (i := 40) pcJ 4
  have stackK : sK.reg 2 = e.cpu.reg 2 := by rw [hK]; exact (putOther sJ 4 5 2 _ (by decide)).trans stackJ
  have obsK : (⟨sJ.pc, sJ.reg 2, accesses sJ (alu 5 5 7 .SRL), none⟩ : Event) = atStep e a 40 := by
    rw [pcJ, stackJ]; rfl
  have memK : sK.mem = e.cpu.mem := by rw [hK]; exact memJ
  have codeK : Placed e.canRead e.base sK.mem := by rw [memK]; exact code
  obtain ⟨sL, hL⟩ : ∃ v, v = cpuPut (cpuAdvance sK 4) 5 (sK.reg 5 &&& 1) := ⟨_, rfl⟩
  obtain ⟨mL,rtL,bdL,agL,sysL⟩ := retireANDI mK sK agK bdK 5 5 1
  have cpuL : cpuStep sK (immediate 5 5 1 .ANDI) = sL := hL.symm
  rw [cpuL] at agL
  have stepL := step32 agK bdK codeK 44 (by decide) (by decide) pcK (immediate 5 5 1 .ANDI)
    (by decide) (decode44 mK bdK) rtL
  have pcL : sL.pc = pcAt e 48 := by rw [hL]; exact advanceAt (s := sK) (i := 44) pcK 4
  have stackL : sL.reg 2 = e.cpu.reg 2 := by rw [hL]; exact (putOther sK 4 5 2 _ (by decide)).trans stackK
  have obsL : (⟨sK.pc, sK.reg 2, accesses sK (immediate 5 5 1 .ANDI), none⟩ : Event) = atStep e a 44 := by
    rw [pcK, stackK]; rfl
  have memL : sL.mem = e.cpu.mem := by rw [hL]; exact memK
  have lenL : sL.reg 5 = val := by
    simp (config := {decide := true}) only [hL,hK,hJ,hI,hH,hG,hF,hE,hD,sC,sB,sA,putSelf,putOther,show s0.reg 0 = 0 from rfl]
    exact compute (addr (u64At m a.view)) (addr (u64At m (a.view + 8))) (addr (u64At m a.index))
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29) : sL.reg r = e.cpu.reg r := by
    simp only [hL,hK,hJ,hI,hH,hG,hF,hE,hD,sC,sB,sA,s0,putOther _ _ _ _ _ hr.2.1,putOther _ _ _ _ _ hr.2.2.1,
      putOther _ _ _ _ _ hr.2.2.2.1,putOther _ _ _ _ _ hr.2.2.2.2.1,putOther _ _ _ _ _ hr.2.2.2.2.2]
  have outL := (keep 12 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast := memL
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 4) 10 0
  have frame (q) (hq : ¬spec.writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 12).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 48 (by decide) (by decide) pcL
    publish (by decide) (decode48 mL bdL) rt0
  have ptr : sL.reg 12 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 12 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, lenL, memLast]
  change StateAgrees e.canRead m1 (cpuStep sL publish) at ag1
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 52 := advanceAt (s := sL) (i := 48) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireAddi m1 s1 ag1 bd1 10 0 0
  have step1 := step32 ag1 bd1 updated 52 (by decide) (by decide) pc1
    (addi 10 0 0) (by decide) (decode52 m1 bd1) rt1
  have cpu1 : cpuStep s1 (addi 10 0 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (addi 10 0 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 56 := advanceAt (s := s1) (i := 52) pc1 4
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 28 ∧ r ≠ 29) : s2.reg r = e.cpu.reg r :=
    (putOther s1 4 10 r 0 hr.1).trans
      ((show s1.reg r = sL.reg r from rfl).trans (keep r hr))
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireWide m2 s2 ag2 bd2 even
  have step2 := step32 ag2 bd2 updated 56 (by decide) (by decide) pc2
    wideRet (by decide) (decode56 m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 wideRet⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 48 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (addi 10 0 0), none⟩ : Event) = atStep e a 52 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 wideRet, none⟩ : Event) = atStep e a 56 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 56] := by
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
    (toNext (e := e) stepL agL cpuL rfl obsL tail)))))))))))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysE.trans (sysF.trans (sysG.trans (sysH.trans (sysI.trans (sysJ.trans (sysK.trans (sysL.trans (sys0.trans (sys1.trans (sys2))))))))))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, (result_iff he).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 4 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = room m a := rfl
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.lantern_node_sampled
