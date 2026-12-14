import LanternProofs.RISCV64.lantern_node_max_blobs.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_max_blobs

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeForkLimit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (cpuStep accesses SailWalk retireBltu retireSll)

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
    if i = 12 then [⟨false, addr (a.view + 8), 8⟩] else
    if i = 16 then [⟨false, addr (a.view + 16), 8⟩] else
    if i = 28 then [⟨false, addr (a.view + 24), 8⟩] else
    if i = 44 then [⟨true, addr a.out, 8⟩] else [], none⟩

def available (m : Lantern.Reference.Memory) (a : Args) :=
  (addr (u64At m a.view) - 88) >>> (3 : Nat)

def laterFork (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  addr (cutoff k) ≤ addr (u64At m (a.view + 8))

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (laterFork m a) := by
  unfold laterFork
  infer_instance

def bound (m : Lantern.Reference.Memory) (a : Args) :=
  if laterFork m a then addr (late k m a) else addr (early k m a)

def useBound (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  bound m a ≤ test k (available m a)

instance (m : Lantern.Reference.Memory) (a : Args) : Decidable (useBound m a) := by
  unfold useBound
  infer_instance

def tailEvents (e : Env) (a : Args) := [44,48,50].map (atStep e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12,16,20,24].map (atStep e a) ++
    ((if laterFork m a then [atStep e a 28] else []) ++
    ([32,36].map (atStep e a) ++
    ((if useBound m a then [atStep e a 40] else []) ++ tailEvents e a)))

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec k).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec k).writable m a q → final.cpu.mem q = m q

private theorem keepCode {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {mem : Lantern.Reference.Memory}
    (hs : Placed e.canRead e.base e.cpu.mem)
    (h : ∀ p, ¬(spec k).writable m a p → mem p = e.cpu.mem p) : Placed e.canRead e.base mem := by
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

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry k m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ viewBytes k) (align : off % 8 = 0) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (a.view + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (a.view + off), 8⟩] := by
  intro imm i dest
  have choices : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 := by
    change off + 8 ≤ 32 at ok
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

private theorem chooseFork {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (code : Placed e.canRead e.base s.mem) (pc : s.pc = pcAt e 24) (sp : s.reg 2 = e.cpu.reg 2)
    (ha : admitted e m a) (he : Entry k m a) (input : s.reg 10 = addr a.view) (mem : s.mem = m)
    (hf : s.reg 6 = addr (u64At m (a.view + 8))) (hc : s.reg 17 = addr (cutoff k))
    (hold : s.reg 7 = addr (early k m a)) :
    ∃ v t, ScalarBoard v ∧ StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧
      t.pc = pcAt e 32 ∧ t.mem = s.mem ∧ (∀ r, r ≠ 7 → t.reg r = s.reg r) ∧
      t.reg 7 = (if laterFork m a then addr (late k m a) else addr (early k m a)) ∧
      ∀ mf sf es, SailWalk e.canRead v t mf sf es →
        SailWalk e.canRead u s mf sf (atStep e a 24 ::
          ((if laterFork m a then [atStep e a 28] else []) ++ es)) := by
  have even : Sail.BitVec.access (s.pc + (8#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [pc, pcAt, show (8#13).signExtend 64 = addr 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bdv,agv,sys⟩ := retireBltu u s ag bd 6 17 8 even
  have step := step32 ag bd code 24 (by decide) (by decide) pc (br 6 17 8 .BLTU)
    (by decide) (decode24 u bd) rt
  have obs : (⟨s.pc, s.reg 2, accesses s (br 6 17 8 .BLTU), none⟩ : Event) = atStep e a 24 := by
    rw [pc, sp]; rfl
  have cpu : cpuStep s (br 6 17 8 .BLTU) =
      if laterFork m a then cpuAdvance s 4 else cpuAdvance s 8 := by
    change (if decide ((s.reg 6).toNat < (s.reg 17).toNat) then cpuAdvance s 8 else cpuAdvance s 4) = _
    rw [hf, hc]
    simp only [laterFork, BitVec.le_def, decide_eq_true_eq, ← Nat.not_le, ite_not]
  by_cases hcase : laterFork m a
  · rw [ite_eq_left hcase] at cpu
    rw [cpu] at agv
    let q := cpuAdvance s 4
    have pcq : q.pc = pcAt e 28 := advanceAt (i := 24) pc 4
    let t := cpuPut (cpuAdvance q 4) 7 (addr (late k m a))
    obtain ⟨w,rtq,bdw,agw,sysq,cpuq,access⟩ :=
      loadField ha he (s := q) agv bdv input mem 7 24 (by decide) (by decide)
    change accesses q (readAt 7 24) = _ at access
    have stepq := step32 agv bdv code 28 (by decide) (by decide) pcq
      (readAt 7 24) (by decide) (decode28 v bdv) rtq
    have obsq : (⟨q.pc, q.reg 2, accesses q (readAt 7 24), none⟩ : Event) = atStep e a 28 := by
      rw [pcq, show q.reg 2 = e.cpu.reg 2 from sp, access]; rfl
    refine ⟨w, t, bdw, agw, sys.trans sysq, advanceAt (s := q) (i := 28) pcq 4, rfl,
      fun r hr => putOther q 4 7 r _ hr, ?_, ?_⟩
    · rw [ite_eq_left hcase]
      exact putSelf q 4 7 _ (by decide)
    · intro mf sf es rest
      rw [ite_eq_left hcase]
      exact toNext (e := e) step agv cpu rfl obs (toNext (e := e) stepq agw cpuq rfl obsq rest)
  · rw [ite_eq_right hcase] at cpu
    rw [cpu] at agv
    refine ⟨v, cpuAdvance s 8, bdv, agv, sys, advanceAt (i := 24) pc 8, rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · rw [ite_eq_right hcase]; exact hold
    · intro mf sf es rest
      rw [ite_eq_right hcase]
      exact toNext (e := e) step agv cpu rfl obs rest

private theorem chooseLimit {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (code : Placed e.canRead e.base s.mem) (pc : s.pc = pcAt e 36) (sp : s.reg 2 = e.cpu.reg 2)
    (hc : s.reg 6 = test k (available m a)) (hb : s.reg 7 = bound m a)
    (hold : s.reg 5 = available m a) :
    ∃ v t, ScalarBoard v ∧ StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧
      t.pc = pcAt e 44 ∧ t.mem = s.mem ∧ (∀ r, r ≠ 5 → t.reg r = s.reg r) ∧
      t.reg 5 = (if useBound m a then times k (bound m a) else available m a) ∧
      ∀ mf sf es, SailWalk e.canRead v t mf sf es →
        SailWalk e.canRead u s mf sf (atStep e a 36 ::
          ((if useBound m a then [atStep e a 40] else []) ++ es)) := by
  have even : Sail.BitVec.access (s.pc + (8#13).signExtend 64) 0 = 0#1 := by
    apply access0_of_mod2
    rw [pc, pcAt, show (8#13).signExtend 64 = addr 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bdv,agv,sys⟩ := retireBltu u s ag bd 6 7 8 even
  have step := step32 ag bd code 36 (by decide) (by decide) pc (br 6 7 8 .BLTU)
    (by decide) (decode36 u bd) rt
  have obs : (⟨s.pc, s.reg 2, accesses s (br 6 7 8 .BLTU), none⟩ : Event) = atStep e a 36 := by
    rw [pc, sp]; rfl
  have cpu : cpuStep s (br 6 7 8 .BLTU) =
      if useBound m a then cpuAdvance s 4 else cpuAdvance s 8 := by
    change (if decide ((s.reg 6).toNat < (s.reg 7).toNat) then cpuAdvance s 8 else cpuAdvance s 4) = _
    rw [hc, hb]
    simp only [useBound, BitVec.le_def, decide_eq_true_eq, ← Nat.not_le, ite_not]
  by_cases hcase : useBound m a
  · rw [ite_eq_left hcase] at cpu
    rw [cpu] at agv
    let q := cpuAdvance s 4
    have pcq : q.pc = pcAt e 40 := advanceAt (i := 36) pc 4
    let t := cpuPut (cpuAdvance q 4) 5 (times k (bound m a))
    obtain ⟨w,rtq,bdw,agw,sysq⟩ := retireSll v q agv bdv 5 7 7
    have cpuq : cpuStep q (shift 5 7 7 .SLLI) = t := by
      change cpuPut (cpuAdvance q 4) 5 (q.reg 7 <<< (7 : Nat)) = _
      rw [show q.reg 7 = bound m a from hb]
      <;> rfl
    rw [cpuq] at agw
    have stepq := step32 agv bdv code 40 (by decide) (by decide) pcq
      (shift 5 7 7 .SLLI) (by decide) (decode40 v bdv) rtq
    have obsq : (⟨q.pc, q.reg 2, accesses q (shift 5 7 7 .SLLI), none⟩ : Event) = atStep e a 40 := by
      rw [pcq, show q.reg 2 = e.cpu.reg 2 from sp]; rfl
    refine ⟨w, t, bdw, agw, sys.trans sysq, advanceAt (s := q) (i := 40) pcq 4, rfl,
      fun r hr => putOther q 4 5 r _ hr, ?_, ?_⟩
    · rw [ite_eq_left hcase]
      exact putSelf q 4 5 _ (by decide)
    · intro mf sf es rest
      rw [ite_eq_left hcase]
      exact toNext (e := e) step agv cpu rfl obs (toNext (e := e) stepq agw cpuq rfl obsq rest)
  · rw [ite_eq_right hcase] at cpu
    rw [cpu] at agv
    refine ⟨v, cpuAdvance s 8, bdv, agv, sys, advanceAt (i := 36) pc 8, rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · rw [ite_eq_right hcase]; exact hold
    · intro mf sf es rest
      rw [ite_eq_right hcase]
      exact toNext (e := e) step agv cpu rfl obs rest

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry k m a) : Nonempty (Replay e m a) := by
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
  let stride := addr (u64At m a.view)
  let slots := available m a
  let val := if useBound m a then times k (bound m a) else slots
  let sA := cpuPut (cpuAdvance s0 4) 5 (stride)
  obtain ⟨mA,rtA,bdA,agA,sysA,cpuA,accessA⟩ :=
    loadField ha he (s := s0) ag0 bd0 (by
      simp (config := {decide := true}) only [s0, putOther, input]) mem0 5 0 (by decide) (by decide)
  change StateAgrees e.canRead mA sA at agA
  change cpuStep s0 (loadRoom 0) = sA at cpuA
  change accesses s0 (loadRoom 0) = _ at accessA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (loadRoom 0)
    (by decide) (decode0 m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have spA : sA.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans rfl
  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (loadRoom 0), none⟩ : Event) = atStep e a 0 := by
    rw [pc0, accessA]; rfl
  let sB := cpuPut (cpuAdvance sA 4) 5 (stride - 88)
  obtain ⟨mB,rtB,bdB,agB,sysB⟩ := retireAddi mA sA agA bdA 5 5 0xfa8
  have cpuB : cpuStep sA (addi 5 5 0xfa8) = sB := by
    change cpuPut (cpuAdvance sA 4) 5 (sA.reg 5 + (0xfa8#12).signExtend 64) = _
    rw [show sA.reg 5 = stride from putSelf s0 4 5 _ (by decide),
      show stride + (0xfa8#12).signExtend 64 = stride - 88 by
        rw [show (0xfa8#12).signExtend 64 = -(88#64) by decide, BitVec.sub_eq_add_neg]; rfl]
  rw [cpuB] at agB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (addi 5 5 0xfa8)
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  have spB : sB.reg 2 = e.cpu.reg 2 := (putOther sA 4 5 2 _ (by decide)).trans spA
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (addi 5 5 0xfa8), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, spA]; rfl
  let sC := cpuPut (cpuAdvance sB 4) 5 (slots)
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireSrl mB sB agB bdB 5 5 3
  have cpuC : cpuStep sB (shift 5 5 3 .SRLI) = sC := by
    change cpuPut (cpuAdvance sB 4) 5 (sB.reg 5 >>> (3 : Nat)) = _
    rw [show sB.reg 5 = stride - 88 from putSelf sA 4 5 _ (by decide)]
    <;> rfl
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB (shift 5 5 3 .SRLI)
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  have spC : sC.reg 2 = e.cpu.reg 2 := (putOther sB 4 5 2 _ (by decide)).trans spB
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (shift 5 5 3 .SRLI), none⟩ : Event) = atStep e a 8 := by
    rw [pcB, spB]; rfl
  let sD := cpuPut (cpuAdvance sC 4) 6 (addr (u64At m (a.view + 8)))
  obtain ⟨mD,rtD,bdD,agD,sysD,cpuD,accessD⟩ :=
    loadField ha he (s := sC) agC bdC (by
      simp (config := {decide := true}) only [sC, sB, sA, putOther, input]) mem0 6 8 (by decide) (by decide)
  change StateAgrees e.canRead mD sD at agD
  change cpuStep sC (readAt 6 8) = sD at cpuD
  change accesses sC (readAt 6 8) = _ at accessD
  have stepD := step32 agC bdC code 12 (by decide) (by decide) pcC (readAt 6 8)
    (by decide) (decode12 mC bdC) rtD
  have pcD : sD.pc = pcAt e 16 := advanceAt (s := sC) (i := 12) pcC 4
  have spD : sD.reg 2 = e.cpu.reg 2 := (putOther sC 4 6 2 _ (by decide)).trans spC
  have obsD : (⟨sC.pc, sC.reg 2, accesses sC (readAt 6 8), none⟩ : Event) = atStep e a 12 := by
    rw [pcC, spC, accessD]; rfl
  let sE := cpuPut (cpuAdvance sD 4) 7 (addr (early k m a))
  obtain ⟨mE,rtE,bdE,agE,sysE,cpuE,accessE⟩ :=
    loadField ha he (s := sD) agD bdD (by
      simp (config := {decide := true}) only [sD, sC, sB, sA, putOther, input]) mem0 7 16 (by decide) (by decide)
  change StateAgrees e.canRead mE sE at agE
  change cpuStep sD (readAt 7 16) = sE at cpuE
  change accesses sD (readAt 7 16) = _ at accessE
  have stepE := step32 agD bdD code 16 (by decide) (by decide) pcD (readAt 7 16)
    (by decide) (decode16 mD bdD) rtE
  have pcE : sE.pc = pcAt e 20 := advanceAt (s := sD) (i := 16) pcD 4
  have spE : sE.reg 2 = e.cpu.reg 2 := (putOther sD 4 7 2 _ (by decide)).trans spD
  have obsE : (⟨sD.pc, sD.reg 2, accesses sD (readAt 7 16), none⟩ : Event) = atStep e a 16 := by
    rw [pcD, spD, accessE]; rfl
  let sF := cpuPut (cpuAdvance sE 4) 17 (addr (cutoff k))
  obtain ⟨mF,rtF,bdF,agF,sysF⟩ := retireAddi mE sE agE bdE 17 0 5
  have cpuF : cpuStep sE (addi 17 0 5) = sF := rfl
  rw [cpuF] at agF
  have stepF := step32 agE bdE code 20 (by decide) (by decide) pcE (addi 17 0 5)
    (by decide) (decode20 mE bdE) rtF
  have pcF : sF.pc = pcAt e 24 := advanceAt (s := sE) (i := 20) pcE 4
  have spF : sF.reg 2 = e.cpu.reg 2 := (putOther sE 4 17 2 _ (by decide)).trans spE
  have obsF : (⟨sE.pc, sE.reg 2, accesses sE (addi 17 0 5), none⟩ : Event) = atStep e a 20 := by
    rw [pcE, spE]; rfl
  have savedF (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sF.reg r = e.cpu.reg r := by
    simp only [sF, sE, sD, sC, sB, sA, s0, putOther _ _ _ _ _ hr.2.1, putOther _ _ _ _ _ hr.2.2.1,
      putOther _ _ _ _ _ hr.2.2.2.1, putOther _ _ _ _ _ hr.2.2.2.2]
  have slotsF : sF.reg 5 = available m a := by
    simp (config := {decide := true}) only [sF, sE, sD, sC, putOther, putSelf, slots]
  have forkF : sF.reg 6 = addr (u64At m (a.view + 8)) := by
    simp (config := {decide := true}) only [sF, sE, sD, putOther, putSelf]
  have loF : sF.reg 7 = addr (early k m a) := by
    simp (config := {decide := true}) only [sF, sE, putOther, putSelf]
  have cutF : sF.reg 17 = addr (cutoff k) := putSelf sE 4 17 _ (by decide)
  have inputF : sF.reg 10 = addr a.view := by
    simp (config := {decide := true}) only [sF, sE, sD, sC, sB, sA, putOther, input]
  obtain ⟨mG,sG,bdG,agG,sysG,pcG,memG,savedG,lenG,first⟩ :=
    chooseFork (e := e) (a := a) (m := m) agF bdF code pcF spF ha he inputF mem0 forkF cutF loF
  change sG.reg 7 = bound m a at lenG
  have codeG : Placed e.canRead e.base sG.mem := by rw [memG]; exact code
  have slotsG := (savedG 5 (by decide)).trans slotsF
  have spG := (savedG 2 (by decide)).trans spF
  let sH := cpuPut (cpuAdvance sG 4) 6 (test k (available m a))
  obtain ⟨mH,rtH,bdH,agH,sysH⟩ := retireSrl mG sG agG bdG 6 5 7
  have cpuH : cpuStep sG (shift 6 5 7 .SRLI) = sH := by
    change cpuPut (cpuAdvance sG 4) 6 (sG.reg 5 >>> (7 : Nat)) = _
    rw [slotsG]
    <;> rfl
  rw [cpuH] at agH
  have stepH := step32 agG bdG codeG 32 (by decide) (by decide) pcG (shift 6 5 7 .SRLI)
    (by decide) (decode32 mG bdG) rtH
  have pcH : sH.pc = pcAt e 36 := advanceAt (s := sG) (i := 32) pcG 4
  have obsH : (⟨sG.pc, sG.reg 2, accesses sG (shift 6 5 7 .SRLI), none⟩ : Event) = atStep e a 32 := by
    rw [pcG,spG]; rfl
  have spH : sH.reg 2 = e.cpu.reg 2 := (putOther sG 4 6 2 _ (by decide)).trans spG
  have testH : sH.reg 6 = test k (available m a) := putSelf sG 4 6 _ (by decide)
  have lenH : sH.reg 7 = bound m a := (putOther sG 4 6 7 _ (by decide)).trans lenG
  have slotsH : sH.reg 5 = available m a := (putOther sG 4 6 5 _ (by decide)).trans slotsG
  obtain ⟨mL,sL,bdL,agL,sysL,pcL,memL,savedL,lenL,branch⟩ :=
    chooseLimit (e := e) (a := a) (m := m) agH bdH codeG pcH spH testH lenH slotsH
  change sL.reg 5 = val at lenL
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r := by
    rw [savedL r hr.2.1]
    unfold sH
    rw [putOther _ _ _ _ _ hr.2.2.1]
    exact (savedG r hr.2.2.2.1).trans (savedF r hr)
  have outL := (keep 11 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := memL.trans memG
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬(spec k).writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 11).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 44 (by decide) (by decide) pcL
    publish (by decide) (decode44 mL bdL) rt0
  have ptr : sL.reg 11 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 11 + (0#12).signExtend 64) (sL.reg 5) } = _
    rw [ptr, lenL, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 48 := advanceAt (s := sL) (i := 44) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 48 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 50 := advanceAt (s := s1) (i := 48) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 50 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 44 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 48 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 50 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 50] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have chosen := branch _ _ _ tail
  have measured := toNext (e := e) stepH agH cpuH rfl obsH chosen
  have after := first _ _ _ measured
  have walk := toNext (e := e) stepA agA cpuA rfl obsA
    (toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC
    (toNext (e := e) stepD agD cpuD rfl obsD
    (toNext (e := e) stepE agE cpuE rfl obsE
    (toNext (e := e) stepF agF cpuF rfl obsF after)))))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    simp only [footprint, tailEvents, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysD.trans (sysE.trans (sysF.trans (sysG.trans (sysH.trans (sysL.trans (sys0.trans (sys1.trans (sys2)))))))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, (result_iff k he).mpr ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = room k m a := room_bv k he
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.lantern_node_max_blobs
