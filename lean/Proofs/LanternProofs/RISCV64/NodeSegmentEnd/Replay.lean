import LanternProofs.RISCV64.NodeSegmentEnd.Program

noncomputable section

namespace Lantern.Proofs.RISCV64.NodeSegmentEnd

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeSegmentEnd
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (cpuStep accesses SailWalk retireBne retireSll)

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
    if i = 0 then [⟨false, addr a.query, 8⟩] else
    if i = 4 then [⟨false, addr a.backfill, 8⟩] else
    if i = 16 then [⟨false, addr (a.backfill + 8), 8⟩] else
    if i = 20 then [⟨false, addr a.current, 8⟩] else
    if i = 28 then [⟨false, addr (a.current + 8), 8⟩] else
    if i = 32 then [⟨true, addr a.out, 8⟩] else [], none⟩

def hit (m : Lantern.Reference.Memory) (a : Args) (field : Nat) :=
  addr (u64At m a.query) = addr (u64At m field)

instance (m : Lantern.Reference.Memory) (a : Args) (field : Nat) : Decidable (hit m a field) := by
  unfold hit
  infer_instance

def tailEvents (e : Env) (a : Args) := [32,36,38].map (atStep e a)

def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [0,4,8,12].map (atStep e a) ++
    ((if hit m a a.backfill then [atStep e a 16] else []) ++
    ([20,24].map (atStep e a) ++
    ((if hit m a a.current then [atStep e a 28] else []) ++ tailEvents e a)))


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

private theorem loadField {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a)
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (base : Reg) (p n : Nat) (input : s.reg base = addr p) (mem : s.mem = m)
    (hf : Fits p n) (al : p % 8 = 0) (ram : RAMWindow (addr p) n)
    (read : ∀ q, Within p n q → Readable a q)
    (rd : Reg) (off : Nat) (ok : off + 8 ≤ n) (which : off = 0 ∨ off = 8) :
    let imm := BitVec.ofNat 12 off
    let i := readAt rd base imm
    let dest := cpuPut (cpuAdvance s 4) rd (addr (u64At m (p + off)))
    ∃ v, (retireScalar 4 i).run u = .ok true v ∧ ScalarBoard v ∧ StateAgrees e.canRead v dest ∧
      SystemRegistersAgree u v ∧ cpuStep s i = dest ∧
      accesses s i = [⟨false, addr (p + off), 8⟩] := by
  intro imm i dest
  have immEq : imm.signExtend 64 = addr off := by
    unfold imm
    rcases which with rfl|rfl <;> rfl
  have ptr : s.reg base + imm.signExtend 64 = addr (p + off) := by
    rw [input, immEq, ← BitVec.ofNat_add]
  have fit : Fits (p + off) 8 := by
    unfold Fits at hf ⊢
    omega
  have win : RAMWindow (s.reg base + imm.signExtend 64) 8 := by
    rw [input, immEq]
    exact ram.offset ok
  have hal : (s.reg base + imm.signExtend 64).toNat % 8 = 0 := by
    unfold Fits at fit
    rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p + off < 2^64)]
    omega
  have hr : canReadSpan e.canRead (s.reg base + imm.signExtend 64) 8 = true := by
    rw [ptr]
    exact bytePermissions (fun _ hj => ha.2.1.readPerm _ (read _ (addr_within_sub hf ok hj)))
  obtain ⟨v, rt, bv, av, sys⟩ := NodeForkLimit.retire_load_8 u s ag bd 4 base rd imm win hal hr
  have val : read64Mem s.mem (s.reg base + imm.signExtend 64) = addr (u64At m (p + off)) := by
    rw [ptr, mem, read64Mem_eq_ofNat_u64At m _ fit]
  refine ⟨v, rt, bv, ?_, sys, ?_, ?_⟩
  · unfold dest
    rw [← val]
    exact av
  · unfold dest
    rw [← val]
    rfl
  · exact congrArg (fun p => [DataAccess.mk false p 8]) ptr

private theorem chooseBackfill {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (code : Placed e.canRead e.base s.mem) (pc : s.pc = pcAt e 12) (sp : s.reg 2 = e.cpu.reg 2)
    (ha : admitted e m a) (he : Entry m a) (input : s.reg 12 = addr a.backfill) (mem : s.mem = m)
    (key : s.reg 5 = addr (u64At m a.query)) (num : s.reg 6 = addr (u64At m a.backfill)) :
    ∃ v t, ScalarBoard v ∧ StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧
      t.pc = pcAt e 20 ∧ t.mem = s.mem ∧ (∀ r, r ≠ 7 → t.reg r = s.reg r) ∧
      t.reg 7 = (if hit m a a.backfill then addr (u64At m (a.backfill + 8)) else s.reg 7) ∧
      ∀ mf sf es, SailWalk e.canRead v t mf sf es →
        SailWalk e.canRead u s mf sf (atStep e a 12 ::
          ((if hit m a a.backfill then [atStep e a 16] else []) ++ es)) := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, pcAt, pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bdv,agv,sys⟩ := retireBne u s ag bd 5 6 8 (by decide) even
  have step := step32 ag bd code 12 (by decide) (by decide) pc (br 5 6 8 .BNE)
    (by decide) (decode12 u bd) rt
  have obs : (⟨s.pc, s.reg 2, accesses s (br 5 6 8 .BNE), none⟩ : Event) = atStep e a 12 := by
    rw [pc, sp]; rfl
  have cpu : cpuStep s (br 5 6 8 .BNE) =
      if hit m a a.backfill then cpuAdvance s 4 else cpuAdvance s 8 := by
    change (if decide (s.reg 5 ≠ s.reg 6) then cpuAdvance s 8 else cpuAdvance s 4) = _
    rw [key, num]
    simp only [hit, decide_eq_true_eq, ne_eq, ite_not]
  by_cases hcase : hit m a a.backfill
  · rw [ite_eq_left hcase] at cpu
    rw [cpu] at agv
    let q := cpuAdvance s 4
    have pcq : q.pc = pcAt e 16 := advanceAt (i := 12) pc 4
    let t := cpuPut (cpuAdvance q 4) 7 (addr (u64At m (a.backfill + 8)))
    obtain ⟨w,rtq,bdw,agw,sysq,cpuq,access⟩ :=
      loadField ha (s := q) agv bdv 12 a.backfill 16 input mem he.backfillFits he.backfillAligned
        ha.2.2.2.2.1 (fun _ hq => Or.inr (Or.inr hq)) 7 8 (by decide) (by decide)
    change accesses q (readAt 7 12 8) = _ at access
    have stepq := step32 agv bdv code 16 (by decide) (by decide) pcq
      (readAt 7 12 8) (by decide) (decode16 v bdv) rtq
    have obsq : (⟨q.pc, q.reg 2, accesses q (readAt 7 12 8), none⟩ : Event) = atStep e a 16 := by
      rw [pcq, show q.reg 2 = e.cpu.reg 2 from sp, access]; rfl
    refine ⟨w, t, bdw, agw, sys.trans sysq, advanceAt (s := q) (i := 16) pcq 4, rfl,
      fun r hr => putOther q 4 7 r _ hr, ?_, ?_⟩
    · rw [ite_eq_left hcase]
      exact putSelf q 4 7 _ (by decide)
    · intro mf sf es rest
      rw [ite_eq_left hcase]
      exact toNext (e := e) step agv cpu rfl obs (toNext (e := e) stepq agw cpuq rfl obsq rest)
  · rw [ite_eq_right hcase] at cpu
    rw [cpu] at agv
    refine ⟨v, cpuAdvance s 8, bdv, agv, sys, advanceAt (i := 12) pc 8, rfl,
      fun _ _ => rfl, ?_, ?_⟩
    · rw [ite_eq_right hcase]; rfl
    · intro mf sf es rest
      rw [ite_eq_right hcase]
      exact toNext (e := e) step agv cpu rfl obs rest

private theorem chooseCurrent {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    {s : CPU} {u : SailMachine} (ag : StateAgrees e.canRead u s) (bd : ScalarBoard u)
    (code : Placed e.canRead e.base s.mem) (pc : s.pc = pcAt e 24) (sp : s.reg 2 = e.cpu.reg 2)
    (ha : admitted e m a) (he : Entry m a) (input : s.reg 11 = addr a.current) (mem : s.mem = m)
    (key : s.reg 5 = addr (u64At m a.query)) (num : s.reg 6 = addr (u64At m a.current)) :
    ∃ v t, ScalarBoard v ∧ StateAgrees e.canRead v t ∧ SystemRegistersAgree u v ∧
      t.pc = pcAt e 32 ∧ t.mem = s.mem ∧ (∀ r, r ≠ 7 → t.reg r = s.reg r) ∧
      t.reg 7 = (if hit m a a.current then addr (u64At m (a.current + 8)) else s.reg 7) ∧
      ∀ mf sf es, SailWalk e.canRead v t mf sf es →
        SailWalk e.canRead u s mf sf (atStep e a 24 ::
          ((if hit m a a.current then [atStep e a 28] else []) ++ es)) := by
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc, pcAt, pcNat code (by decide)]
    have := code.aligned
    omega
  obtain ⟨v,rt,bdv,agv,sys⟩ := retireBne u s ag bd 5 6 8 (by decide) even
  have step := step32 ag bd code 24 (by decide) (by decide) pc (br 5 6 8 .BNE)
    (by decide) (decode24 u bd) rt
  have obs : (⟨s.pc, s.reg 2, accesses s (br 5 6 8 .BNE), none⟩ : Event) = atStep e a 24 := by
    rw [pc, sp]; rfl
  have cpu : cpuStep s (br 5 6 8 .BNE) =
      if hit m a a.current then cpuAdvance s 4 else cpuAdvance s 8 := by
    change (if decide (s.reg 5 ≠ s.reg 6) then cpuAdvance s 8 else cpuAdvance s 4) = _
    rw [key, num]
    simp only [hit, decide_eq_true_eq, ne_eq, ite_not]
  by_cases hcase : hit m a a.current
  · rw [ite_eq_left hcase] at cpu
    rw [cpu] at agv
    let q := cpuAdvance s 4
    have pcq : q.pc = pcAt e 28 := advanceAt (i := 24) pc 4
    let t := cpuPut (cpuAdvance q 4) 7 (addr (u64At m (a.current + 8)))
    obtain ⟨w,rtq,bdw,agw,sysq,cpuq,access⟩ :=
      loadField ha (s := q) agv bdv 11 a.current 16 input mem he.currentFits he.currentAligned
        ha.2.2.2.1 (fun _ hq => Or.inr (Or.inl hq)) 7 8 (by decide) (by decide)
    change accesses q (readAt 7 11 8) = _ at access
    have stepq := step32 agv bdv code 28 (by decide) (by decide) pcq
      (readAt 7 11 8) (by decide) (decode28 v bdv) rtq
    have obsq : (⟨q.pc, q.reg 2, accesses q (readAt 7 11 8), none⟩ : Event) = atStep e a 28 := by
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
    · rw [ite_eq_right hcase]; rfl
    · intro mf sf es rest
      rw [ite_eq_right hcase]
      exact toNext (e := e) step agv cpu rfl obs rest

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
  have input : s0.reg 10 = addr a.query := h.argRegs 0 (by simp [argsList])
  have cur : s0.reg 11 = addr a.current := h.argRegs 1 (by simp [argsList])
  have back : s0.reg 12 = addr a.backfill := h.argRegs 2 (by simp [argsList])
  have output : s0.reg 13 = addr a.out := h.argRegs 3 (by simp [argsList])
  have mem0 : s0.mem = m := funext h.memory
  let val := pick m a
  let sA := cpuPut (cpuAdvance s0 4) 5 (addr (u64At m a.query))
  obtain ⟨mA,rtA,bdA,agA,sysA,cpuA,accessA⟩ :=
    loadField ha (s := s0) ag0 bd0 10 a.query 8 input mem0 he.queryFits he.queryAligned
      ha.2.2.1 (fun _ hq => Or.inl hq) 5 0 (by decide) (by decide)
  change StateAgrees e.canRead mA sA at agA
  change cpuStep s0 (loadRoom 0) = sA at cpuA
  change accesses s0 (loadRoom 0) = _ at accessA
  have stepA := step32 ag0 bd0 code 0 (by decide) (by decide) pc0 (loadRoom 0)
    (by decide) (decode0 m0 bd0) rtA
  have pcA : sA.pc = pcAt e 4 := advanceAt (s := s0) (i := 0) pc0 4
  have spA : sA.reg 2 = e.cpu.reg 2 := (putOther s0 4 5 2 _ (by decide)).trans rfl
  have obsA : (⟨s0.pc, s0.reg 2, accesses s0 (loadRoom 0), none⟩ : Event) = atStep e a 0 := by
    rw [pc0, accessA]; rfl
  have backA : sA.reg 12 = addr a.backfill := (putOther s0 4 5 12 _ (by decide)).trans back
  let sB := cpuPut (cpuAdvance sA 4) 6 (addr (u64At m a.backfill))
  obtain ⟨mB,rtB,bdB,agB,sysB,cpuB,accessB⟩ :=
    loadField ha (s := sA) agA bdA 12 a.backfill 16 backA mem0 he.backfillFits he.backfillAligned
      ha.2.2.2.2.1 (fun _ hq => Or.inr (Or.inr hq)) 6 0 (by decide) (by decide)
  change StateAgrees e.canRead mB sB at agB
  change cpuStep sA (readAt 6 12 0) = sB at cpuB
  change accesses sA (readAt 6 12 0) = _ at accessB
  have stepB := step32 agA bdA code 4 (by decide) (by decide) pcA (readAt 6 12 0)
    (by decide) (decode4 mA bdA) rtB
  have pcB : sB.pc = pcAt e 8 := advanceAt (s := sA) (i := 4) pcA 4
  have spB : sB.reg 2 = e.cpu.reg 2 := (putOther sA 4 6 2 _ (by decide)).trans spA
  have obsB : (⟨sA.pc, sA.reg 2, accesses sA (readAt 6 12 0), none⟩ : Event) = atStep e a 4 := by
    rw [pcA, spA, accessB]; rfl
  let sC := cpuPut (cpuAdvance sB 4) 7 0
  obtain ⟨mC,rtC,bdC,agC,sysC⟩ := retireAddi mB sB agB bdB 7 0 0
  have cpuC : cpuStep sB (addi 7 0 0) = sC := rfl
  rw [cpuC] at agC
  have stepC := step32 agB bdB code 8 (by decide) (by decide) pcB (addi 7 0 0)
    (by decide) (decode8 mB bdB) rtC
  have pcC : sC.pc = pcAt e 12 := advanceAt (s := sB) (i := 8) pcB 4
  have spC : sC.reg 2 = e.cpu.reg 2 := (putOther sB 4 7 2 _ (by decide)).trans spB
  have obsC : (⟨sB.pc, sB.reg 2, accesses sB (addi 7 0 0), none⟩ : Event) = atStep e a 8 := by
    rw [pcB,spB]; rfl
  have keyC : sC.reg 5 = addr (u64At m a.query) := by
    simp (config := {decide := true}) only [sC,sB,sA,putOther,putSelf]
  have numC : sC.reg 6 = addr (u64At m a.backfill) := by
    simp (config := {decide := true}) only [sC,sB,putOther,putSelf]
  have backC : sC.reg 12 = addr a.backfill := by
    simp (config := {decide := true}) only [sC,sB,putOther,backA]
  have curC : sC.reg 11 = addr a.current := by
    simp (config := {decide := true}) only [sC,sB,sA,putOther,cur]
  obtain ⟨mG,sG,bdG,agG,sysG,pcG,memG,savedG,lenG,first⟩ :=
    chooseBackfill agC bdC code pcC spC ha he backC mem0 keyC numC
  have memG0 : sG.mem = m := memG.trans mem0
  have codeG : Placed e.canRead e.base sG.mem := by rw [memG]; exact code
  have curG := (savedG 11 (by decide)).trans curC
  have spG := (savedG 2 (by decide)).trans spC
  let sH := cpuPut (cpuAdvance sG 4) 6 (addr (u64At m a.current))
  obtain ⟨mH,rtH,bdH,agH,sysH,cpuH,accessH⟩ :=
    loadField ha (s := sG) agG bdG 11 a.current 16 curG memG0 he.currentFits he.currentAligned
      ha.2.2.2.1 (fun _ hq => Or.inr (Or.inl hq)) 6 0 (by decide) (by decide)
  change StateAgrees e.canRead mH sH at agH
  change cpuStep sG (readAt 6 11 0) = sH at cpuH
  change accesses sG (readAt 6 11 0) = _ at accessH
  have stepH := step32 agG bdG codeG 20 (by decide) (by decide) pcG (readAt 6 11 0)
    (by decide) (decode20 mG bdG) rtH
  have pcH : sH.pc = pcAt e 24 := advanceAt (s := sG) (i := 20) pcG 4
  have spH : sH.reg 2 = e.cpu.reg 2 := (putOther sG 4 6 2 _ (by decide)).trans spG
  have obsH : (⟨sG.pc, sG.reg 2, accesses sG (readAt 6 11 0), none⟩ : Event) = atStep e a 20 := by
    rw [pcG, spG, accessH]; rfl
  have curH : sH.reg 11 = addr a.current := (putOther sG 4 6 11 _ (by decide)).trans curG
  have keyH : sH.reg 5 = addr (u64At m a.query) :=
    (putOther sG 4 6 5 _ (by decide)).trans ((savedG 5 (by decide)).trans keyC)
  have numH : sH.reg 6 = addr (u64At m a.current) := putSelf sG 4 6 _ (by decide)
  obtain ⟨mL,sL,bdL,agL,sysL,pcL,memL,savedL,lenL,branch⟩ :=
    chooseCurrent agH bdH codeG pcH spH ha he curH memG0 keyH numH
  have len : sL.reg 7 = val := by
    rw [lenL, show sH.reg 7 = sG.reg 7 from putOther sG 4 6 7 _ (by decide), lenG,
      show sC.reg 7 = 0 from putSelf sB 4 7 _ (by decide)]
    <;> rfl
  have keep (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : sL.reg r = e.cpu.reg r := by
    rw [savedL r hr.2.2.2.1]
    unfold sH
    rw [putOther _ _ _ _ _ hr.2.2.1, savedG r hr.2.2.2.1]
    simp only [sC,sB,sA,s0, putOther _ _ _ _ _ hr.2.1, putOther _ _ _ _ _ hr.2.2.1, putOther _ _ _ _ _ hr.2.2.2.1]
  have outL := (keep 13 (by decide)).trans output
  have spL := keep 2 (by decide)
  have memLast : sL.mem = e.cpu.mem := memL.trans memG
  let post := store64Mem e.cpu.mem (addr a.out) val
  let s1 := { cpuAdvance sL 4 with mem := post }
  let s2 := cpuPut (cpuAdvance s1 2) 10 0
  have frame (q) (hq : ¬(spec k).writable m a q) : post q = e.cpu.mem q :=
    store64Mem_outside _ _ _ he.outFits _ hq
  have updated := keepCode ha code frame
  have align : (sL.reg 13).toNat % 8 = 0 := by
    rw [outL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outOk]
    exact he.outAligned
  obtain ⟨m1,rt0,bd1,ag1,sys0⟩ := retireWrite mL sL agL bdL (outL.symm ▸ ha.2.2.2.2.2) align
  have step0 := step32 agL bdL (show Placed e.canRead e.base sL.mem by rw [memLast]; exact code) 32 (by decide) (by decide) pcL
    publish (by decide) (decode32 mL bdL) rt0
  have ptr : sL.reg 13 + (0#12).signExtend 64 = addr a.out := (BitVec.add_zero _).trans outL
  have cpu0 : cpuStep sL publish = s1 := by
    change { cpuAdvance sL 4 with mem := store64Mem sL.mem (sL.reg 13 + (0#12).signExtend 64) (sL.reg 7) } = _
    rw [ptr, len, memLast]
    <;> rfl
  rw [cpu0] at ag1
  have pc1 : s1.pc = pcAt e 36 := advanceAt (s := sL) (i := 32) pcL 4
  obtain ⟨m2,rt1,bd2,ag2,sys1⟩ := retireStatus m1 s1 ag1 bd1 0 (by decide)
  have step1 := step16 ag1 bd1 updated 36 (by decide) (by decide) pc1 (by decide)
    (cStatus 0) (by decide) (decodeStatus m1 bd1) rt1
  have cpu1 : cpuStep s1 (cStatus 0) = s2 := rfl
  change StateAgrees e.canRead m2 (cpuStep s1 (cStatus 0)) at ag2
  rw [cpu1] at ag2
  have pc2 : s2.pc = pcAt e 38 := advanceAt (s := s1) (i := 36) pc1 2
  have saved (r : Reg) (hr : r ≠ 10 ∧ r ≠ 5 ∧ r ≠ 6 ∧ r ≠ 7 ∧ r ≠ 17) : s2.reg r = e.cpu.reg r :=
    (putOther s1 2 10 r 0 hr.1).trans (keep r hr)
  have even : (s2.reg 1).toNat % 2 = 0 := by rw [saved 1 (by decide)]; exact h.raEven
  obtain ⟨mf,rt2,_,ag3,sys2⟩ := retireReturn m2 s2 ag2 bd2 even
  have step2 := step16 ag2 bd2 updated 38 (by decide) (by decide) pc2 (by decide)
    returnInst (by decide) (decodeRet m2 bd2) rt2
  let final : Final := ⟨mf, cpuStep s2 returnInst⟩
  have obs0 : (⟨sL.pc, sL.reg 2, accesses sL publish, none⟩ : Event) = atStep e a 32 :=
    Event.mk.injEq .. |>.mpr ⟨pcL, spL, congrArg (fun p => [DataAccess.mk true p 8]) ptr, rfl⟩
  have obs1 : (⟨s1.pc, s1.reg 2, accesses s1 (cStatus 0), none⟩ : Event) = atStep e a 36 := by
    rw [pc1, show s1.reg 2 = e.cpu.reg 2 from spL]; rfl
  have obs2 : (⟨s2.pc, s2.reg 2, accesses s2 returnInst, none⟩ : Event) = atStep e a 38 := by
    rw [pc2, saved 2 (by decide)]; rfl
  have last : SailWalk e.canRead m2 s2 mf final.cpu [atStep e a 38] := by
    rw [← obs2]
    exact .last rfl step2 rfl ag3
  have tail := toNext (e := e) step0 ag1 cpu0 rfl obs0
    (toNext (e := e) step1 ag2 cpu1 rfl obs1 last)
  have chosen := branch _ _ _ tail
  have measured := toNext (e := e) stepH agH cpuH rfl obsH chosen
  have after := first _ _ _ measured
  have walk := toNext (e := e) stepA agA cpuA rfl obsA
    (toNext (e := e) stepB agB cpuB rfl obsB
    (toNext (e := e) stepC agC cpuC rfl obsC after))
  have hw : SailWalk e.canRead e.sail e.cpu mf final.cpu (footprint e m a) := by
    simp only [footprint, tailEvents, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    exact walk
  have sys := sysA.trans (sysB.trans (sysC.trans (sysG.trans (sysH.trans
    (sysL.trans (sys0.trans (sys1.trans sys2)))))))
  refine ⟨⟨final, hw, ⟨⟨?_, ?_⟩, sys⟩, result_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · change s2.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [evenMask _ even, saved 1 (by decide)]
  · intro r hr
    apply saved
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact avoid ⟨i,hi⟩
  · have hz : final.cpu.reg 10 = 0 := putSelf s1 2 10 0 (by decide)
    rw [hz]; rfl
  · have hv : val.toNat = room m a := pick_nat m a
    rw [← hv]
    exact ⟨val.isLt, u64At_store64Mem _ _ _ he.outFits⟩
  · intro q hq
    exact (frame q hq).trans (h.memory q)

end Lantern.Proofs.RISCV64.NodeSegmentEnd
