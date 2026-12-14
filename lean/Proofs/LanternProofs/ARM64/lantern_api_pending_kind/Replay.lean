import LanternProofs.ARM64.lantern_api_pending_kind.Execution

namespace Lantern.Proofs.ARM64.lantern_api_pending_kind

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_api_pending_kind
open Lantern.Reference Lantern.Reference.ApiPendingKind
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_pending (r movz loadAt put putMem moveZero readStep iRet retStep event)

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev Memory := Lantern.Reference.Memory

def Prefix (e : Env) (s : State) (tr : List Event) : Prop :=
  ∀ f tail, DWalk e.prog e.mkEvent 0 s f tail → DWalk e.prog e.mkEvent 0 e.state f (tr ++ tail)

structure Point (e : Env) (i : Nat) (tr : List Event) where
  state : State
  walked : Prefix e state tr
  pc : state.pc = e.base + addr (4 * i)
  sp : state.sp = e.state.sp
  running : state.status = .Running
  mem : state.mem = e.state.mem
  saved : ∀ k, 18 ≤ k → k ≤ 30 → value state k = value e.state k
  fp : floating state = floating e.state
  out : value state 1 = value e.state 1

def enter (ha : admitted e m a) : Point e 0 [] :=
  ⟨e.state, fun _ _ h => h, by rw [ha.2.pc, ha.1.offset], rfl, ha.2.running, rfl,
    fun _ _ _ => rfl, rfl, rfl⟩

theorem Point.reindex_state (p : Point e i tr) (h : i = j) :
    (h ▸ p : Point e j tr).state = p.state := by cases h; rfl

theorem pcNext {e : Env} {a : State} (h : a.pc = e.base + addr (4 * i)) :
    a.pc + 4 = e.base + addr (4 * (i + 1)) := by
  change a.pc + addr 4 = _
  rw [h, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem traceStep (hm : Match e preset) (i : Fin words0.size)
    (hload : e.prog.CodeLoaded s.mem) (hp : s.pc = e.base + addr (4 * i.val))
    (hsp : s.sp = e.state.sp) (hr : s.status = .Running)
    (hi : instructions[i.val]! = ins) (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins s = data) (nt : (event ins s).target = none)
    (eval : e.prog.evalInst ins s = t) (walk : Prefix e s tr) :
    Prefix e t (tr ++ [observe e i.val data]) := by
  intro f tail rest
  have hf := fetch hm hload i hp
  rw [hi] at hf
  have one : DWalk e.prog e.mkEvent 0 s f (e.mkEvent ins s :: tail) := by
    apply dwalk_flat_step hr hf nr nc
    rwa [eval]
  have hobs : e.mkEvent ins s = observe e i.val data := by
    rw [hm.event]
    change Event.mk s.pc s.sp (dataAccesses ins s) (event ins s).target = _
    rw [hp, hsp, access, nt]
    rfl
  rw [hobs] at one
  simpa only [List.append_assoc, List.singleton_append] using walk f _ one

theorem Point.step (p : Point e i tr) (ha : admitted e m a)
    (fit : i < words0.size) (hi : instructions[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = data) (nt : (event ins p.state).target = none)
    (eval : e.prog.evalInst ins p.state = t) :
    Prefix e t (tr ++ [observe e i data]) := by
  exact traceStep ha.1 ⟨i, fit⟩ (p.mem ▸ ha.2.loaded) p.pc p.sp p.running
    hi nr nc access nt eval p.walked

theorem putDiff (s : State) (d k : Nat) (v : BitVec 64) (hd : d < 32) (hk : k < 32) (h : d ≠ k) :
    value (put s d v) k = value s k := by
  apply writeReg64_readReg64_diff
  intro eq
  have q := congrArg BitVec.toNat eq
  change k % 32 = d % 32 at q
  rw [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hk] at q
  exact h q.symm

theorem putSame (s : State) (d : Nat) (v : BitVec 64) (hd : d < 31) :
    value (put s d v) d = v :=
  writeReg64_readReg64_same s (BitVec.ofNat 5 d) (by
    intro h
    have q := congrArg BitVec.toNat h
    change d % 32 = 31 at q
    omega) v

def putPoint (p : Point e i tr) (ha : admitted e m a)
    (fit : i < words0.size) (hi : instructions[i]! = ins)
    (nr : isReturn ins = false) (nc : isCall ins = false)
    (access : dataAccesses ins p.state = data) (nt : (event ins p.state).target = none)
    (eval : e.prog.evalInst ins p.state = put p.state d v) (hd : d < 18) (ho : d ≠ 1) :
    Point e (i + 1) (tr ++ [observe e i data]) :=
  ⟨_, p.step ha fit hi nr nc access nt eval, pcNext p.pc, p.sp, p.running, p.mem,
    fun k lo hi => (putDiff _ _ _ _ (by omega) (by omega) (by omega)).trans (p.saved k lo hi),
    p.fp, (putDiff _ _ _ _ (by omega) (by decide) ho).trans p.out⟩

def comparePoint (p : Point e i tr) (ha : admitted e m a)
    (fit : i < words0.size) (v : BitVec 12) (hi : instructions[i]! = cmp v) :
    Point e (i + 1) (tr ++ [observe e i []]) :=
  ⟨cmpState p.state v, p.step ha fit hi rfl rfl rfl rfl (compareStep _ _ _), pcNext p.pc,
    p.sp, p.running, p.mem, p.saved, p.fp, p.out⟩

theorem cmpHolds (p : Point e i tr) (ha : admitted e m a)
    (fit : i < words0.size) (v : BitVec 12) (hi : instructions[i]! = cmp v)
    (cc : CondCode) (hval : value p.state 2 = addr (operation k)) :
    ConditionHolds cc (comparePoint p ha fit v hi).state.pstate =
      ConditionHolds cc (evalAddSub .W64 .SUBS (addr (operation k)) (v.zeroExtend 64) none).2.get! := by
  change ConditionHolds cc (evalAddSub .W64 .SUBS (value p.state 2) (v.zeroExtend 64) none).2.get! = _
  rw [hval]

def branchPoint (p : Point e i tr) (ha : admitted e m a)
    (fit : i < words0.size) (cc : CondCode) (d : BitVec 64)
    (hi : instructions[i]! = .bCond cc d) (hd : 4 * i ≤ 32)
    (disp : d = addr (32 - 4 * i)) (branch : ConditionHolds cc p.state.pstate = b) :
    Point e (if b then 8 else i + 1) (tr ++ [observe e i []]) := by
  let t := p.state.setPC (e.base + addr (4 * (if b then 8 else i + 1)))
  have hyes : p.state.pc + d = e.base + addr 32 := by
    rw [p.pc, disp, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hd]
  have hstep : e.prog.evalInst (.bCond cc d) p.state = t := by
    rw [branchStep, branch, hyes, pcNext p.pc]
    cases b <;> rfl
  exact ⟨t, p.step ha fit hi rfl rfl rfl rfl hstep, rfl, p.sp, p.running, p.mem, p.saved, p.fp, p.out⟩

private theorem storedCode (ha : admitted e m a) (he : Entry m a) (v : BitVec 64) :
    e.prog.CodeLoaded (e.state.mem.write64 (addr a.out) v) := by
  have original := ha.2.loaded
  unfold Program.CodeLoaded at original ⊢
  obtain ⟨hal, hfit, hbytes⟩ := original
  refine ⟨hal, hfit, fun j hj => ?_⟩
  let p := e.prog.base + addr j
  have hlen : e.prog.code.length = 44 := by
    rw [ha.1.program, program, ofWords_code_length, Array.length_toList, wordsSize]
  have hb : e.prog.base = e.base := by rw [ha.1.program]; rfl
  have hbounds : e.base.toNat + 44 ≤ 2 ^ 64 := by simpa only [ha.1.size] using ha.2.placed
  have hj' : j < 44 := by rwa [hlen] at hj
  have hpc : p.toNat = e.base.toNat + j := by
    change (e.prog.base + addr j).toNat = _
    rw [hb, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have inImage : image e p := by unfold image Within; rw [hpc, ha.1.size]; omega
  have outside : ¬Within a.out 8 p := fun h => ha.2.dataApart p h inImage
  obtain ⟨rd, perm, lazy⟩ := hbytes j hj
  exact ⟨(read8_write64_outside e.state.mem a.out he.outFits v p outside).trans rd,
    (perm_write64 e.state.mem (addr a.out) p v).trans perm,
    isLazyFree_write64_false e.state.mem (addr a.out) p v lazy⟩

structure Replay (e : Env) (a : Args) (k : Kind) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (events e a k)
  memory : final.mem = e.state.mem.write64 (addr a.out) (addr k.number)
  status : value final 0 = 0
  abi : Returned e final ∧ floating final = floating e.state
  running : final.status = .Running

private theorem finish (ha : admitted e m a) (he : Entry m a)
    (p : Point e 8 tr) (k : Kind) (hval : value p.state 0 = addr k.number)
    (htrace : events e a k = tr ++ [eventAt e a 8, eventAt e a 9, eventAt e a 10]) :
    Nonempty (Replay e a k) := by
  have hout : value p.state 1 = addr a.out := p.out.trans (ha.2.argRegs 1 (by simp [argsList]))
  have hperm : p.state.mem.canWrite (value p.state 1) 8 = true := by
    rw [hout, p.mem]
    exact canWrite8_of_canWrite1 _ _ (fun _ hj => (ha.2.writePerm _ (inWord he.outFits hj)).2)
  let w := putMem p.state (e.state.mem.write64 (addr a.out) (addr k.number))
  have st : e.prog.evalInst store p.state = w := by
    rw [storeStep _ _ hperm, hout, hval, p.mem]
  have access : dataAccesses store p.state = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (value p.state 1 + 0) 8] = _
    simp [hout]
  have pw := p.step ha (by decide) (show instructions[8]! = store by rfl) rfl rfl access rfl st
  have loaded : e.prog.CodeLoaded w.mem := storedCode ha he _
  have pcw : w.pc = e.base + addr 36 := pcNext p.pc
  let z := put w 0 0
  have pcz : z.pc = e.base + addr 40 := pcNext (i := 9) pcw
  have pz := traceStep (s := w) (t := z) (ins := movz 0 0) (data := [])
    (tr := tr ++ [eventAt e a 8]) ha.1 ⟨9, by decide⟩
    loaded pcw p.sp p.running (show instructions[9]! = movz 0 0 by rfl)
    rfl rfl (show dataAccesses (movz 0 0) w = [] by rfl) rfl (moveZero e.prog w 0 0) pw
  have hf : e.prog.fetchMem z.mem z.pc = some iRet :=
    fetch ha.1 (s := z) loaded ⟨10, by decide⟩ pcz
  let f := z.setPC (value z 30)
  have hz : z.status = .Running := p.running
  have ret : e.prog.evalInst iRet z = f := retStep _ _
  have hfRun : (e.prog.evalInst iRet z).status = .Running := by
    rw [ret]
    exact hz
  have last := DWalk.last (mkEv := e.mkEvent) hz hf rfl hfRun
  rw [ret] at last
  have ev : e.mkEvent iRet z = eventAt e a 10 := by
    rw [ha.1.event]
    change Event.mk z.pc z.sp [] none = _
    rw [pcz, show z.sp = e.state.sp from p.sp]
    rfl
  rw [ev] at last
  have zero : value f 0 = 0 := putSame w 0 0 (by decide)
  refine ⟨⟨f, ?_, rfl, zero, ?_, p.running⟩⟩
  · rw [htrace]
    have walked := pz f _ last
    change DWalk e.prog e.mkEvent 0 e.state f
      ((tr ++ [eventAt e a 8]) ++ [eventAt e a 9] ++ [eventAt e a 10]) at walked
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using walked
  · have keep (j : Nat) (lo : 18 ≤ j) (hi : j ≤ 30) : value z j = value e.state j :=
      (putDiff _ _ _ _ (by decide) (by omega) (by omega)).trans (p.saved j lo hi)
    exact ⟨⟨keep 30 (by decide) (by decide), p.sp, fun j lo hi => keep j (by omega) (by omega),
      keep 18 (by decide) (by decide)⟩, p.fp⟩

theorem replay (ha : admitted e m a) (he : Entry m a) (k : Kind)
    (hop : u64At m a.op = operation k) : Nonempty (Replay e a k) := by
  let p := enter ha
  have arg : value p.state 0 = addr a.op := ha.2.argRegs 0 (by simp [argsList])
  have hperm : p.state.mem.canRead (value p.state 0 + 0#64) 8 = true := by
    rw [arg, BitVec.add_zero, p.mem]
    exact canRead8_of_canRead1 _ _ (fun _ hj => ha.2.readPerm _ (inWord he.opFits hj))
  have hval : p.state.mem.read64 (value p.state 0 + 0#64) = addr (operation k) := by
    rw [arg, BitVec.add_zero, p.mem]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ _ ha.2.memory, hop]
    cases k <;> rfl
  have access : dataAccesses loadOp p.state = [⟨false, addr a.op, 8⟩] := by
    change [DataAccess.mk false (value p.state 0 + 0#64) 8] = _
    simp [arg]
  have ld := readStep e.prog p.state 0 2 0 hperm
  change e.prog.evalInst loadOp p.state = put p.state 2
    (p.state.mem.read64 (value p.state 0 + 0#64)) at ld
  rw [hval] at ld
  let p1 := putPoint (d := 2) p ha (by decide) (show instructions[0]! = loadOp by rfl) rfl rfl
    access rfl ld (by decide) (by decide)
  let p2 := putPoint (d := 0) (data := []) p1 ha (by decide) (show instructions[1]! = movz 0 2 by rfl)
    rfl rfl rfl rfl (moveZero e.prog p1.state 0 2) (by decide) (by decide)
  have v2 : value p2.state 2 = addr (operation k) :=
    (putDiff _ 0 2 _ (by decide) (by decide) (by decide)).trans (putSame p.state 2 _ (by decide))
  let p3 := comparePoint p2 ha (by decide) 14 rfl
  have eq : ConditionHolds .EQ p3.state.pstate = (k == .consolidations) :=
    (cmpHolds p2 ha (by decide) 14 rfl .EQ v2).trans (by cases k <;> rfl)
  let b := branchPoint (b := k == .consolidations) p3 ha (by decide) .EQ 20 rfl (by decide) rfl eq
  by_cases hk : k = .consolidations
  · subst k
    exact finish ha he b .consolidations (putSame p1.state 0 2 (by decide)) rfl
  have hf : (if k == .consolidations then 8 else 3 + 1) = 4 := by simp [hk]
  let p4 : Point e 4 _ := hf ▸ b
  have v4 : value p4.state 2 = addr (operation k) := by
    change value (hf ▸ b : Point e 4 _).state 2 = _
    rw [Point.reindex_state]
    exact v2
  let p5 := putPoint (d := 0) (data := []) p4 ha (by decide) (show instructions[4]! = adjust 75 by rfl)
    rfl rfl rfl rfl (adjustStep e.prog p4.state 75) (by decide) (by decide)
  have v5 : value p5.state 2 = addr (operation k) :=
    (putDiff _ 0 2 _ (by decide) (by decide) (by decide)).trans v4
  let p6 := comparePoint p5 ha (by decide) 78 rfl
  let builder := k == .builderPayments || k == .builderWithdrawals
  have hs : ConditionHolds .CS p6.state.pstate = builder :=
    (cmpHolds p5 ha (by decide) 78 rfl .CS v5).trans (by cases k <;> rfl)
  let c := branchPoint (b := builder) p6 ha (by decide) .CS 8 rfl (by decide) rfl hs
  cases hb : builder with
  | true =>
    have yes : (if builder then 8 else 6 + 1) = 8 := by simp [hb]
    let dst : Point e 8 _ := yes ▸ c
    have v : value dst.state 0 = addr k.number := by
      change value (yes ▸ c : Point e 8 _).state 0 = _
      rw [Point.reindex_state]
      have hx : (evalAddSub .W64 .SUB (value p4.state 2) ((75#12).zeroExtend 64) none).1 = addr k.number := by
        rw [v4]
        cases k <;> first | rfl | (simp [builder] at hb)
      exact (putSame p4.state 0 _ (by decide)).trans hx
    exact finish ha he dst k v (by cases k <;> first | rfl | (simp [builder] at hb))
  | false =>
    have no : (if builder then 8 else 6 + 1) = 7 := by simp [hb]
    let p7 : Point e 7 _ := no ▸ c
    have v7 : value p7.state 2 = addr (operation k) := by
      change value (no ▸ c : Point e 7 _).state 2 = _
      rw [Point.reindex_state]
      exact v5
    let dst := putPoint (d := 0) (data := []) p7 ha (by decide)
      (show instructions[7]! = adjust 15 by rfl)
      rfl rfl rfl rfl (adjustStep e.prog p7.state 15) (by decide) (by decide)
    have hx : (evalAddSub .W64 .SUB (value p7.state 2) ((15#12).zeroExtend 64) none).1 = addr k.number := by
      rw [v7]
      cases k <;> first | rfl | contradiction | (simp [builder] at hb)
    exact finish ha he dst k ((putSame p7.state 0 _ (by decide)).trans hx)
      (by cases k <;> first | rfl | contradiction | (simp [builder] at hb))

end Lantern.Proofs.ARM64.lantern_api_pending_kind
