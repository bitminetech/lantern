import LanternProofs.ARM64.lantern_seen_floors.Execution

namespace Lantern.Proofs.ARM64.lantern_seen_floors

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev kept (k : Nat) : Prop := k ≤ 1 ∨ (18 ≤ k ∧ k ≤ 30)

structure CoreFrame (entry s : State) : Prop where
  memory : s.mem = entry.mem
  stack : s.sp = entry.sp
  running : s.status = entry.status
  float : floatingState s = floatingState entry
  regs : ∀ k, kept k → get s k = get entry k

@[simp] theorem getPutSame (s : State) (k : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ 31#5) : get (put s k v) k = v :=
  writeReg64_readReg64_same _ _ h _

@[simp] theorem getPutOther (s : State) (k l : Nat) (v : Word)
    (h : BitVec.ofNat 5 k ≠ BitVec.ofNat 5 l) : get (put s l v) k = get s k :=
  writeReg64_readReg64_diff _ _ _ _ h

@[simp] theorem getNext (s : State) (k : Nat) : get s.advancePC k = get s k := by
  unfold get r State.advancePC
  rfl
@[simp] theorem getPc (s : State) (k : Nat) (pc : Word) : get (s.setPC pc) k = get s k := by
  unfold get r State.setPC
  rfl
@[simp] theorem getFlags (s : State) (k : Nat) (ps : PState) :
    get (s.setPState ps) k = get s k := by
  unfold get r State.setPState
  rfl

namespace CoreFrame

theorem refl (s : State) : CoreFrame s s :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem put {entry s : State} (h : CoreFrame entry s) {d : Nat} (hd : 2 ≤ d ∧ d < 18) (value : Word) :
    CoreFrame entry (lantern_seen_floors.put s d value) := by
  refine ⟨h.memory, h.stack, h.running, h.float, ?_⟩
  intro k saved
  rw [getPutOther, h.regs _ saved]
  intro equal
  have x := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_ofNat] at x
  rw [Nat.mod_eq_of_lt (by unfold kept at saved; omega),
    Nat.mod_eq_of_lt (by omega)] at x
  unfold kept at saved
  omega

theorem next {entry s : State} (h : CoreFrame entry s) : CoreFrame entry s.advancePC :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

theorem flags {entry s : State} (h : CoreFrame entry s) (p : PState) :
    CoreFrame entry (s.setPState p) :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

theorem jump {entry s : State} (h : CoreFrame entry s) (pc : Word) :
    CoreFrame entry (s.setPC pc) :=
  ⟨h.memory, h.stack, h.running, h.float, h.regs⟩

end CoreFrame

def pcAt (e : Env) (i : Nat) : Word := e.base + addr (4 * i)

def quietEvent (e : Env) (i : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [], none⟩

def Fragment (e : Env) (s t : State) (log : List Event) : Prop :=
  ∀ f tail, DWalk e.prog e.mkEvent 0 t f tail → DWalk e.prog e.mkEvent 0 s f (log ++ tail)

theorem fragmentEmpty (e : Env) (s : State) : Fragment e s s [] :=
  fun _ _ suffix => suffix

theorem fragmentAppend {e : Env} {s t u : State} {a b : List Event}
    (pre : Fragment e s t a) (post : Fragment e t u b) : Fragment e s u (a ++ b) := by
  intro f tail rest
  simpa only [List.append_assoc] using pre _ _ (post _ _ rest)

theorem fragmentStep {e : Env} {s t : State} {i : Fin 37} {ev : Event}
    {p : Preset} (hm : Match e p) (loaded : e.prog.CodeLoaded s.mem) (running : s.status = .Running)
    (pc : s.pc = pcAt e i.val) (ret : isReturn (instrs p)[i.val]! = false)
    (call : isCall (instrs p)[i.val]! = false)
    (sem : eval p e.prog i.val s = t) (observe : event (instrs p)[i.val]! s = ev) :
    Fragment e s t [ev] := by
  intro f tail rest
  have one := dwalk_flat_step (prog := e.prog) (mkEv := e.mkEvent) (t := f) (evs := tail)
    running (fetch hm loaded pc) ret call
  change e.prog.evalInst (instrs p)[i.val]! s = t at sem
  rw [sem] at one
  have recording : e.mkEvent (instrs p)[i.val]! s = ev := by rw [hm.event, observe]
  rw [recording] at one
  exact one rest

theorem quietStep {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State} {i : Fin 37}
    (ha : admitted e m a) (frame : CoreFrame e.state s) (pc : s.pc = pcAt e i.val)
    (ret : isReturn (instrs a.preset)[i.val]! = false) (call : isCall (instrs a.preset)[i.val]! = false)
    (sem : eval a.preset e.prog i.val s = t)
    (obs : (event (instrs a.preset)[i.val]! s).accesses = [] ∧ (event (instrs a.preset)[i.val]! s).target = none) :
    Fragment e s t [quietEvent e i.val] := by
  apply fragmentStep ha.1 (frame.memory.symm ▸ ha.2.loaded)
    (frame.running.trans ha.2.running) pc ret call sem
  exact Event.mk.injEq .. |>.mpr ⟨pc, frame.stack, obs⟩

theorem advancePcAt {e : Env} {i : Nat} {s : State} (pc : s.pc = pcAt e i) :
    s.advancePC.pc = pcAt e (i + 1) := by
  simp only [State.advancePC, pc, pcAt, Nat.mul_add]
  change e.base + addr (4 * i) + addr 4 = e.base + addr (4 * i + 4)
  rw [show addr (4 * i + 4) = addr (4 * i) + addr 4 from BitVec.ofNat_add .., BitVec.add_assoc]

theorem pcForward {e : Env} {i j : Nat} {s : State}
    (hpc : s.pc = pcAt e i) (off : Word)
    (distance : addr (4*i) + off = addr (4*j)) :
    (s.setPC (s.pc + off)).pc = pcAt e j := by
  simp only [State.setPC, hpc, pcAt, BitVec.add_assoc, distance]

def loopRegisters (s : State) : Registers := ⟨get s 9, get s 11, get s 14⟩
def roundRows (d : Word) (regs : Registers) : List Nat :=
  [9, 10, 11, 12, 13, 14, 15] ++ (if trial regs < d then [] else [16, 17]) ++ [18, 19]

def roundEvents (e : Env) (d : Word) (regs : Registers) : List Event :=
  (roundRows d regs).map (quietEvent e)

def allRounds (e : Env) (d : Word) (regs : Registers) : Nat → List Event
  | 0 => []
  | left + 1 => roundEvents e d regs ++ allRounds e d (round d regs) left

theorem roundEventsBound (e : Env) (d : Word) (regs : Registers) :
    (roundEvents e d regs).length ≤ 12 := by unfold roundEvents roundRows; rw [List.length_map]; split <;> decide

theorem allRoundsBound (e : Env) (d : Word) (regs : Registers) (left : Nat) :
    (allRounds e d regs left).length ≤ 12 * left := by
  induction left generalizing regs with
  | zero => simp [allRounds]
  | succ k ih =>
    have prior := ih (round d regs)
    have now := roundEventsBound e d regs
    simp only [allRounds, List.length_append, Nat.mul_succ]
    omega

structure At (e : Env) (s : State) (idx : Nat) : Prop where
  frame : CoreFrame e.state s
  pc : s.pc = pcAt e idx

namespace At

theorem next {e : Env} {s : State} {i : Nat} (a : At e s i) : At e s.advancePC (i+1) :=
  ⟨a.frame.next, advancePcAt a.pc⟩

theorem write {e : Env} {s : State} {i d : Nat} (a : At e s i) (hd : 2 ≤ d ∧ d < 18) (v : Word) :
    At e (put s d v) i := ⟨a.frame.put hd v, a.pc⟩

theorem flags {e : Env} {s : State} {i : Nat} (a : At e s i) (ps : PState) :
    At e (s.setPState ps) i := ⟨a.frame.flags ps, a.pc⟩

theorem forward {e : Env} {s : State} {i j : Nat} (a : At e s i) (d : Word)
    (delta : addr (4*i) + d = addr (4*j)) :
    At e (s.setPC (s.pc + d)) j := ⟨a.frame.jump _, pcForward a.pc d delta⟩

end At

private theorem advanceCounter {e : Env} {m : Lantern.Reference.Memory} {a : Args}
    (ha : admitted e m a) {s : State} (pos : At e s 18) {left : Nat}
    (positive : 0 < left) (range : left ≤ 64) (counter : get s 12 = addr left) :
    ∃ t : State, At e t (if left = 1 then 20 else 9) ∧
      loopRegisters t = loopRegisters s ∧ get t 10 = get s 10 ∧ get t 12 = addr (left - 1) ∧
      Fragment e s t [quietEvent e 18, quietEvent e 19] := by
  let flags := (AddWithCarry64 (get s 12) (~~~1) true).2
  let mid := ((put s 12 (get s 12 - 1)).setPState flags).advancePC
  have pmid : At e mid 19 := ((pos.write (d := 12) (by decide) _).flags _).next
  have pcounter : (get s 12 - 1) = addr (left - 1) := by
    rw [counter]
    apply BitVec.eq_of_toNat_eq
    have exactWord : (addr left).toNat = left := Nat.mod_eq_of_lt (by omega)
    have fit : (1 : Word) ≤ addr left := by change 1 ≤ (addr left).toNat; omega
    rw [BitVec.toNat_sub_of_le fit, exactWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have midCount : get mid 12 = addr (left - 1) := by
    simpa only [mid, getNext, getFlags, getPutSame _ 12 _ (by decide)] using pcounter
  have flag : mid.pstate.z = (addr (left - 1) == 0) := by
    change flags.z = _
    rw [show flags.z = (get s 12 - 1 == 0) from subZ _ _, pcounter]
  have same : loopRegisters mid = loopRegisters s ∧ get mid 10 = get s 10 := by
    simp (config := {decide := true}) only [loopRegisters, mid, getNext, getFlags,
      getPutOther, Registers.mk.injEq, and_self]
  have first : Fragment e s mid [quietEvent e 18] :=
    quietStep (i := ⟨18, by decide⟩) ha pos.frame pos.pc (by rfl) (by rfl)
      (subOneStep ..) (by exact ⟨rfl, rfl⟩)
  by_cases done : left = 1
  · have z : mid.pstate.z = true := by simp [flag, done]
    have sem : eval a.preset e.prog 19 mid = mid.advancePC := by
      rw [show eval a.preset e.prog 19 mid = _ from conditionNe e.prog mid (-40), z]
      rfl
    have tail := quietStep (i := ⟨19, by decide⟩) ha pmid.frame pmid.pc (by rfl) (by rfl)
      sem (by exact ⟨rfl, rfl⟩)
    exact ⟨mid.advancePC, by simpa only [ite_eq_left done] using pmid.next, same.1, same.2,
      midCount, fragmentAppend first tail⟩
  · have nz : addr (left - 1) ≠ 0 := by
      intro h
      have x := congrArg BitVec.toNat h
      change (left - 1) % 2^64 = 0 at x
      rw [Nat.mod_eq_of_lt (by omega)] at x
      omega
    have z : mid.pstate.z = false := by rw [flag, beq_eq_false_iff_ne]; exact nz
    have sem : eval a.preset e.prog 19 mid = mid.setPC (mid.pc - 40) := by
      rw [show eval a.preset e.prog 19 mid = _ from conditionNe e.prog mid (-40), z]
      simp [BitVec.sub_eq_add_neg]
    let t := mid.setPC (mid.pc - 40)
    have pt : At e t 9 := by
      simpa only [t, BitVec.sub_eq_add_neg] using pmid.forward (-40) (by decide)
    have tail := quietStep (i := ⟨19, by decide⟩) ha pmid.frame pmid.pc (by rfl) (by rfl)
      sem (by exact ⟨rfl, rfl⟩)
    exact ⟨t, by simpa only [ite_eq_right done] using pt, same.1, same.2, midCount,
      fragmentAppend first tail⟩

theorem executeRound {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}
    (ha : admitted e m a) (pos : At e s 9) {left : Nat}
    (positive : 0 < left) (range : left ≤ 64) (counter : get s 12 = addr left) :
    ∃ t : State, At e t (if left = 1 then 20 else 9) ∧
      loopRegisters t = round (get s 10) (loopRegisters s) ∧
      get t 10 = get s 10 ∧ get t 12 = addr (left - 1) ∧
      Fragment e s t (roundEvents e (get s 10) (loopRegisters s)) := by
  let s10 := (put s 13 (get s 9 >>> (63 : Nat))).advancePC
  have p10 : At e s10 10 := (pos.write (d := 13) (by decide) _).next
  have w9 := quietStep (i := ⟨9, by decide⟩) ha pos.frame pos.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 9 s = s10 from bitStep ..) ⟨rfl, rfl⟩
  let s11 := (put s10 9 (get s10 9 <<< (1 : Nat))).advancePC
  have p11 : At e s11 11 := (p10.write (d := 9) (by decide) _).next
  have w10 := quietStep (i := ⟨10, by decide⟩) ha p10.frame p10.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 10 s10 = s11 from shiftLeftStep ..) ⟨rfl, rfl⟩
  let s12 := (put s11 11 (get s11 11 <<< (1 : Nat))).advancePC
  have p12 : At e s12 12 := (p11.write (d := 11) (by decide) _).next
  have w11 := quietStep (i := ⟨11, by decide⟩) ha p11.frame p11.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 11 s11 = s12 from shiftLeftStep ..) ⟨rfl, rfl⟩
  let s13 := (put s12 11 (get s12 11 + get s12 13)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 11) (by decide) _).next
  have w12 := quietStep (i := ⟨12, by decide⟩) ha p12.frame p12.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 12 s12 = s13 from addRegStep ..) ⟨rfl, rfl⟩
  let s14 := (put s13 14 (get s13 14 <<< (1 : Nat))).advancePC
  have p14 : At e s14 14 := (p13.write (d := 14) (by decide) _).next
  have w13 := quietStep (i := ⟨13, by decide⟩) ha p13.frame p13.pc
    (by rfl) (by rfl) (show eval a.preset e.prog 13 s13 = s14 from shiftLeftStep ..) ⟨rfl, rfl⟩
  let s15 := (s14.setPState (AddWithCarry64 (get s14 11) (~~~get s14 10) true).2).advancePC
  have p15 : At e s15 15 := (p14.flags _).next
  have w14 := quietStep (i := ⟨14, by decide⟩) ha p14.frame p14.pc (by rfl) (by rfl)
    (show eval a.preset e.prog 14 s14 = s15 from cmpStep ..) ⟨rfl, rfl⟩
  have beginning : Fragment e s s15 (([9, 10, 11, 12, 13, 14] : List Nat).map (quietEvent e)) :=
    fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12
      (fragmentAppend w13 w14))))
  have regEq : loopRegisters s15 =
      ⟨get s 9 + get s 9, trial (loopRegisters s), get s 14 + get s 14⟩ := by
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, loopRegisters,
      getNext, getFlags, getPutSame, getPutOther, shiftAdd, trial]
  have div15 : get s15 10 = get s 10 := by
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, getNext,
      getFlags, getPutOther]
  have count15 : get s15 12 = addr left := by
    simp (config := {decide := true}) only [s15, s14, s13, s12, s11, s10, getNext,
      getFlags, getPutOther, counter]
  have flag : s15.pstate.c = decide ((get s 10).toNat ≤ (trial (loopRegisters s)).toNat) := by
    change (AddWithCarry64 (get s15 11) (~~~get s15 10) true).2.c = _
    rw [subC, div15, show get s15 11 = trial (loopRegisters s) from congrArg Registers.remainder regEq]
  by_cases small : trial (loopRegisters s) < get s 10
  · have cf : s15.pstate.c = false := by
      change (trial (loopRegisters s)).toNat < (get s 10).toNat at small
      rw [flag, decide_eq_false_iff_not]
      omega
    let s18 := s15.setPC (s15.pc + 12)
    have where18 : At e s18 18 := p15.forward 12 (by decide)
    have move : eval a.preset e.prog 15 s15 = s18 := by
      rw [show eval a.preset e.prog 15 s15 = _ from conditionLo e.prog s15 12, cf]
      rfl
    have edge := quietStep (i := ⟨15, by decide⟩) ha p15.frame p15.pc (by rfl) (by rfl) move ⟨rfl, rfl⟩
    have count18 : get s18 12 = addr left := by simpa only [s18, getPc] using count15
    obtain ⟨t, pt, vals, divisor, cnt, tail⟩ :=
      advanceCounter (s := s18) (left := left) ha where18 positive range count18
    have endVals : loopRegisters t = round (get s 10) (loopRegisters s) := calc
      loopRegisters t = loopRegisters s18 := vals
      _ = loopRegisters s15 := by simp only [s18, loopRegisters, getPc]
      _ = ⟨get s 9 + get s 9, trial (loopRegisters s), get s 14 + get s 14⟩ := regEq
      _ = _ := by rw [round, ite_eq_left small]; rfl
    have d18 : get s18 10 = get s 10 := by simpa only [s18, getPc] using div15
    refine ⟨t, pt, endVals, divisor.trans d18, cnt, ?_⟩
    rw [roundEvents, roundRows, ite_eq_left small]
    exact fragmentAppend beginning (fragmentAppend edge tail)
  · have cf : s15.pstate.c = true := by
      change ¬ (trial (loopRegisters s)).toNat < (get s 10).toNat at small
      rw [flag, decide_eq_true_eq]
      omega
    let s16 := s15.advancePC
    have p16 : At e s16 16 := p15.next
    have move : eval a.preset e.prog 15 s15 = s16 := by
      rw [show eval a.preset e.prog 15 s15 = _ from conditionLo e.prog s15 12, cf]
      rfl
    have w15 := quietStep (i := ⟨15, by decide⟩) ha p15.frame p15.pc (by rfl) (by rfl) move ⟨rfl, rfl⟩
    let s17 := (put s16 11 (get s16 11 - get s16 10)).advancePC
    have p17 : At e s17 17 := (p16.write (d := 11) (by decide) _).next
    have w16 := quietStep (i := ⟨16, by decide⟩) ha p16.frame p16.pc (by rfl) (by rfl)
      (show eval a.preset e.prog 16 s16 = s17 from subRegStep ..) ⟨rfl, rfl⟩
    let s18 := (put s17 14 (get s17 14 + 1)).advancePC
    have p18 : At e s18 18 := (p17.write (d := 14) (by decide) _).next
    have w17 := quietStep (i := ⟨17, by decide⟩) ha p17.frame p17.pc (by rfl) (by rfl)
      (show eval a.preset e.prog 17 s17 = s18 from addOneStep ..) ⟨rfl, rfl⟩
    have cnt18 : get s18 12 = addr left := by
      simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutOther, count15]
    obtain ⟨t, pt, vals, divisor, cnt, tail⟩ :=
      advanceCounter (s := s18) (left := left) ha p18 positive range cnt18
    have r18 : loopRegisters s18 = round (get s 10) (loopRegisters s) := by
      have r9 := congrArg Registers.shifting regEq
      have r11 := congrArg Registers.remainder regEq
      have r14 := congrArg Registers.quotient regEq
      simp only [loopRegisters] at r9 r11 r14
      simp (config := {decide := true}) only [s18, s17, s16, loopRegisters, getNext,
        getPutSame, getPutOther, r9, r11, r14, div15]
      have smallRegs := small
      simp only [loopRegisters] at smallRegs
      rw [round, ite_eq_right smallRegs]
    have endVals := vals.trans r18
    have d18 : get s18 10 = get s 10 := by
      simp (config := {decide := true}) only [s18, s17, s16, getNext, getPutOther, div15]
    refine ⟨t, pt, endVals, divisor.trans d18, cnt, ?_⟩
    rw [roundEvents, roundRows, ite_eq_right small]
    exact fragmentAppend beginning (fragmentAppend w15 (fragmentAppend w16 (fragmentAppend w17 tail)))

theorem executeRounds {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {left : Nat}
    (ha : admitted e m a) (pos : At e s 9)
    (positive : 0 < left) (range : left ≤ 64) (counter : get s 12 = addr left) :
    ∃ t : State, At e t 20 ∧
      loopRegisters t = rounds (get s 10) (loopRegisters s) left ∧
      get t 10 = get s 10 ∧ get t 12 = 0 ∧
      Fragment e s t (allRounds e (get s 10) (loopRegisters s) left) := by
  induction left generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨first, place, vals, divisor, cnt, pre⟩ := executeRound ha pos positive range counter
    cases k with
    | zero => exact ⟨first, place, vals, divisor, cnt, by simpa [allRounds] using pre⟩
    | succ k =>
      have pc : At e first 9 := place
      have cnt' : get first 12 = addr (k+1) := cnt
      obtain ⟨t, pt, result, d, zero, suffix⟩ := ih pc (by omega) (by omega) cnt'
      rw [vals, divisor] at result suffix
      exact ⟨t, pt, result, d.trans divisor, zero, fragmentAppend pre suffix⟩

end Lantern.Proofs.ARM64.lantern_seen_floors
