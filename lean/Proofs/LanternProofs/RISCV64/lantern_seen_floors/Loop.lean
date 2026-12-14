import LanternProofs.RISCV64.lantern_seen_floors.Retire

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_floors

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 7000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

abbrev kept (r : Reg) : Prop := r = 10 ∨ r = 11 ∨ r.toNat ∈ lp64dPreservedRegs ∨ r = 1
abbrev get (s : CPU) (r : Reg) : Addr := s.reg r
abbrev put (s : CPU) (r : Reg) (v : Addr) : CPU := cpuPut s r v

@[simp] theorem getAluSame (s : CPU) (r : Reg) (v : Addr) (hn : r ≠ 0) :
    get (aluCpu s (r) v) r = v := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hn, ite_eq_left rfl]
@[simp] theorem getAluOther (s : CPU) (r d : Reg) (v : Addr)
    (hne : r ≠ d) :
    get (aluCpu s (d) v) r = get s r := by
  unfold get aluCpu
  rw [cpuPut_reg, ite_eq_right hne, cpuAdvance_reg]
  split
  · rename_i hz
    simp only [hz]
    rfl
  · rfl
@[simp] theorem getBranch (s : CPU) (r : Reg) (pc : Addr) : get {s with pc := pc} r = get s r := rfl
@[simp] theorem getNext (s : CPU) (r : Reg) (n : Nat) : get (cpuAdvance s n) r = get s r := rfl
@[simp] theorem wordZero (s : CPU) : get s 0 = 0 := rfl

def pcAt (e : Env) (i : Nat) : Addr := e.base + addr (4 * i)
def quietEvent (e : Env) (i : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [], none⟩

variable {preset : Preset}

structure Core (preset : Preset) (e : Env) (m : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard m
  agrees : StateAgrees e.canRead m s
  sys : SystemRegistersAgree e.sail m
  placed : Placed preset e.canRead e.base s.mem
  imageMemory : ∀ q, s.mem q = e.cpu.mem q
  keptReg : ∀ r, kept r → s.reg r = e.cpu.reg r

structure At (preset : Preset) (e : Env) (m : SailMachine) (s : CPU) (i : Nat) : Prop where
  core : Core preset e m s
  pc : s.pc = pcAt e i

def Fragment (e : Env) (m : SailMachine) (s : CPU) (n : SailMachine) (t : CPU)
    (log : List Event) : Prop :=
  ∀ f out suffix, SailWalk e.canRead n t f out suffix →
    SailWalk e.canRead m s f out (log ++ suffix)

theorem fragmentAppend {e : Env} {m n p : SailMachine} {s t u : CPU}
    {head tail : List Event} (left : Fragment e m s n t head)
    (right : Fragment e n t p u tail) : Fragment e m s p u (head ++ tail) := by
  intro f out suffix hw
  simpa only [List.append_assoc] using left _ _ _ (right _ _ _ hw)

theorem stepAtState {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 37}
    (agree : StateAgrees e.canRead m s) (board : ScalarBoard m)
    (placed : Placed preset e.canRead e.base s.mem) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns preset i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns preset i.val)) n :=
  step32 agree board placed (4 * (i.val : Nat)) (by omega) (by have := i.isLt; omega)
    pc _ (notCompressed preset i) (decodeAt preset m board i) retire

theorem stepAt {e : Env} {m n : SailMachine} {s : CPU} {i : Fin 37}
    (core : Core preset e m s) (pc : s.pc = pcAt e i.val)
    (retire : (retireScalar 4 (atIns preset i.val)).run m = .ok true n) :
    stepScalar.run m = .ok (some (atIns preset i.val)) n :=
  stepAtState (i := i) core.agrees core.board core.placed pc retire

theorem fragmentStep {e : Env} {m n : SailMachine} {s t : CPU} {i : Fin 37} {ev : Event}
    (pos : At preset e m s i.val) (retired : (retireScalar 4 (atIns preset i.val)).run m = .ok true n)
    (continues : isRetIns (atIns preset i.val) = false) (sem : t = cpuStep s (atIns preset i.val))
    (agrees : StateAgrees e.canRead n t)
    (observed : (Event.mk s.pc (s.reg 2) (accesses s (atIns preset i.val)) none) = ev) :
    Fragment e m s n t [ev] := by
  intro f out suffix last
  rw [← observed]
  exact GenericSailWalk.step continues (stepAt pos.core pos.pc retired) sem agrees last

theorem increment {e : Env} {i : Nat} {s : CPU} (p : s.pc = pcAt e i) :
    (cpuAdvance s 4).pc = pcAt e (i+1) := by
  rw [cpuAdvance_pc, p]
  unfold pcAt
  rw [Nat.mul_add, show addr (4 * i + 4 * 1) = addr (4 * i) + addr (4 * 1) from BitVec.ofNat_add ..,
    ← BitVec.add_assoc]

theorem displace {e : Env} {i j : Nat} {s : CPU} (p : s.pc = pcAt e i)
    (d : Addr) (h : addr (4 * i) + d = addr (4 * j)) : s.pc + d = pcAt e j := by
  rw [p, pcAt, BitVec.add_assoc, h]
  rfl

theorem Even {e : Env} {m : SailMachine} {s : CPU} {i : Fin 37}
    (p : At preset e m s i.val) : s.pc.toNat % 2 = 0 := by
  have atNat : s.pc.toNat = e.base.toNat + 4 * i.val := by
    rw [p.pc]
    exact pcNat (off := 4 * (i.val)) p.core.placed (by have := i.isLt; omega)
  have aligned := p.core.placed.aligned
  rw [atNat]
  omega

theorem evenTarget {e : Env} {m : SailMachine} {s : CPU} {i : Fin 37} (p : At preset e m s i.val)
    {d : Addr} (even : d.toNat % 2 = 0) :
    Sail.BitVec.access (s.pc + d) 0 = 0#1 := by
  have mod2 : (s.pc + d).toNat % 2 = 0 := by
    have atEven := Even p
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    omega
  have ht : (s.pc + d)[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    exact decide_eq_false (by omega)
  simp [Sail.BitVec.access, ht]

theorem liftQuiet {e : Env} {m : SailMachine} {s t : CPU} {i : Fin 37} {j : Nat}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (sem : cpuStep s (atIns preset i.val) = t)
    (tpc : t.pc = pcAt e j) (memory : t.mem = s.mem)
    (keeps : ∀ r, kept r → t.reg r = s.reg r) :
    ∃ n, At preset e n t j ∧ Fragment e m s n t [quietEvent e i.val] := by
  obtain ⟨n, evaluated, board, h, sys⟩ := retired
  have agree : StateAgrees e.canRead n t := sem ▸ h
  refine ⟨n, ⟨⟨board, agree, pos.core.sys.trans sys,
    memory.symm ▸ pos.core.placed,
    fun q => (congrFun memory q).trans (pos.core.imageMemory q), fun r hr => (keeps r hr).trans (pos.core.keptReg r hr)⟩, tpc⟩, ?_⟩
  apply fragmentStep pos evaluated continues sem.symm agree
  exact Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), empty, rfl⟩

theorem liftALU {e : Env} {m : SailMachine} {s : CPU} {i : Fin 37}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (dst : Reg) (v : Addr) (dead : ¬kept dst) (sem : cpuStep s (atIns preset i.val) = aluCpu s dst v) :
    ∃ n, At preset e n (aluCpu s dst v) (i.val+1) ∧
      Fragment e m s n (aluCpu s dst v) [quietEvent e i.val] := by
  apply liftQuiet pos retired continues empty sem
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · simp [aluCpu]
  · intro r hr
    have different : r ≠ dst := fun same => dead (same ▸ hr)
    exact getAluOther s r dst v different

theorem liftJump {e : Env} {m : SailMachine} {s : CPU} {i : Fin 37} {j : Nat}
    (pos : At preset e m s i.val) (retired : Retired e.canRead m s 4 (atIns preset i.val))
    (continues : isRetIns (atIns preset i.val) = false) (empty : accesses s (atIns preset i.val) = [])
    (sem : cpuStep s (atIns preset i.val) = {s with pc := pcAt e j}) :
    ∃ n, At preset e n {s with pc := pcAt e j} j ∧
      Fragment e m s n {s with pc := pcAt e j} [quietEvent e i.val] :=
  liftQuiet pos retired continues empty sem rfl rfl (fun _ _ => rfl)

def loopRegisters (s : CPU) : Registers := ⟨get s 5, get s 7, get s 30⟩
def roundRows (d : Word) (r : Registers) : List Nat :=
  [9,10,11,12,13,14] ++ (if trial r < d then [] else [15,16]) ++ [17,18]
def roundEvents (e : Env) (d : Word) (r : Registers) : List Event := (roundRows d r).map (quietEvent e)
def allRounds (e : Env) (d : Word) (r : Registers) : Nat → List Event
  | 0 => []
  | n+1 => roundEvents e d r ++ allRounds e d (round d r) n

theorem allRoundsBound (e : Env) (d : Word) (r : Registers) (left : Nat) :
    (allRounds e d r left).length ≤ 10*left := by
  induction left generalizing r with
  | zero => simp [allRounds]
  | succ n ih =>
    have first : (roundEvents e d r).length ≤ 10 := by unfold roundEvents roundRows; rw [List.length_map]; split <;> decide
    have last := ih (round d r)
    simp only [allRounds, List.length_append, Nat.mul_succ]
    omega

theorem shiftAdd (x : Word) : (x <<< (1 : Nat)) = x+x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]

theorem counterWord (left : Nat) (positive : 0 < left) (bound : left ≤ 64) :
    addr left + (-1 : Word) = addr (left - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hx : (addr left).toNat = left := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_add, hx, show ((-1 : Word)).toNat = 2^64-1 by decide, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : left-1 < 2^64)]
  have rwLeft : left + (2^64-1) = 2^64 + (left-1) := by omega
  rw [rwLeft, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : left-1 < 2^64)]

theorem advanceCounter {e : Env} {m : SailMachine} {s : CPU}
    (pos : At preset e m s 17) {left : Nat} (positive : 0 < left) (bound : left ≤ 64)
    (counter : get s 28 = addr left) :
    ∃ n t, At preset e n t (if left = 1 then 19 else 9) ∧
      loopRegisters t = loopRegisters s ∧ get t 6 = get s 6 ∧ get t 28 = addr (left-1) ∧
      Fragment e m s n t [quietEvent e 17, quietEvent e 18] := by
  let middle := aluCpu s 28 (get s 28 + (-1 : Word))
  have imm : ((-1 : BitVec 12).signExtend 64) = (-1 : Word) := by decide
  have rel := retireAddi m s pos.core.agrees pos.core.board 28 28 (-1)
  have firstSem : cpuStep s (atIns preset 17) = middle := by
    change aluCpu s 28 (get s 28 + (-1 : BitVec 12).signExtend 64) = middle
    rw [imm]
  obtain ⟨mid, pm, path⟩ := liftALU (i := ⟨17, by decide⟩) pos rel rfl rfl 28 _
    (by decide) firstSem
  have pm : At preset e mid middle 18 := pm
  have cnt : get middle 28 = addr (left-1) :=
    (getAluSame _ _ _ (by decide)).trans (counter ▸ counterWord left positive bound)
  have ss : loopRegisters middle = loopRegisters s := by
    simp (discharger := decide) only [loopRegisters, middle, getAluOther]
  have dd : get middle 6 = get s 6 := by
    simp (discharger := decide) only [middle, getAluOther]
  have ret := retireBne mid middle pm.core.agrees pm.core.board 28 0 (-36)
    (by decide) (Even (i := ⟨18, by decide⟩) pm)
  by_cases hlast : left = 1
  · have reg0 : get middle 28 = get middle 0 := by
      rw [cnt, hlast]; rfl
    have move : cpuStep middle (atIns preset 18) = {middle with pc := pcAt e 19} := by
      change branchCpu middle (p := get middle 28 ≠ get middle 0) (-36) = _
      unfold branchCpu
      rw [ite_eq_right (fun neq => neq reg0), increment pm.pc]
    obtain ⟨n, pt, tail⟩ := liftJump (i := ⟨18, by decide⟩) pm ret rfl rfl move
    refine ⟨n, {middle with pc := pcAt e 19}, ?_, ss, dd, cnt, fragmentAppend path tail⟩
    simpa only [ite_eq_left hlast] using pt
  · have regN : get middle 28 ≠ get middle 0 := by
      rw [cnt, wordZero]
      intro eq
      have h := congrArg BitVec.toNat eq
      change (left-1) % 2^64 = 0 at h
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    have move : cpuStep middle (atIns preset 18) = {middle with pc := pcAt e 9} := by
      change branchCpu middle (p := get middle 28 ≠ get middle 0) (-36) = _
      unfold branchCpu
      rw [ite_eq_left regN, show (-36 : BitVec 13).signExtend 64 = (-36 : Word) by decide,
        displace pm.pc (-36) (by decide : addr (4*18) + (-36 : Word) = addr (4*9))]
    obtain ⟨n, pt, tail⟩ := liftJump (i := ⟨18, by decide⟩) pm ret rfl rfl move
    refine ⟨n, {middle with pc := pcAt e 9}, ?_, ss, dd, cnt, fragmentAppend path tail⟩
    simpa only [ite_eq_right hlast] using pt

theorem executeRound {e : Env} {m : SailMachine} {s : CPU}
    (pos : At preset e m s 9) {left : Nat} (positive : 0 < left) (bound : left ≤ 64)
    (counter : get s 28 = addr left) :
    ∃ n t, At preset e n t (if left = 1 then 19 else 9) ∧
      loopRegisters t = round (get s 6) (loopRegisters s) ∧ get t 6 = get s 6 ∧
      get t 28 = addr (left-1) ∧ Fragment e m s n t (roundEvents e (get s 6) (loopRegisters s)) := by
  let s10 := aluCpu s 29 (get s 5 >>> (63 : Nat))
  obtain ⟨m10, p10, w9⟩ := liftALU (i := ⟨9, by decide⟩) pos
    (retireSrl m s pos.core.agrees pos.core.board 29 5 63) rfl rfl 29 _ (by decide)
    (show cpuStep s (atIns preset 9) = s10 from rfl)
  let s11 := aluCpu s10 5 (get s10 5 <<< (1 : Nat))
  obtain ⟨m11, p11, w10⟩ := liftALU (i := ⟨10, by decide⟩) p10
    (retireSll m10 s10 p10.core.agrees p10.core.board 5 5 1) rfl rfl 5 _ (by decide)
    (show cpuStep s10 (atIns preset 10) = s11 from rfl)
  let s12 := aluCpu s11 7 (get s11 7 <<< (1 : Nat))
  obtain ⟨m12, p12, w11⟩ := liftALU (i := ⟨11, by decide⟩) p11
    (retireSll m11 s11 p11.core.agrees p11.core.board 7 7 1) rfl rfl 7 _ (by decide)
    (show cpuStep s11 (atIns preset 11) = s12 from rfl)
  let s13 := aluCpu s12 7 (get s12 7 + get s12 29)
  obtain ⟨m13, p13, w12⟩ := liftALU (i := ⟨12, by decide⟩) p12
    (retireAdd m12 s12 p12.core.agrees p12.core.board 7 7 29) rfl rfl 7 _ (by decide)
    (show cpuStep s12 (atIns preset 12) = s13 from rfl)
  let s14 := aluCpu s13 30 (get s13 30 <<< (1 : Nat))
  obtain ⟨m14, p14, w13⟩ := liftALU (i := ⟨13, by decide⟩) p13
    (retireSll m13 s13 p13.core.agrees p13.core.board 30 30 1) rfl rfl 30 _ (by decide)
    (show cpuStep s13 (atIns preset 13) = s14 from rfl)
  have stem := fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 w13)))
  have reg14 : loopRegisters s14 = ⟨get s 5 + get s 5, trial (loopRegisters s), get s 30 + get s 30⟩ := by
    simp (discharger := decide) only [loopRegisters, s14, s13, s12, s11, s10, trial,
      getAluOther, getAluSame, shiftAdd]
  have div14 : get s14 6 = get s 6 := by
    simp (discharger := decide) only [s14, s13, s12, s11, s10, getAluOther]
  have cnt14 : get s14 28 = addr left := by
    simp (discharger := decide) only [s14, s13, s12, s11, s10, getAluOther, counter]
  have rem14 : get s14 7 = trial (loopRegisters s) := congrArg Registers.remainder reg14
  have taken := retireBltu m14 s14 p14.core.agrees p14.core.board 7 6 12
    (evenTarget (i := ⟨14, by decide⟩) p14 (by decide))
  by_cases small : trial (loopRegisters s) < get s 6
  · let s17 := {s14 with pc := pcAt e 17}
    have move : cpuStep s14 (atIns preset 14) = s17 := by
      change branchCpu s14 (p := (get s14 7).toNat < (get s14 6).toNat) 12 = _
      unfold branchCpu
      rw [rem14, div14, ite_eq_left (show (trial (loopRegisters s)).toNat < (get s 6).toNat from small),
        show (12 : BitVec 13).signExtend 64 = (12 : Word) by decide,
        displace p14.pc 12 (by decide : addr (4*14) + 12 = addr (4*17))]
    obtain ⟨m17, p17, w14⟩ := liftJump (i := ⟨14, by decide⟩) p14 taken rfl rfl move
    obtain ⟨n, t, pt, vals, div, cnt, tail⟩ := advanceCounter p17 positive bound cnt14
    have output : loopRegisters t = round (get s 6) (loopRegisters s) :=
      vals.trans (reg14.trans (by rw [round, ite_eq_left small]; rfl))
    refine ⟨n, t, pt, output, div.trans div14, cnt, ?_⟩
    rw [roundEvents, roundRows, ite_eq_left small]
    exact fragmentAppend stem (fragmentAppend w14 tail)
  · let s15 := {s14 with pc := pcAt e 15}
    have move : cpuStep s14 (atIns preset 14) = s15 := by
      change branchCpu s14 (p := (get s14 7).toNat < (get s14 6).toNat) 12 = _
      unfold branchCpu
      rw [rem14, div14, ite_eq_right (show ¬(trial (loopRegisters s)).toNat < (get s 6).toNat from small),
        increment p14.pc]
    obtain ⟨m15, p15, w14⟩ := liftJump (i := ⟨14, by decide⟩) p14 taken rfl rfl move
    let s16 := aluCpu s15 7 (get s15 7 - get s15 6)
    obtain ⟨m16, p16, w15⟩ := liftALU (i := ⟨15, by decide⟩) p15
      (retireSub m15 s15 p15.core.agrees p15.core.board 7 7 6) rfl rfl 7 _ (by decide)
      (show cpuStep s15 (atIns preset 15) = s16 from rfl)
    let s17 := aluCpu s16 30 (get s16 30 + 1)
    obtain ⟨m17, p17, w16⟩ := liftALU (i := ⟨16, by decide⟩) p16
      (retireAddi m16 s16 p16.core.agrees p16.core.board 30 30 1) rfl rfl 30 _ (by decide)
      (show cpuStep s16 (atIns preset 16) = s17 from rfl)
    have cnt17 : get s17 28 = addr left := by
      simp (discharger := decide) only [s17, s16, s15, getAluOther, getBranch, cnt14]
    have div17 : get s17 6 = get s 6 := by
      simp (discharger := decide) only [s17, s16, s15, getAluOther, getBranch, div14]
    have reg17 : loopRegisters s17 = round (get s 6) (loopRegisters s) := by
      have rn := congrArg Registers.shifting reg14
      have rq := congrArg Registers.quotient reg14
      dsimp only [loopRegisters] at rn rq
      have r := rem14
      simp only [loopRegisters] at r small
      simp (discharger := decide) only [loopRegisters, s17, s16, s15, getAluSame,
        getAluOther, getBranch, rn, rq, r, div14]
      rw [round, ite_eq_right small]
    obtain ⟨n, t, pt, vals, div, cnt, tail⟩ := advanceCounter p17 positive bound cnt17
    refine ⟨n, t, pt, vals.trans reg17, div.trans div17, cnt, ?_⟩
    rw [roundEvents, roundRows, ite_eq_right small]
    exact fragmentAppend stem (fragmentAppend w14 (fragmentAppend w15 (fragmentAppend w16 tail)))

theorem executeRounds {e : Env} {m : SailMachine} {s : CPU} {left : Nat}
    (pos : At preset e m s 9) (positive : 0 < left) (bound : left ≤ 64) (counter : get s 28 = addr left) :
    ∃ n t, At preset e n t 19 ∧ loopRegisters t = rounds (get s 6) (loopRegisters s) left ∧
      get t 6 = get s 6 ∧ get t 28 = 0 ∧ Fragment e m s n t (allRounds e (get s 6) (loopRegisters s) left) := by
  induction left generalizing m s with
  | zero => omega
  | succ k ih =>
    obtain ⟨n, t, pt, vals, div, cnt, head⟩ := executeRound pos positive bound counter
    cases k with
    | zero => exact ⟨n, t, pt, vals, div, cnt, by simpa [allRounds] using head⟩
    | succ k =>
      have at9 : At preset e n t 9 := pt
      have afterCnt : get t 28 = addr (k+1) := cnt
      obtain ⟨f, u, pu, val, d, c, tail⟩ := ih at9 (by omega) (by omega) afterCnt
      rw [div, vals] at val tail
      exact ⟨f, u, pu, val, d.trans div, c, fragmentAppend head tail⟩

end Lantern.Proofs.RISCV64.lantern_seen_floors
