import LanternProofs.X86_64.lantern_seen_floors.Execution

namespace Lantern.Proofs.X86_64.lantern_seen_floors

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

abbrev kept (r : GPR) : Prop := r = .rsi ∨ r = .rsp ∨ r = .rdi ∨ r ∈ sysvCalleeSaved

structure Frame (entry s : Cpu) : Prop where
  memory : s.mem = entry.mem
  live : Live s
  float : floatingState s = floatingState entry
  regs : ∀ r, kept r → get s r = get entry r
  direction : s.flags.df = entry.flags.df

@[simp] theorem readPutSame (s : Cpu) (r : GPR) (v : Word) : get (put s r v) r = v :=
  Regs.get_set_same ..
@[simp] theorem readPutOther (s : Cpu) (r d : GPR) (v : Word) (h : r ≠ d) :
    get (put s d v) r = get s r := Regs.get_set_ne _ _ _ _ (Ne.symm h)
@[simp] theorem readNext (s : Cpu) (r : GPR) (k : Nat) : get (next s k) r = get s r := rfl
@[simp] theorem readFlags (s : Cpu) (r : GPR) (f : Flags) : get {s with flags := f} r = get s r := rfl
@[simp] theorem readOracle (s : Cpu) (r : GPR) (o : Oracle) :
    get {s with oracle := o} r = get s r := rfl

theorem readAdd (s : Cpu) (r d : GPR) (v : Word) (k : Nat) :
    get (addResult s d v k) r = get (put s d (get s d + v)) r := rfl
theorem readSub (s : Cpu) (r d : GPR) (v : Word) (k : Nat) :
    get (subResult s d v k) r = get (put s d (get s d - v)) r := rfl
theorem readShift (s : Cpu) (r : GPR) :
    get (shiftBit s) r = get (put s .r9 (get s .r9 >>> (63 : Nat))) r := rfl

namespace Frame

theorem initial (s : Cpu) (live : Live s) : Frame s s :=
  ⟨rfl, live, rfl, fun _ _ => rfl, rfl⟩

theorem write {entry s : Cpu} (h : Frame entry s) {d : GPR} (hd : ¬kept d) (v : Word) :
    Frame entry (put s d v) := ⟨h.memory, h.live, h.float, fun r hr =>
      (readPutOther s r d v (fun eq => hd (eq ▸ hr))).trans (h.regs r hr), h.direction⟩

theorem forward {entry s : Cpu} (h : Frame entry s) (rip : Word) :
    Frame entry {s with rip := rip} := ⟨h.memory, h.live, h.float, h.regs, h.direction⟩

theorem flags {entry s : Cpu} (h : Frame entry s) {f : Flags} (hf : f.df = s.flags.df) :
    Frame entry {s with flags := f} := ⟨h.memory, h.live, h.float, h.regs, hf.trans h.direction⟩

theorem oracle {entry s : Cpu} (h : Frame entry s) (o : Oracle) :
    Frame entry {s with oracle := o} := ⟨h.memory, h.live, h.float, h.regs, h.direction⟩

end Frame

structure At (e : Env) (s : Cpu) (off : Nat) : Prop where
  frame : Frame e.cpu s
  pc : s.rip = e.base + addr off

theorem nextRip {e : Env} {s : Cpu} {offset : Nat} (h : s.rip = e.base + addr offset) (k : Nat) :
    (next s k).rip = e.base + addr (offset + k) := by
  change s.rip + addr k = _
  rw [h, show addr (offset + k) = addr offset + addr k from BitVec.ofNat_add .., BitVec.add_assoc]

theorem fetch {e : Env} {p : Preset} (hm : Match e p) {s : Cpu}
    (loaded : bytesLoaded (bytes p) e.base s.mem) {off : Nat} {i : Instr}
    (pc : s.rip = e.base + addr off) (instruction : instrAt p off = some i)
    (fits : off + i.len ≤ 130) : e.fetch s = some i := by
  rw [hm.fetch]
  exact fetchAt_of_loaded _ _ _ _ _ _ loaded pc instruction (by rw [size];exact fits) (by omega)

variable {preset : Preset}

def path (preset : Preset) (e : Env) (rows : List Nat) : List (Word × Instr) :=
  rows.map fun off => (e.base + addr off, (instrAt preset off).getD retInst)

structure Fragment (preset : Preset) (e : Env) (s t : Cpu) (rows : List Nat) (accesses : List DataAccess) : Prop where
  walk : Run e.fetch s (path preset e rows) t
  access : accessList (observe s ((path preset e rows).map Prod.snd)) = accesses
  sp : ∀ pair ∈ observe s ((path preset e rows).map Prod.snd), get pair.1 .rsp = get e.cpu .rsp
  control : ∀ row ∈ path preset e rows, isReturn row.2 = false ∧ isCall row.2 = false

theorem Fragment.append {e : Env} {s t u : Cpu} {head tail : List Nat}
    {r w : List DataAccess} (left : Fragment preset e s t head r) (right : Fragment preset e t u tail w) :
    Fragment preset e s u (head ++ tail) (r ++ w) := by
  have observed : observe s ((path preset e (head ++ tail)).map Prod.snd) =
      observe s ((path preset e head).map Prod.snd) ++ observe t ((path preset e tail).map Prod.snd) := by
    rw [show path preset e (head ++ tail) = path preset e head ++ path preset e tail by simp [path],
      List.map_append, observe_append, run_foldl_eq left.walk]
  refine ⟨by simpa only [path, List.map_append] using left.walk.append right.walk, ?_, ?_, ?_⟩
  · rw [observed]
    unfold accessList
    rw [List.flatMap_append, show (observe s ((path preset e head).map Prod.snd)).flatMap _ = r from left.access,
      show (observe t ((path preset e tail).map Prod.snd)).flatMap _ = w from right.access]
  · intro pair hp
    rw [observed, List.mem_append] at hp
    exact hp.elim (left.sp pair) (right.sp pair)
  · intro row hr
    simp only [path, List.map_append, List.mem_append] at hr
    exact hr.elim (left.control row) (right.control row)

theorem single {e : Env} {m : Memory} {a : Args} {s t : Cpu} {off : Nat} {i : Instr}
    {acs : List DataAccess} (ha : admitted e m a) (pos : At e s off)
    (ins : instrAt a.preset off = some i) (fits : off + i.len ≤ 130)
    (sem : step i s = t) (access : accessOf i s = acs)
    (control : isReturn i = false ∧ isCall i = false) : Fragment a.preset e s t [off] acs := by
  have loaded : bytesLoaded (bytes a.preset) e.base s.mem := by
    rw [pos.frame.memory]
    exact ha.1.loaded ▸ ha.2.loaded
  have found := fetch ha.1 loaded pos.pc ins fits
  have one : Run e.fetch s [(e.base + addr off, i)] t := by
    rw [← pos.pc, ← sem]
    exact .step pos.frame.live found (.nil _)
  have rows : path a.preset e [off] = [(e.base + addr off, i)] := by simp [path, ins]
  refine ⟨by rwa [rows], ?_, ?_, ?_⟩
  · simpa [rows, observe, accessList] using access
  · simp only [rows, List.map_cons, List.map_nil, observe, List.mem_singleton, forall_eq]
    exact pos.frame.regs .rsp (Or.inr (Or.inl rfl))
  · simpa [rows] using control

theorem branchTo {e : Env} {m : Memory} {a : Args} {s : Cpu} {off target : Nat}
    (ha : admitted e m a) (pos : At e s off) {c : Cc} (delta : Word)
    (distance : addr off + addr 2 + delta = addr target) (within : target < 130) :
    step (branch c delta) s = {s with rip := if c.eval s.flags then e.base + addr target else s.rip + 2} := by
  have loaded : bytesLoaded (bytes a.preset) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
  have loc : s.rip + addr 2 + delta = e.base + addr target := by
    rw [pos.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (addr off), distance]
  rw [step_jcc c delta pos.frame.live (fun _ => by rw [loc]; exact bytesLoaded_canonical_at loaded _ (by rw [size];exact within))]
  rw [loc]
  rfl

def loopRegisters (s : Cpu) : Registers := ⟨get s .rax, get s .r10, get s .rdx⟩

def roundRows (d : Word) (regs : Registers) : List Nat :=
  [31, 34, 38, 41, 44, 47, 50, 53] ++ (if trial regs < d then [] else [55, 58]) ++ [62, 66]

def allRows (d : Word) (regs : Registers) : Nat → List Nat
  | 0 => []
  | n + 1 => roundRows d regs ++ allRows d (round d regs) n

theorem allRowsBound (d : Word) (regs : Registers) (n : Nat) : (allRows d regs n).length ≤ 12*n := by
  induction n generalizing regs with
  | zero => simp [allRows]
  | succ n ih =>
    have next := ih (round d regs)
    have now : (roundRows d regs).length ≤ 12 := by unfold roundRows; split <;> decide
    simp only [allRows, List.length_append, Nat.mul_succ]
    omega

namespace At

theorem next {e : Env} {s : Cpu} {off : Nat} (p : At e s off) (k : Nat) :
    At e (lantern_seen_floors.next s k) (off + k) :=
  ⟨p.frame.forward _, nextRip p.pc k⟩

theorem write {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) : At e (put s d v) off :=
  ⟨p.frame.write hd v, p.pc⟩

theorem flags {e : Env} {s : Cpu} {off : Nat} (p : At e s off)
    {f : Flags} (hf : f.df = s.flags.df) : At e {s with flags := f} off :=
  ⟨p.frame.flags hf, p.pc⟩

theorem oracle {e : Env} {s : Cpu} {off : Nat} (p : At e s off)
    (o : Oracle) : At e {s with oracle := o} off :=
  ⟨p.frame.oracle o, p.pc⟩

theorem jump {e : Env} {s : Cpu} {off : Nat} (p : At e s off) (target : Nat) :
    At e {s with rip := e.base + addr target} target :=
  ⟨p.frame.forward _, rfl⟩

theorem add {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) (k : Nat) : At e (addResult s d v k) (off + k) :=
  ((p.write hd (get s d + v)).flags (f := Flags.add .q (get s d) v s.flags) rfl).next k

theorem sub {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) (v : Word) (k : Nat) : At e (subResult s d v k) (off + k) :=
  ((p.write hd (get s d - v)).flags (f := Flags.sub .q (get s d) v s.flags) rfl).next k

theorem zero {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) : At e (xorZero s d) (off + 2) :=
  (((p.write hd 0).flags (f := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor + 1}).next 2

theorem clear {e : Env} {s : Cpu} {off : Nat} (p : At e s off) {d : GPR}
    (hd : ¬kept d) : At e (xorClear s d) (off + 3) :=
  (((p.write hd 0).flags (f := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags) rfl).oracle
    {s.oracle with cursor := s.oracle.cursor + 1}).next 3

end At

theorem zeroRound {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (pos : At e s 62) {left : Nat} (positive : 0 < left)
    (bound : left ≤ 64) (counter : get s .rcx = addr left) :
    ∃ t : Cpu, At e t (if left = 1 then 68 else 31) ∧
      loopRegisters t = loopRegisters s ∧ get t .r8 = get s .r8 ∧
      get t .rcx = addr (left - 1) ∧ Fragment a.preset e s t [62,66] [] := by
  let u := subResult s .rcx 1 4
  have pu : At e u 66 := pos.sub (d := .rcx) (by simp [kept, sysvCalleeSaved]) _ _
  have first := single (i := binImm .sub .rcx 1) ha pos rfl (by decide)
    (subOneStep s pos.frame.live) rfl ⟨rfl, rfl⟩
  have val : get u .rcx = addr (left - 1) := by
    simp only [u, readSub, readPutSame, counter]
    apply BitVec.eq_of_toNat_eq
    have exactWord : (addr left).toNat = left := Nat.mod_eq_of_lt (by omega)
    have fit : (1 : Word) ≤ addr left := by change 1 ≤ (addr left).toNat; omega
    rw [BitVec.toNat_sub_of_le fit, exactWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rfl
  have branchFlag : Cc.ne.eval u.flags = Bool.not (get u .rcx == 0) := by
    exact notZeroFlag ..
  have step65 := branchTo (c := .ne) (target := 31) ha pu (-37) (by decide) (by decide)
  by_cases last : left = 1
  · have flag0 : Cc.ne.eval u.flags = false := by rw [branchFlag, val, last]; rfl
    let t := next u 2
    have final : At e t (if left = 1 then 68 else 31) := by
      rw [ite_eq_left last]
      exact pu.next 2
    have lastStep : step (branch .ne (-37)) u = t := by rw [step65, flag0]; rfl
    have tail := single (i := branch .ne (-37)) ha pu rfl (by decide) lastStep rfl ⟨rfl, rfl⟩
    refine ⟨t, final, ?_, ?_, val, first.append tail⟩
    · simp (config := {decide := true}) only [t, u, readSub, loopRegisters, readNext, readFlags, readPutOther]
    · simp (config := {decide := true}) only [t, u, readSub, readNext, readFlags, readPutOther]
  · have flag1 : Cc.ne.eval u.flags = true := by
      have nonzero : addr (left - 1) ≠ 0 := by
        intro same
        have h := congrArg BitVec.toNat same
        change (left - 1) % 2^64 = 0 at h
        rw [Nat.mod_eq_of_lt (by omega)] at h
        omega
      rw [branchFlag, val, beq_eq_false_iff_ne.mpr nonzero]
      rfl
    let t := {u with rip := e.base + addr 31}
    have final : At e t (if left = 1 then 68 else 31) := by
      rw [ite_eq_right last]
      exact pu.jump 31
    have lastStep : step (branch .ne (-37)) u = t := by rw [step65, flag1]; rfl
    have tail := single (i := branch .ne (-37)) ha pu rfl (by decide) lastStep rfl ⟨rfl, rfl⟩
    refine ⟨t, final, ?_, ?_, val, first.append tail⟩
    · change loopRegisters u = _
      simp (config := {decide := true}) only [u, readSub, loopRegisters, readNext, readFlags, readPutOther]
    · change get u .r8 = _
      simp (config := {decide := true}) only [u, readSub, readNext, readFlags, readPutOther]

theorem executeRound {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (pos : At e s 31) {left : Nat} (positive : 0 < left)
    (bound : left ≤ 64) (counter : get s .rcx = addr left) :
    ∃ t : Cpu, At e t (if left = 1 then 68 else 31) ∧
      loopRegisters t = round (get s .r8) (loopRegisters s) ∧ get t .r8 = get s .r8 ∧
      get t .rcx = addr (left - 1) ∧ Fragment a.preset e s t (roundRows (get s .r8) (loopRegisters s)) [] := by
  let s33 := next (put s .r9 (get s .rax)) 3
  have p33 : At e s33 34 := (pos.write (d := .r9) (by simp [kept, sysvCalleeSaved]) _).next _
  have w30 := single (i := moveBit) ha pos rfl (by decide) (moveBitStep s pos.frame.live) rfl ⟨rfl, rfl⟩
  let s37 := shiftBit s33
  have p37 : At e s37 38 := by
    let v := get s33 .r9 >>> (63 : Nat)
    let f := Flags.shiftFlags .shr .q (get s33 .r9) v 63
      (s33.oracle.bits s33.oracle.cursor) (s33.oracle.bits (s33.oracle.cursor + 1))
      (s33.oracle.bits (s33.oracle.cursor + 2)) s33.flags
    exact (((p33.write (d := .r9) (by simp [kept, sysvCalleeSaved]) v).flags (f := f) rfl).oracle
      {s33.oracle with cursor := s33.oracle.cursor + 3}).next 4
  have w33 := single (i := takeBit) ha p33 rfl (by decide) (takeBitStep s33 p33.frame.live) rfl ⟨rfl, rfl⟩
  let s40 := addResult s37 .rax (get s37 .rax) 3
  have p40 : At e s40 41 := p37.add (d := .rax) (by simp [kept, sysvCalleeSaved]) _ _
  have w37 := single (i := binReg .add .rax .rax) ha p37 rfl (by decide)
    (addStep _ _ _ p37.frame.live) rfl ⟨rfl, rfl⟩
  let s43 := addResult s40 .r10 (get s40 .r10) 3
  have p43 : At e s43 44 := p40.add (d := .r10) (by simp [kept, sysvCalleeSaved]) _ _
  have w40 := single (i := binReg .add .r10 .r10) ha p40 rfl (by decide)
    (addStep _ _ _ p40.frame.live) rfl ⟨rfl, rfl⟩
  let s46 := addResult s43 .r10 (get s43 .r9) 3
  have p46 : At e s46 47 := p43.add (d := .r10) (by simp [kept, sysvCalleeSaved]) _ _
  have w43 := single (i := binReg .add .r10 .r9) ha p43 rfl (by decide)
    (addStep _ _ _ p43.frame.live) rfl ⟨rfl, rfl⟩
  let s49 := addResult s46 .rdx (get s46 .rdx) 3
  have p49 : At e s49 50 := p46.add (d := .rdx) (by simp [kept, sysvCalleeSaved]) _ _
  have w46 := single (i := binReg .add .rdx .rdx) ha p46 rfl (by decide)
    (addStep _ _ _ p46.frame.live) rfl ⟨rfl, rfl⟩
  let s52 := next {s49 with flags := Flags.sub .q (get s49 .r10) (get s49 .r8) s49.flags} 3
  have p52 : At e s52 53 := (p49.flags (f := Flags.sub .q (get s49 .r10) (get s49 .r8) s49.flags) rfl).next 3
  have w49 := single (i := binReg .cmp .r10 .r8) ha p49 rfl (by decide)
    (cmpStep _ _ _ p49.frame.live) rfl ⟨rfl, rfl⟩
  have stem : Fragment a.preset e s s52 [31,34,38,41,44,47,50] [] :=
    w30.append (w33.append (w37.append (w40.append (w43.append (w46.append w49)))))
  have reg52 : loopRegisters s52 =
      ⟨(loopRegisters s).shifting + (loopRegisters s).shifting, trial (loopRegisters s),
        (loopRegisters s).quotient + (loopRegisters s).quotient⟩ := by
    simp (config := {decide := true}) only [s52, s49, s46, s43, s40, s37, s33, readAdd, readShift,
      loopRegisters, trial, readNext, readFlags, readOracle, readPutSame, readPutOther]
  have d52 : get s52 .r8 = get s .r8 := by
    simp (config := {decide := true}) only [s52, s49, s46, s43, s40, s37, s33, readAdd, readShift,
      readNext, readFlags, readOracle, readPutOther]
  have n52 : get s52 .rcx = addr left := by
    simp (config := {decide := true}) only [s52, s49, s46, s43, s40, s37, s33, readAdd, readShift,
      readNext, readFlags, readOracle, readPutOther, counter]
  have isSmall : Cc.b.eval s52.flags = decide (trial (loopRegisters s) < get s .r8) := by
    have rem := congrArg Registers.remainder reg52
    change get s49 .r10 = _ at rem
    change get s49 .r8 = _ at d52
    change Cc.b.eval (Flags.sub .q (get s49 .r10) (get s49 .r8) s49.flags) = _
    rw [carryFlag, rem, d52]
    rfl
  have edge := branchTo (c := .b) (target := 62) ha p52 7 (by decide) (by decide)
  by_cases small : trial (loopRegisters s) < get s .r8
  · let u := {s52 with rip := e.base + addr 62}
    have pu := p52.jump 62
    have sem : step (branch .b 7) s52 = u := by rw [edge, isSmall, decide_eq_true small]; rfl
    have branchPath := single (i := branch .b 7) ha p52 rfl (by decide) sem rfl ⟨rfl, rfl⟩
    obtain ⟨t, pt, rt, dt, ct, rest⟩ := zeroRound ha pu positive bound n52
    refine ⟨t, pt, rt.trans (reg52.trans ?_), dt.trans d52, ct, ?_⟩
    · rw [round, ite_eq_left small]
    · rw [roundRows, ite_eq_left small]
      exact stem.append (branchPath.append rest)
  · let s54 := next s52 2
    have p54 : At e s54 55 := p52.next _
    have sem : step (branch .b 7) s52 = s54 := by rw [edge, isSmall, decide_eq_false small]; rfl
    have w52 := single (i := branch .b 7) ha p52 rfl (by decide) sem rfl ⟨rfl, rfl⟩
    let s57 := subResult s54 .r10 (get s54 .r8) 3
    have p57 : At e s57 58 := p54.sub (d := .r10) (by simp [kept, sysvCalleeSaved]) _ _
    have w54 := single (i := binReg .sub .r10 .r8) ha p54 rfl (by decide)
      (subStep _ _ _ p54.frame.live) rfl ⟨rfl, rfl⟩
    let s61 := addResult s57 .rdx 1 4
    have p61 : At e s61 62 := p57.add (d := .rdx) (by simp [kept, sysvCalleeSaved]) _ _
    have w57 := single (i := binImm .add .rdx 1) ha p57 rfl (by decide)
      (addOneStep _ p57.frame.live) rfl ⟨rfl, rfl⟩
    have n61 : get s61 .rcx = addr left := by
      simp (config := {decide := true}) only [s61, s57, s54, readAdd, readSub, readNext, readFlags, readPutOther, n52]
    have d61 : get s61 .r8 = get s .r8 := by
      simp (config := {decide := true}) only [s61, s57, s54, readAdd, readSub, readNext, readFlags, readPutOther, d52]
    have reg61 : loopRegisters s61 = round (get s .r8) (loopRegisters s) := by
      have rn := congrArg Registers.shifting reg52
      have rr := congrArg Registers.remainder reg52
      have rq := congrArg Registers.quotient reg52
      dsimp only [loopRegisters] at rn rr rq
      simp (config := {decide := true}) only [s61, s57, s54, readAdd, readSub, loopRegisters,
        readNext, readFlags, readPutOther, readPutSame, rn, rr, rq, d52]
      have smallRegs := small
      simp only [loopRegisters] at smallRegs
      rw [round, ite_eq_right smallRegs]
    obtain ⟨t, pt, rt, dt, ct, rest⟩ := zeroRound ha p61 positive bound n61
    refine ⟨t, pt, rt.trans reg61, dt.trans d61, ct, ?_⟩
    rw [roundRows, ite_eq_right small]
    exact stem.append (w52.append (w54.append (w57.append rest)))

theorem executeRounds {e : Env} {m : Memory} {a : Args} {s : Cpu}
    (ha : admitted e m a) (pos : At e s 31) {left : Nat} (positive : 0 < left)
    (bound : left ≤ 64) (counter : get s .rcx = addr left) :
    ∃ t : Cpu, At e t 68 ∧
      loopRegisters t = rounds (get s .r8) (loopRegisters s) left ∧ get t .r8 = get s .r8 ∧
      get t .rcx = 0 ∧ Fragment a.preset e s t (allRows (get s .r8) (loopRegisters s) left) [] := by
  induction left generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨u, pu, ru, du, cu, pre⟩ := executeRound ha pos positive bound counter
    cases k with
    | zero => exact ⟨u, pu, ru, du, cu, by simpa [allRows] using pre⟩
    | succ k =>
      have whereU : At e u 31 := pu
      have countU : get u .rcx = addr (k+1) := cu
      obtain ⟨t, pt, rt, dt, ct, post⟩ := ih whereU (by omega) (by omega) countU
      rw [du, ru] at rt post
      exact ⟨t, pt, rt, dt.trans du, ct, pre.append post⟩

end Lantern.Proofs.X86_64.lantern_seen_floors
