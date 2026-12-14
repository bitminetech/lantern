import LanternProofs.X86_64.lantern_seen_floors.Loop

namespace Lantern.Proofs.X86_64.lantern_seen_floors

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenFloors Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

def inputWords (m : Memory) (a : Args) := (addr (timeMs m a), addr (genesisMs m a), addr (durationMs m a))

def bodyRows (m : Memory) (a : Args) : List Nat :=
  [0, 2, 5, 9] ++ if timeMs m a < genesisMs m a then [] else
    [11, 18, 21] ++ if durationMs m a = 0 then [] else
      [23, 26] ++ allRows (inputWords m a).2.2
        ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64

def bodyAccess (m : Memory) (a : Args) : List DataAccess :=
  [⟨false, addr a.timeView, 8⟩, ⟨false, addr (a.timeView + 8), 8⟩] ++
    if timeMs m a < genesisMs m a then [] else [⟨false, addr (a.timeView + durationOffset), 8⟩]

private theorem exactWord (m : Memory) (b : Nat) : (addr (u64At m b)).toNat = u64At m b :=
  Nat.mod_eq_of_lt (GetCurrentSlot.u64At_lt _ _)

private theorem fitWord {b n off : Nat} (f : Fits b n) (h : off+8 ≤ n) : Fits (b+off) 8 := by
  unfold Fits at f ⊢
  omega

private theorem viewWord {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s : Cpu} (fr : Frame e.cpu s) (view : get s .rdi = addr a.timeView) (off : Nat)
    (fit : Fits (a.timeView + off) 8) :
    s.mem.readSize .q (get s .rdi + addr off) = addr (u64At m (a.timeView+off)) := by
  rw [view, ← show addr (a.timeView+off) = addr a.timeView + addr off from BitVec.ofNat_add .., fr.memory]
  exact readSize_q_eq_ofNat_u64At _ _ _ ha.2.memory fit

private theorem viewRead (s : Cpu) (r : GPR) (off bytes : Nat) :
    accessOf (load r (addr off) bytes) s = [⟨false, get s .rdi + addr off, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]

private theorem genesisRead (s : Cpu) :
    accessOf subtractGenesis s = [⟨false, get s .rdi + addr 8, 8⟩] := by
  simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, fromView, Size.bytes, get]

private def tested (s : Cpu) : Cpu :=
  next {s with
    flags := Flags.logic .q (get s .r8) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}} 3

private theorem testStep (s : Cpu) (h : Live s) : step testDuration s = tested s := by
  rw [step_test_reg_reg _ _ _ h]
  simp [tested, getReg_q, trunc_q, BitVec.and_self]

private theorem testFlag (s : Cpu) : Cc.e.eval (tested s).flags = decide (get s .r8 = 0) := by
  simp only [tested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : get s .r8 = 0
  · simp [h]
  · exact (beq_false_of_ne (show get s .r8 ≠ 0#64 from h)).trans
      (decide_eq_false (show get s .r8 ≠ 0#64 from h)).symm

private theorem bodyWord {m : Memory} {a : Args}
    (hle : genesisMs m a ≤ timeMs m a) (hd : 0 < durationMs m a) :
    (rounds (inputWords m a).2.2
      ⟨(inputWords m a).1 - (inputWords m a).2.1, 0, 0⟩ 64).quotient = addr (slot m a) := by
  have ht : (inputWords m a).1.toNat = timeMs m a := exactWord _ _
  have hg : (inputWords m a).2.1.toNat = genesisMs m a := exactWord _ _
  have hdu : (inputWords m a).2.2.toNat = durationMs m a := exactWord _ _
  apply BitVec.eq_of_toNat_eq
  rw [quotient _ _ (hdu.symm ▸ hd), BitVec.toNat_sub_of_le (by
    change (inputWords m a).2.1.toNat ≤ (inputWords m a).1.toNat
    rwa [hg, ht]), ht, hg, hdu, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (slot_fits _ _), slot_eq]

theorem executeBody (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    ∃ t : Cpu, At e t 68 ∧ get t .rdx = addr (slot m a) ∧
      Fragment a.preset e e.cpu t (bodyRows m a) (bodyAccess m a) := by
  let ws := inputWords m a
  have p0 : At e e.cpu 0 := ⟨Frame.initial e.cpu ha.2.live, by simpa only [ha.1.offset] using ha.2.pc⟩
  have pointer : get e.cpu .rdi = addr a.timeView := ha.2.argValues 0 (by simp [argsList])
  let s2 := xorZero e.cpu .rdx
  have p2 : At e s2 2 := p0.zero (by simp [kept, sysvCalleeSaved])
  have w0 := single (acs := []) (i := zero .rdx) ha p0 rfl (by decide) (zeroStep _ _ p0.frame.live) rfl ⟨rfl, rfl⟩
  have v2 : get s2 .rdi = addr a.timeView := pointer
  have v2load := viewWord ha p2.frame v2 0 (fitWord (timeFit he) (by decide))
  let s5 := next (put s2 .rax ws.1) 3
  have p5 : At e s5 5 := (p2.write (d := .rax) (by simp [kept, sysvCalleeSaved]) _).next _
  have loadT : step (load .rax 0 3) s2 = s5 := by
    rw [loadStep _ _ _ _ p2.frame.live]
    change s2.mem.readSize .q (get s2 .rdi + addr 0) = ws.1 at v2load
    rw [show (0 : Word) = addr 0 from rfl, v2load]
  have obsT : accessOf (load .rax 0 3) s2 = [⟨false, addr a.timeView, 8⟩] := by
    rw [show (0 : Word) = addr 0 from rfl, viewRead, v2]
    exact congrArg (fun p => [DataAccess.mk false p 8]) (BitVec.add_zero _)
  have w2 := single (i := load .rax 0 3) ha p2 rfl (by decide) loadT obsT ⟨rfl, rfl⟩
  have v5 : get s5 .rdi = addr a.timeView := v2
  have v5load := viewWord ha p5.frame v5 8 (fitWord (timeFit he) (by decide))
  let s9 := subResult s5 .rax ws.2.1 4
  have p9 : At e s9 9 := p5.sub (d := .rax) (by simp [kept, sysvCalleeSaved]) _ _
  have subG : step subtractGenesis s5 = s9 := by
    rw [subGenesisStep _ p5.frame.live, show (8 : Word) = addr 8 from rfl, v5load]
    rfl
  have obsG : accessOf subtractGenesis s5 = [⟨false, addr (a.timeView+8), 8⟩] := by
    rw [genesisRead, v5, show addr (a.timeView+8) = addr a.timeView + addr 8 from BitVec.ofNat_add ..]
  have w5 := single (i := subtractGenesis) ha p5 rfl (by decide) subG obsG ⟨rfl, rfl⟩
  have stem := w0.append (w2.append w5)
  have q9 : get s9 .rdx = 0 := rfl
  have dt9 : get s9 .rax = ws.1 - ws.2.1 := rfl
  have cf : Cc.b.eval s9.flags = decide (timeMs m a < genesisMs m a) := by
    have hrax : get s5 .rax = ws.1 := (readNext _ .rax 3).trans (readPutSame s2 .rax ws.1)
    change Cc.b.eval (Flags.sub .q (get s5 .rax) ws.2.1 s5.flags) = _
    rw [carryFlag, hrax, show ws.1.toNat = timeMs m a from exactWord _ _,
      show ws.2.1.toNat = genesisMs m a from exactWord _ _]
  have edge := branchTo (c := .b) (target := 68) ha p9 57 (by decide) (by decide)
  by_cases early : timeMs m a < genesisMs m a
  · let t := {s9 with rip := e.base + addr 68}
    have sem : step (branch .b 57) s9 = t := by rw [edge, cf, decide_eq_true early]; rfl
    have w9 := single (acs := []) (i := branch .b 57) ha p9 rfl (by decide) sem rfl ⟨rfl, rfl⟩
    have numeric : slot m a = 0 := by simp [slot_eq, Nat.sub_eq_zero_of_le (Nat.le_of_lt early)]
    refine ⟨t, p9.jump _, by rw [numeric]; exact q9, ?_⟩
    simpa [bodyRows, bodyAccess, early] using stem.append w9
  · let s11 := next s9 2
    have p11 : At e s11 11 := p9.next 2
    have sem : step (branch .b 57) s9 = s11 := by rw [edge, cf, decide_eq_false early]; rfl
    have w9 := single (acs := []) (i := branch .b 57) ha p9 rfl (by decide) sem rfl ⟨rfl, rfl⟩
    have v11 : get s11 .rdi = addr a.timeView := v5
    have v11load := viewWord ha p11.frame v11 durationOffset (durationFit he)
    let s18 := next (put s11 .r8 ws.2.2) 7
    have p18 : At e s18 18 := (p11.write (d := .r8) (by simp [kept, sysvCalleeSaved]) _).next _
    have loadD : step (load .r8 408 7) s11 = s18 := by
      rw [loadStep _ _ _ _ p11.frame.live, show (408 : Word) = addr durationOffset from rfl, v11load]
      rfl
    have obsD : accessOf (load .r8 408 7) s11 = [⟨false, addr (a.timeView+durationOffset), 8⟩] := by
      rw [show (408 : Word) = addr durationOffset from rfl, viewRead, v11,
        show addr (a.timeView+durationOffset) = addr a.timeView + addr durationOffset from BitVec.ofNat_add ..]
    have w11 := single (i := load .r8 408 7) ha p11 rfl (by decide) loadD obsD ⟨rfl, rfl⟩
    let s21 := tested s18
    have p21 : At e s21 21 := ((p18.flags
      (f := Flags.logic .q (get s18 .r8) (s18.oracle.bits s18.oracle.cursor) s18.flags) rfl).oracle
      {s18.oracle with cursor := s18.oracle.cursor + 1}).next 3
    have w18 := single (acs := []) (i := testDuration) ha p18 rfl (by decide) (testStep _ p18.frame.live) rfl ⟨rfl, rfl⟩
    have front := stem.append (w9.append (w11.append w18))
    have d18 : get s18 .r8 = ws.2.2 := (readNext _ .r8 7).trans (readPutSame s11 .r8 ws.2.2)
    have copyThroughTest (g : GPR) : get s21 g = get s18 g := by
      unfold s21 tested
      simp only [readNext, readOracle, readFlags]
    have copyThroughRead (g : GPR) (different : g ≠ .r8) : get s18 g = get s9 g := by
      unfold s18
      rw [readNext, readPutOther _ _ _ _ different, readNext]
    have d21 : get s21 .r8 = ws.2.2 := (copyThroughTest _).trans d18
    have q21 : get s21 .rdx = 0 :=
      (copyThroughTest _).trans ((copyThroughRead _ (by decide)).trans q9)
    have dt21 : get s21 .rax = ws.1 - ws.2.1 :=
      (copyThroughTest _).trans ((copyThroughRead _ (by decide)).trans dt9)
    have wordD : ws.2.2.toNat = durationMs m a :=
      exactWord m (a.timeView + durationOffset)
    have nz : get s18 .r8 = 0 ↔ durationMs m a = 0 := by
      rw [d18]
      constructor
      · intro eq
        exact wordD.symm.trans (congrArg BitVec.toNat eq)
      · intro eq
        apply BitVec.eq_of_toNat_eq
        exact wordD.trans eq
    have zf : Cc.e.eval s21.flags = decide (durationMs m a = 0) := by
      simp only [s21, testFlag, nz]
    have edgeD := branchTo (c := .e) (target := 68) ha p21 45 (by decide) (by decide)
    by_cases div0 : durationMs m a = 0
    · let t := {s21 with rip := e.base + addr 68}
      have semD : step (branch .e 45) s21 = t := by rw [edgeD, zf, decide_eq_true div0]; rfl
      have w21 := single (acs := []) (i := branch .e 45) ha p21 rfl (by decide) semD rfl ⟨rfl, rfl⟩
      have numeric : slot m a = 0 := by simp [slot_eq, div0]
      refine ⟨t, p21.jump _, by rw [numeric]; exact q21, ?_⟩
      simpa [bodyRows, bodyAccess, early, div0] using front.append w21
    · let s23 := next s21 2
      have p23 : At e s23 23 := p21.next 2
      have semD : step (branch .e 45) s21 = s23 := by rw [edgeD, zf, decide_eq_false div0]; rfl
      have w21 := single (acs := []) (i := branch .e 45) ha p21 rfl (by decide) semD rfl ⟨rfl, rfl⟩
      let s25 := xorClear s23 .r10
      have p25 : At e s25 26 := p23.clear (by simp [kept, sysvCalleeSaved])
      have w23 := single (acs := []) (i := clear .r10) ha p23 rfl (by decide) (clearStep _ _ p23.frame.live) rfl ⟨rfl, rfl⟩
      let s30 := next (put s25 .rcx 64) 5
      have p30 : At e s30 31 := (p25.write (d := .rcx) (by simp [kept, sysvCalleeSaved]) _).next _
      have w25 := single (acs := []) (i := movCount) ha p25 rfl (by decide) (countStep _ p25.frame.live) rfl ⟨rfl, rfl⟩
      have cmd : get s30 .rcx = addr 64 := (readNext _ .rcx 5).trans (readPutSame s25 .rcx 64)
      have later (g : GPR) (h₁ : g ≠ .rcx) (h₂ : g ≠ .r10) : get s30 g = get s21 g := by
        unfold s30 s25 xorClear s23
        simp only [readNext, readPutOther _ _ _ _ h₁, readOracle, readFlags, readPutOther _ _ _ _ h₂]
      have zeroRest : get s30 .r10 = 0 := by
        unfold s30 s25 xorClear
        simp (discharger := decide) only [readNext, readPutOther, readOracle, readFlags, readPutSame]
        exact readPutSame s23 .r10 0
      have regs : loopRegisters s30 = ⟨ws.1 - ws.2.1, 0, 0⟩ := by
        apply Registers.mk.injEq .. |>.mpr
        exact ⟨(later _ (by decide) (by decide)).trans dt21, zeroRest,
          (later _ (by decide) (by decide)).trans q21⟩
      have divd : get s30 .r8 = ws.2.2 := (later _ (by decide) (by decide)).trans d21
      obtain ⟨t, pt, val, _, _, tail⟩ := executeRounds ha p30 (by decide : 0 < 64) (by decide) cmd
      rw [regs, divd] at val tail
      have v := (congrArg Registers.quotient val).trans (bodyWord (m := m) (a := a) (by omega) (by omega))
      refine ⟨t, pt, v, ?_⟩
      simpa [bodyRows, bodyAccess, early, div0] using front.append (w21.append (w23.append (w25.append tail)))

end Lantern.Proofs.X86_64.lantern_seen_floors
