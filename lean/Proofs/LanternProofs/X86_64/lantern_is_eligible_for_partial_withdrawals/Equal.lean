import LanternReference.IsEligibleForPartialWithdrawals
import LanternModels.X86_64.lantern_is_eligible_for_partial_withdrawalsImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_is_eligible_for_partial_withdrawals` (`fork` object, 37 bytes,
presets `mainnet` and `minimal`, forks `electra`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_is_eligible_for_partial_withdrawals

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_is_eligible_for_partial_withdrawals
open Lantern.Reference
open Lantern.Reference.IsEligibleForPartialWithdrawals
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IsEligibleForPartialWithdrawals.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

private abbrev i0 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i2 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x70#64 }) (.imm 0xffffffffffffffff#64), 5⟩
private abbrev i7 : Instr := ⟨.jcc .ne 0x16#64, 2⟩
private abbrev i9 : Instr := ⟨.mov .q (.reg .rcx) (.imm 0x773594000#64), 10⟩
private abbrev i19 : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x50#64 }) (.reg .rcx), 4⟩
private abbrev i23 : Instr := ⟨.jcc .b 0x6#64, 2⟩
private abbrev i25 : Instr := ⟨.bin .cmp .q (.mem { base := some .rsi }) (.reg .rcx), 3⟩
private abbrev i28 : Instr := ⟨.setcc .a (.reg .rax), 3⟩
private abbrev i31 : Instr := ⟨.mov .q (.mem { base := some .rdx }) (.reg .rax), 3⟩
private abbrev i34 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private abbrev i36 : Instr := ⟨.ret, 1⟩

def instrAt (off : Nat) : Option Instr :=
  match off with
  | 0  => some i0
  | 2  => some i2
  | 7  => some i7
  | 9  => some i9
  | 19 => some i19
  | 23 => some i23
  | 25 => some i25
  | 28 => some i28
  | 31 => some i31
  | 34 => some i34
  | 36 => some i36
  | _  => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop := HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 37 := by decide

private theorem step_cmp_mem_reg (sz : Size) (ea : Ea) (r : GPR) (len : Nat) (s : Cpu)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .cmp sz (.mem ea) (.reg r), len⟩ s =
      { s with
        flags := Flags.sub sz (s.mem.readSize sz (ea.addr s (s.rip + BitVec.ofNat 64 len)))
          (s.getReg sz r) s.flags,
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Operand.isMem, hl, wellFormed2,
    Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip]

private theorem step_setcc_reg (c : Cc) (r : GPR) (len : Nat) (s : Cpu) (h : Live s) :
    X86.step ⟨.setcc c (.reg r), len⟩ s =
      { s with
        regs := s.regs.set r (Value.writeView .b (s.regs.get r) (if c.eval s.flags then 1 else 0)),
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, stopped_of_live h, Op.lockIllegal, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

private theorem subCF_q_eq (x y : Val) : Flags.subCF .q x y = decide (x.toNat < y.toNat) := by
  rw [Flags.subCF, uval_q, uval_q]

private theorem value_isZero_q (v : Val) : Value.isZero .q v = decide (v = 0#64) := by
  unfold Value.isZero
  rw [trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq]

private theorem cc_e_sub_q (x y : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q]
  change Value.isZero .q (x - y) = decide (x = y)
  rw [value_isZero_q]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  exact ⟨fun h => by bv_omega, fun h => by rw [h, BitVec.sub_self]⟩

private theorem cc_ne_sub_q (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  have h : Cc.eval .ne (Flags.sub .q x y f) = !(Cc.eval .e (Flags.sub .q x y f)) := rfl
  rw [h, cc_e_sub_q]
  cases hxy : decide (x = y)
  · simp only [decide_eq_false_iff_not] at hxy; simp [hxy]
  · simp only [decide_eq_true_eq] at hxy; simp [hxy]

private theorem cc_b_sub_q (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, subCF_q_eq]

private theorem cc_a_sub_q (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, trunc_q, subCF_q_eq]
  change (!decide (x.toNat < y.toNat) && !(Value.isZero .q (x - y))) = decide (y.toNat < x.toNat)
  have hzero : Value.isZero .q (x - y) = decide (x = y) := by
    rw [value_isZero_q]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => by bv_omega, fun h => by rw [h, BitVec.sub_self]⟩
  rw [hzero]
  by_cases hlt : y.toNat < x.toNat
  · have h1 : ¬(x.toNat < y.toNat) := by omega
    have h2 : x ≠ y := fun heq => by rw [heq] at hlt; omega
    simp [hlt, h1, h2]
  · simp only [hlt, decide_false]
    by_cases hlt2 : x.toNat < y.toNat
    · simp [hlt2]
    · have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
      simp [hxy]

private def addrList8 (base : Nat) : List Lantern.Reference.Address :=
  (List.range 8).map fun j => addr base + BitVec.ofNat 64 j

private theorem addrList8_within {base len : Nat} (hfit : Fits base len)
    {off : Nat} (hoff : off + 8 ≤ len) :
    ∀ p ∈ addrList8 (base + off), Within base len p := by
  intro p hp
  simp only [addrList8, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  rw [addr_add_nat (base + off) j (by unfold Fits at hfit; omega)]
  unfold Within
  have hlt : base + off + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem readSize_eq_of_agree (m1 m2 : Mem) (a : Val)
    (h : ∀ j < 8, m1.read (a + BitVec.ofNat 64 j) = m2.read (a + BitVec.ofNat 64 j)) :
    m1.readSize .q a = m2.readSize .q a := by
  have hN : ∀ n ≤ 8, ∀ off, (∀ j < n, m1.read (a + BitVec.ofNat 64 (off + j)) =
      m2.read (a + BitVec.ofNat 64 (off + j))) →
      m1.readN (a + BitVec.ofNat 64 off) n = m2.readN (a + BitVec.ofNat 64 off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have ih' := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hsub (j + 1) (by omega))
      have hadd1 : a + BitVec.ofNat 64 off + 1 = a + BitVec.ofNat 64 (off + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
      simp only [Mem.readN, hadd1, ih', h0]
  simpa [Mem.readSize, Size.bytes] using hN 8 (by decide) 0 (by simpa using h)

private theorem tail_exec (e : Env) (m : Memory) (a : Args)
    (hOutFits : Fits a.out 8) (hImg : HasImage e)
    (hAdm : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hBnd : e.bound = spec.stackBound .x86_64 m a)
    (sPre : Cpu) (outVal : Val)
    (hLivePre : Live sPre)
    (hRipPre : sPre.rip = e.base + BitVec.ofNat 64 31)
    (hMemPre : sPre.mem = e.cpu.mem)
    (hRaxPre : sPre.regs.get .rax = outVal)
    (hRdxPre : sPre.regs.get .rdx = addr a.out)
    (hRspPre : sPre.regs.get .rsp = e.cpu.regs.get .rsp)
    (hCSPre : ∀ g ∈ sysvCalleeSaved, sPre.regs.get g = e.cpu.regs.get g)
    (hDfPre : sPre.flags.df = false) :
    ∃ tail final,
      Run e.fetch sPre tail final ∧
      closes 0 tail = true ∧
      tail.length = 3 ∧
      (∀ x ∈ observe sPre (tail.map Prod.snd), isCall x.2 = false) ∧
      (∀ x ∈ observe sPre (tail.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = 8) ∧
      dataBytes e false (observe sPre (tail.map Prod.snd)) = [] ∧
      dataBytes e true (observe sPre (tail.map Prod.snd)) = addrList8 a.out ∧
      (final.regs.get .rax).toNat = Status.OK ∧
      (∀ p, final.mem.read p = (e.cpu.mem.writeN (addr a.out) outVal 8).read p) ∧
      Returned e final := by
  obtain ⟨hTextSize, hFetchEq, hLoadProp, _, _⟩ := hImg
  have hLoad : bytesLoaded bytes0 e.base e.cpu.mem := hLoadProp ▸ hAdm.loaded
  have hBndEq : e.bound = 8 := by rw [hBnd]; rfl
  have hf31 : e.fetch sPre = some i31 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base sPre 31 i31
    · rw [hMemPre]; exact hLoad
    · exact hRipPre
    · rfl
    · change 31 + 3 ≤ _; rw [bytes0_size]; omega
  obtain ⟨s34, hs34_raw⟩ : ∃ s34, s34 = X86.step i31 sPre := ⟨_, rfl⟩
  have hs34 : s34 = { sPre with
      mem := e.cpu.mem.writeN (addr a.out) outVal 8,
      rip := e.base + BitVec.ofNat 64 34 } := by
    rw [hs34_raw]
    rw [step_mov_mem_reg .q _ .rax hLivePre rfl]
    have hEa : Ea.addr { base := some .rdx } sPre (sPre.rip + BitVec.ofNat 64 3) = addr a.out := by
      simp [Ea.addr, Ea.offset, hRdxPre]
    have hRip34 : sPre.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 34 := by
      rw [hRipPre, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa, hRip34, hMemPre, getReg_q, hRaxPre]
    rfl
  have hLive34 : Live s34 := by change s34.ms = none; rw [hs34]; exact hLivePre
  have hLoad34 : bytesLoaded bytes0 e.base s34.mem := by
    refine ⟨hLoad.1, fun ⟨k, hk⟩ => ⟨(hLoad.2 ⟨k, hk⟩).1, ?_⟩⟩
    rw [hs34]
    have hk37 : k < 37 := by rw [← bytes0_size]; exact hk
    have hNotOut : ¬Within a.out 8 (e.base + BitVec.ofNat 64 k) := by
      intro hw
      exact hAdm.dataApart (e.base + BitVec.ofNat 64 k) hw (by
        show (e.base + BitVec.ofNat 64 k - e.base).toNat < e.textSize
        have := hLoad.1
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), hTextSize]
        exact hk)
    rw [writeN_read_outside_within _ _ 8 a.out hOutFits _ hNotOut]
    exact (hLoad.2 ⟨k, hk⟩).2
  have hf34 : e.fetch s34 = some i34 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base s34 34 i34
    · exact hLoad34
    · rw [hs34]
    · rfl
    · change 34 + 2 ≤ _; rw [bytes0_size]; omega
  obtain ⟨s36, hs36_raw⟩ : ∃ s36, s36 = X86.step i34 s34 := ⟨_, rfl⟩
  have hs36 : s36 = { s34 with
      regs := s34.regs.set .rax 0#64,
      flags := Flags.logic .d 0#64 (s34.oracle.bits s34.oracle.cursor) s34.flags,
      oracle := { s34.oracle with cursor := s34.oracle.cursor + 1 },
      rip := e.base + BitVec.ofNat 64 36 } := by
    rw [hs36_raw]
    rw [step_xor_reg_reg .d .rax .rax hLive34]
    have hRip36 : s34.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 36 := by
      rw [hs34, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp only [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip36]
  have hLive36 : Live s36 := by change s36.ms = none; rw [hs36]; exact hLive34
  have hf36 : e.fetch s36 = some i36 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base s36 36 i36
    · rw [hs36]; exact hLoad34
    · rw [hs36]
    · rfl
    · change 36 + 1 ≤ _; rw [bytes0_size]; omega
  obtain ⟨sFin, hsFin_raw⟩ : ∃ sFin, sFin = X86.step i36 s36 := ⟨_, rfl⟩
  have hRsp36 : s36.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs36, Regs.get_set_ne _ _ _ _ (by decide), hs34, hRspPre]
  have hMem36 : s36.mem = e.cpu.mem.writeN (addr a.out) outVal 8 := by rw [hs36, hs34]
  have hRetSlot : (e.cpu.mem.writeN (addr a.out) outVal 8).readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    apply readSize_eq_of_agree
    intro j hj
    have hStk : Lantern.Proofs.X86_64.Contract.stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold Lantern.Proofs.X86_64.Contract.stack stackLow
      rw [hBndEq]
      have hsub : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
          (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 j := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    have hNotW : ¬Within a.out 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) :=
      (hAdm.stackApart _ hStk).2.2
    exact writeN_read_outside_within _ _ 8 a.out hOutFits _ hNotW
  have hsFin : sFin = { s36.setReg .q .rsp (s36.regs.get .rsp + 8) with
      rip := s36.mem.readSize .q (s36.regs.get .rsp) } := by
    rw [hsFin_raw]
    exact step_ret_taken hLive36 (by
      change canonical (s36.mem.readSize .q (s36.regs.get .rsp)) = true
      rw [hMem36, hRsp36, hRetSlot]
      exact hAdm.returnCanonical)
  have hRun : Run e.fetch sPre [(sPre.rip, i31), (s34.rip, i34), (s36.rip, i36)] sFin := by
    refine .step hLivePre hf31 ?_
    rw [← hs34_raw]
    refine .step hLive34 hf34 ?_
    rw [← hs36_raw]
    refine .step hLive36 hf36 ?_
    rw [← hsFin_raw]
    exact .nil sFin
  have hClose : closes 0 [(sPre.rip, i31), (s34.rip, i34), (s36.rip, i36)] = true := by
    simp [closes, isReturn, isCall]
  have hRetAcc := ret_accesses_filtered e s36 i36 rfl (by rw [hBndEq]; omega) (by rw [hBndEq]; decide) hRsp36
  have hObs : observe sPre ([(sPre.rip, i31), (s34.rip, i34), (s36.rip, i36)].map Prod.snd) =
      [(sPre, i31), (s34, i34), (s36, i36)] := by
    simp only [List.map, observe, ← hs34_raw, ← hs36_raw]
  have hAcc31 : accessOf i31 sPre = [⟨true, addr a.out, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRdxPre]
  have hAcc34 : accessOf i34 s34 = [] := by
    simp [accessOf, dataAccesses, operandAccess]
  have hReads : dataBytes e false [(sPre, i31), (s34, i34), (s36, i36)] = [] := by
    unfold dataBytes accessList
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAcc31, hAcc34]
    exact hRetAcc.1
  have hWrites : dataBytes e true [(sPre, i31), (s34, i34), (s36, i36)] = addrList8 a.out := by
    unfold dataBytes accessList
    have hAcc36 : accessOf i36 s36 = [⟨false, s36.regs.get .rsp, 8⟩] := by
      simp [accessOf, dataAccesses]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAcc31, hAcc34, hAcc36]
    change (addrList8 a.out).filter _ = addrList8 a.out
    rw [List.filter_eq_self.mpr]
    intro p hp
    have hW : writable m a p := addrList8_within hOutFits (Nat.le_refl 8) p hp
    have hNotCode : ¬code e p := hAdm.dataApart _ hW
    have hNotStack : ¬Lantern.Proofs.X86_64.Contract.stack e p := fun hs =>
      (hAdm.stackApart _ hs).2.2 hW
    simp [hNotCode, hNotStack]
  have hSub8 : ∀ r, r = e.cpu.regs.get .rsp → (e.cpu.regs.get .rsp + 8 - r).toNat = 8 := by
    intro r hr; subst hr
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; rfl
  refine ⟨_, sFin, hRun, hClose, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [hObs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  · intro x hx
    simp only [hObs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hSub8 _ hRspPre
    · exact hSub8 _ (by rw [hs34, hRspPre])
    · exact hSub8 _ hRsp36
  · rw [hObs]; exact hReads
  · rw [hObs]; exact hWrites
  · have hRaxFin : sFin.regs.get .rax = 0#64 := by
      rw [hsFin]
      simp only [Cpu.setReg, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rax)]
      rw [hs36]
      rfl
    rw [hRaxFin]; rfl
  · intro p
    rw [hsFin, Cpu.setReg, hs36, hs34]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsFin]; change s36.mem.readSize .q (s36.regs.get .rsp) = _
      rw [hMem36, hRsp36, hRetSlot]
    · rw [hsFin]; simp [Cpu.setReg, hRsp36]
    · intro g hg
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hneRax : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hneRsp : g ≠ .rsp := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hsFin, Cpu.setReg, Regs.get_set_ne _ _ _ _ hneRsp.symm, hs36,
        Regs.get_set_ne _ _ _ _ hneRax.symm, hs34]
      exact hCSPre g (by simp [sysvCalleeSaved, hg])
    · rw [hsFin, Cpu.setReg, hs36, hs34]; exact hDfPre

private theorem exec_raw (e : Env) (m : Memory) (a : Args)
    (hEnt : spec.entry m a) (hImg : HasImage e)
    (hAdm : Admissible (argsList a) (readable m a) (writable m a) e m)
    (hBnd : e.bound = spec.stackBound .x86_64 m a) :
    ∃ trace final,
      Run e.fetch e.cpu trace final ∧
      closes 0 trace = true ∧
      let run := project e final trace
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a run ∧
      Returned e final ∧
      (u64At m (a.validator + 112) ≠ 2 ^ 64 - 1 →
        run.reads = (addrList8 (a.validator + 112)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 6) ∧
      (u64At m (a.validator + 112) = 2 ^ 64 - 1 → u64At m (a.validator + 80) < 32000000000 →
        run.reads = (addrList8 (a.validator + 112) ++ addrList8 (a.validator + 80)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 9) ∧
      (u64At m (a.validator + 112) = 2 ^ 64 - 1 → 32000000000 ≤ u64At m (a.validator + 80) →
        run.reads = (addrList8 (a.validator + 112) ++ addrList8 (a.validator + 80) ++ addrList8 a.balance).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) ∧
        run.writes = addrList8 a.out ∧
        run.calls = [] ∧
        run.stack = 8 ∧
        run.steps = 11) := by
  obtain ⟨_, _, hValFits, _, hBalFits, _, hOutFits, _, _⟩ := hEnt
  obtain ⟨hTextSize, hFetchEq, hLoadProp, hEntryOff, hValProp⟩ := hImg
  have hImg' : HasImage e := ⟨hTextSize, hFetchEq, hLoadProp, hEntryOff, hValProp⟩
  have hLoad : bytesLoaded bytes0 e.base e.cpu.mem := hLoadProp ▸ hAdm.loaded
  have hMem : ∀ p, e.cpu.mem.read p = m p := hAdm.memory
  have hArg0 : e.cpu.regs.get .rdi = addr a.validator := by
    have hv := hAdm.argValues 0 (by simp [argsList])
    simpa [sysvArgRegs, argsList] using hv
  have hArg1 : e.cpu.regs.get .rsi = addr a.balance := by
    have hv := hAdm.argValues 1 (by simp [argsList])
    simpa [sysvArgRegs, argsList] using hv
  have hArg2 : e.cpu.regs.get .rdx = addr a.out := by
    have hv := hAdm.argValues 2 (by simp [argsList])
    simpa [sysvArgRegs, argsList] using hv
  have hRip0 : e.cpu.rip = e.base := by
    rw [hAdm.pc, hEntryOff]; simp
  have hValFits' : a.validator + 128 ≤ 2 ^ 64 := hValFits
  have hBalFits' : a.balance + 8 ≤ 2 ^ 64 := hBalFits
  have hFits112 : Fits (a.validator + 112) 8 := by unfold Fits; omega
  have hFits80 : Fits (a.validator + 80) 8 := by unfold Fits; omega
  have hAddr112 : addr a.validator + 0x70#64 = addr (a.validator + 112) := by
    simpa [show (0x70 : Nat) = 112 by decide] using
      addr_add_nat a.validator 112 (by omega)
  have hAddr80 : addr a.validator + 0x50#64 = addr (a.validator + 80) := by
    simpa [show (0x50 : Nat) = 80 by decide] using
      addr_add_nat a.validator 80 (by omega)
  have hSub8 : ∀ r, r = e.cpu.regs.get .rsp → (e.cpu.regs.get .rsp + 8 - r).toNat = 8 := by
    intro r hr; subst hr
    have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
    rw [this]; rfl
  have mkGuar : ∀ (final : Cpu) (outVal : Val) (obs : List (Cpu × Instr)) (stepsN : Nat)
      (hStatus : (final.regs.get .rax).toNat = Status.OK)
      (hMemFin : ∀ p, final.mem.read p = (e.cpu.mem.writeN (addr a.out) outVal 8).read p)
      (hOutVal : outVal = (if eligibleBool m a then 1#64 else 0#64))
      (hReadsSub : ∀ p ∈ dataBytes e false obs, readable m a p)
      (hWritesEq : dataBytes e true obs = addrList8 a.out)
      (hCallsNil : calls e obs = [])
      (hStack8 : stackUse e obs = 8)
      (hStepsLe : stepsN ≤ 11),
      spec.Guarantees .x86_64 stepBound (Lantern.Proofs.X86_64.Contract.stack e) m a
        { status := (final.regs.get .rax).toNat
          after := final.mem.read
          reads := dataBytes e false obs
          writes := dataBytes e true obs
          calls := calls e obs
          effects := []
          stack := stackUse e obs
          steps := stepsN } := by
    intro final outVal obs stepsN hStatus hMemFin hOutVal hReadsSub hWritesEq hCallsNil hStack8 hStepsLe
    have hAfterOut : HoldsU64 final.mem.read a.out (if eligibleBool m a then 1 else 0) := by
      refine ⟨by split <;> decide, ?_⟩
      unfold u64At
      have hCongr : readLE final.mem.read a.out 8 =
          readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) a.out 8 := by
        have hbyte : ∀ p, byteAt final.mem.read p =
            byteAt (fun q => (e.cpu.mem.writeN (addr a.out) outVal 8).read q) p := fun p => by
          simp [byteAt, hMemFin]
        clear hStatus hReadsSub hWritesEq hCallsNil hStack8 hStepsLe hOutVal
        suffices ∀ w q, readLE final.mem.read q w =
            readLE (fun p => (e.cpu.mem.writeN (addr a.out) outVal 8).read p) q w from this 8 a.out
        intro w
        induction w with
        | zero => intro _; rfl
        | succ w ih => intro q; simp only [readLE, hbyte q, ih (q + 1)]
      rw [hCongr, readLE_writeN e.cpu.mem a.out 8 outVal hOutFits (by decide), hOutVal]
      split <;> decide
    refine
      { result := ⟨hStatus, hAfterOut⟩
        writes := fun p hp => by
          rw [hWritesEq] at hp
          exact Or.inl (addrList8_within hOutFits (Nat.le_refl 8) p hp)
        reads := fun p hp => Or.inl (hReadsSub p hp)
        unchanged := fun p hw _ _ => by
          change final.mem.read p = m p
          rw [hMemFin p, writeN_read_outside_within _ _ 8 a.out hOutFits p hw, hMem p]
        rollback := fun hne => absurd hStatus hne
        noFailedEffects := fun hne => absurd hStatus hne
        calls := fun c hc => by rw [hCallsNil] at hc; cases hc
        stack := by change stackUse e obs ≤ 8; rw [hStack8]; omega
        steps := hStepsLe
        effects := rfl }
  -- Step 0: xor %eax, %eax at 0
  have hLive0 : Live e.cpu := hAdm.live
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hLoad (by rw [hRip0]; simp) rfl
      (by rw [bytes0_size]; decide)
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rax 0#64,
      flags := Flags.logic .d 0#64 (e.cpu.oracle.bits e.cpu.oracle.cursor) e.cpu.flags,
      oracle := { e.cpu.oracle with cursor := e.cpu.oracle.cursor + 1 },
      rip := e.base + BitVec.ofNat 64 2 } := by
    rw [hs1_raw]
    rw [step_xor_reg_reg .d .rax .rax hLive0]
    have hRip1 : e.cpu.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 2 := by rw [hRip0]
    simp only [Cpu.getReg, Value.trunc, BitVec.xor_self, BitVec.zero_and, Value.writeView, hRip1]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hMem1 : s1.mem = e.cpu.mem := by rw [hs1]
  have hRdi1 : s1.regs.get .rdi = addr a.validator := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide), hArg0]
  have hRsi1 : s1.regs.get .rsi = addr a.balance := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide), hArg1]
  have hRdx1 : s1.regs.get .rdx = addr a.out := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide), hArg2]
  have hRax1 : s1.regs.get .rax = 0#64 := by rw [hs1]; simp [Regs.get, Regs.set]
  have hRsp1 : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1, Regs.get_set_ne _ _ _ _ (by decide)]
  have hCS1 : ∀ g ∈ sysvCalleeSaved, s1.regs.get g = e.cpu.regs.get g := fun g hg => by
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    have hne : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs1, Regs.get_set_ne _ _ _ _ hne.symm]
  have hDf1 : s1.flags.df = false := by rw [hs1]; exact hAdm.direction
  -- Step 1: cmpq $-1, 0x70(%rdi) at 2
  have hf1 : e.fetch s1 = some i2 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base s1 2 i2 (hMem1 ▸ hLoad) (by rw [hs1]) rfl
      (by rw [bytes0_size]; decide)
  let exitVal := e.cpu.mem.readSize .q (addr (a.validator + 112))
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i2 s1 := ⟨_, rfl⟩
  have hs2 : s2 = { s1 with
      flags := Flags.sub .q exitVal 0xffffffffffffffff#64 s1.flags,
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs2_raw]
    rw [step_cmp_mem_imm .q _ 0xffffffffffffffff#64 hLive1 rfl, trunc_q]
    have hEa1 : Ea.addr { base := some .rdi, disp := 0x70#64 } s1 (s1.rip + BitVec.ofNat 64 5) =
        addr (a.validator + 112) := by
      simp [Ea.addr, Ea.offset, hRdi1, hAddr112]
    have hRip2 : s1.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 7 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hMem1, hEa1, hRip2]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hMem2 : s2.mem = e.cpu.mem := by rw [hs2, hMem1]
  have hRdi2 : s2.regs.get .rdi = addr a.validator := by rw [hs2, hRdi1]
  have hRsi2 : s2.regs.get .rsi = addr a.balance := by rw [hs2, hRsi1]
  have hRdx2 : s2.regs.get .rdx = addr a.out := by rw [hs2, hRdx1]
  have hRax2 : s2.regs.get .rax = 0#64 := by rw [hs2, hRax1]
  have hRsp2 : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2, hRsp1]
  have hCS2 : ∀ g ∈ sysvCalleeSaved, s2.regs.get g = e.cpu.regs.get g := fun g hg => by
    rw [hs2]; exact hCS1 g hg
  have hDf2 : s2.flags.df = false := by rw [hs2]; exact hDf1
  -- Step 2: jne +0x16 at 7 (target 31)
  have hf2 : e.fetch s2 = some i7 := by
    rw [hFetchEq]
    apply fetchAt_of_loaded bytes0 instrAt e.base s2 7 i7 (hMem2 ▸ hLoad) (by rw [hs2]) rfl
      (by rw [bytes0_size]; decide)
  have hExitNat : exitVal.toNat = u64At m (a.validator + 112) :=
    readSize_q_u64At e.cpu.mem m (a.validator + 112) hMem hFits112
  have hFarNat : (0xffffffffffffffff#64 : Val).toNat = 2 ^ 64 - 1 := by decide
  have hAcc0 : accessOf i0 e.cpu = [] := by simp [accessOf, dataAccesses, operandAccess]
  have hAcc1 : accessOf i2 s1 = [⟨false, addr (a.validator + 112), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRdi1, hAddr112]
  have hAcc2 : accessOf i7 s2 = [] := by simp [accessOf, dataAccesses]
  by_cases hExitEq : u64At m (a.validator + 112) = 2 ^ 64 - 1
  · -- exit_epoch == FAR_FUTURE_EPOCH: jne not taken -> 9
    have hExitBv : exitVal = 0xffffffffffffffff#64 :=
      BitVec.eq_of_toNat_eq (by rw [hExitNat, hFarNat, hExitEq])
    have hCc2 : Cc.eval .ne s2.flags = false := by
      rw [hs2, cc_ne_sub_q, hExitBv]; decide
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 9 } := by
      rw [hs3_raw]
      have hCan : canonical (e.base + BitVec.ofNat 64 31) = true :=
        bytesLoaded_canonical_at hLoad 31 (by rw [bytes0_size]; decide)
      have hJmp : s2.rip + BitVec.ofNat 64 2 + 0x16#64 = e.base + BitVec.ofNat 64 31 := by
        rw [hs2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      have hFall : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 9 := by
        rw [hs2, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [step_jcc .ne 0x16#64 hLive2 (fun _ => by rw [hJmp]; exact hCan), hCc2]
      simp [hFall]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hMem3 : s3.mem = e.cpu.mem := by rw [hs3, hMem2]
    have hRdi3 : s3.regs.get .rdi = addr a.validator := by rw [hs3, hRdi2]
    have hRsi3 : s3.regs.get .rsi = addr a.balance := by rw [hs3, hRsi2]
    have hRdx3 : s3.regs.get .rdx = addr a.out := by rw [hs3, hRdx2]
    have hRax3 : s3.regs.get .rax = 0#64 := by rw [hs3, hRax2]
    have hRsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3, hRsp2]
    have hCS3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3]; exact hCS2 g hg
    have hDf3 : s3.flags.df = false := by rw [hs3]; exact hDf2
    -- Step 3: movabsq $0x773594000, %rcx at 9
    have hf3 : e.fetch s3 = some i9 := by
      rw [hFetchEq]
      apply fetchAt_of_loaded bytes0 instrAt e.base s3 9 i9 (hMem3 ▸ hLoad) (by rw [hs3]) rfl
        (by rw [bytes0_size]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    have hs4 : s4 = { s3 with
        regs := s3.regs.set .rcx 0x773594000#64,
        rip := e.base + BitVec.ofNat 64 19 } := by
      rw [hs4_raw]
      rw [step_mov_reg_imm .q .rcx 0x773594000#64 hLive3]
      have hRip4 : s3.rip + BitVec.ofNat 64 10 = e.base + BitVec.ofNat 64 19 := by
        rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [trunc_q, Value.writeView_q, hRip4]
    have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
    have hMem4 : s4.mem = e.cpu.mem := by rw [hs4, hMem3]
    have hRdi4 : s4.regs.get .rdi = addr a.validator := by
      rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hRdi3]
    have hRsi4 : s4.regs.get .rsi = addr a.balance := by
      rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hRsi3]
    have hRdx4 : s4.regs.get .rdx = addr a.out := by
      rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hRdx3]
    have hRax4 : s4.regs.get .rax = 0#64 := by
      rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hRax3]
    have hRcx4 : s4.regs.get .rcx = 0x773594000#64 := by
      rw [hs4]; simp [Regs.get, Regs.set]
    have hRsp4 : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
      rw [hs4, Regs.get_set_ne _ _ _ _ (by decide), hRsp3]
    have hCS4 : ∀ g ∈ sysvCalleeSaved, s4.regs.get g = e.cpu.regs.get g := fun g hg => by
      simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
      have hne : g ≠ .rcx := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hs4, Regs.get_set_ne _ _ _ _ hne.symm]; exact hCS3 g (by simp [sysvCalleeSaved, hg])
    have hDf4 : s4.flags.df = false := by rw [hs4]; exact hDf3
    -- Step 4: cmpq %rcx, 0x50(%rdi) at 19
    have hf4 : e.fetch s4 = some i19 := by
      rw [hFetchEq]
      apply fetchAt_of_loaded bytes0 instrAt e.base s4 19 i19 (hMem4 ▸ hLoad) (by rw [hs4]) rfl
        (by rw [bytes0_size]; decide)
    let effVal := e.cpu.mem.readSize .q (addr (a.validator + 80))
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4 with
        flags := Flags.sub .q effVal 0x773594000#64 s4.flags,
        rip := e.base + BitVec.ofNat 64 23 } := by
      rw [hs5_raw]
      rw [step_cmp_mem_reg .q _ .rcx 4 s4 hLive4 rfl]
      have hEa4 : Ea.addr { base := some .rdi, disp := 0x50#64 } s4 (s4.rip + BitVec.ofNat 64 4) =
          addr (a.validator + 80) := by
        simp [Ea.addr, Ea.offset, hRdi4, hAddr80]
      have hRip5 : s4.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 23 := by
        rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hMem4, hEa4, getReg_q, hRcx4, hRip5]
    have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hLive4
    have hMem5 : s5.mem = e.cpu.mem := by rw [hs5, hMem4]
    have hRsi5 : s5.regs.get .rsi = addr a.balance := by rw [hs5, hRsi4]
    have hRdx5 : s5.regs.get .rdx = addr a.out := by rw [hs5, hRdx4]
    have hRax5 : s5.regs.get .rax = 0#64 := by rw [hs5, hRax4]
    have hRcx5 : s5.regs.get .rcx = 0x773594000#64 := by rw [hs5, hRcx4]
    have hRsp5 : s5.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs5, hRsp4]
    have hCS5 : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs5]; exact hCS4 g hg
    have hDf5 : s5.flags.df = false := by rw [hs5]; exact hDf4
    -- Step 5: jb +0x6 at 23 (target 31)
    have hf5 : e.fetch s5 = some i23 := by
      rw [hFetchEq]
      apply fetchAt_of_loaded bytes0 instrAt e.base s5 23 i23 (hMem5 ▸ hLoad) (by rw [hs5]) rfl
        (by rw [bytes0_size]; decide)
    have hEffNat : effVal.toNat = u64At m (a.validator + 80) :=
      readSize_q_u64At e.cpu.mem m (a.validator + 80) hMem hFits80
    have hMinActNat : (0x773594000#64 : Val).toNat = 32000000000 := by decide
    have hAcc3 : accessOf i9 s3 = [] := by simp [accessOf, dataAccesses, operandAccess]
    have hAcc4 : accessOf i19 s4 = [⟨false, addr (a.validator + 80), 8⟩] := by
      simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRdi4, hAddr80]
    have hAcc5 : accessOf i23 s5 = [] := by simp [accessOf, dataAccesses]
    by_cases hEffGe : 32000000000 ≤ u64At m (a.validator + 80)
    · -- effective_balance >= MIN_ACTIVATION_BALANCE: jb not taken -> 25
      have hCc5 : Cc.eval .b s5.flags = false := by
        rw [hs5, cc_b_sub_q, hEffNat, hMinActNat]
        exact decide_eq_false (by omega)
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
      have hs6 : s6 = { s5 with rip := e.base + BitVec.ofNat 64 25 } := by
        rw [hs6_raw]
        have hCan : canonical (e.base + BitVec.ofNat 64 31) = true :=
          bytesLoaded_canonical_at hLoad 31 (by rw [bytes0_size]; decide)
        have hJmp : s5.rip + BitVec.ofNat 64 2 + 0x6#64 = e.base + BitVec.ofNat 64 31 := by
          rw [hs5, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        have hFall : s5.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 25 := by
          rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [step_jcc .b 0x6#64 hLive5 (fun _ => by rw [hJmp]; exact hCan), hCc5]
        simp [hFall]
      have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
      have hMem6 : s6.mem = e.cpu.mem := by rw [hs6, hMem5]
      have hRsi6 : s6.regs.get .rsi = addr a.balance := by rw [hs6, hRsi5]
      have hRdx6 : s6.regs.get .rdx = addr a.out := by rw [hs6, hRdx5]
      have hRax6 : s6.regs.get .rax = 0#64 := by rw [hs6, hRax5]
      have hRcx6 : s6.regs.get .rcx = 0x773594000#64 := by rw [hs6, hRcx5]
      have hRsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6, hRsp5]
      have hCS6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs6]; exact hCS5 g hg
      have hDf6 : s6.flags.df = false := by rw [hs6]; exact hDf5
      -- Step 6: cmpq %rcx, (%rsi) at 25
      have hf6 : e.fetch s6 = some i25 := by
        rw [hFetchEq]
        apply fetchAt_of_loaded bytes0 instrAt e.base s6 25 i25 (hMem6 ▸ hLoad) (by rw [hs6]) rfl
          (by rw [bytes0_size]; decide)
      let balVal := e.cpu.mem.readSize .q (addr a.balance)
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i25 s6 := ⟨_, rfl⟩
      have hs7 : s7 = { s6 with
          flags := Flags.sub .q balVal 0x773594000#64 s6.flags,
          rip := e.base + BitVec.ofNat 64 28 } := by
        rw [hs7_raw]
        rw [step_cmp_mem_reg .q _ .rcx 3 s6 hLive6 rfl]
        have hEa6 : Ea.addr { base := some .rsi } s6 (s6.rip + BitVec.ofNat 64 3) = addr a.balance := by
          simp [Ea.addr, Ea.offset, hRsi6]
        have hRip7 : s6.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 28 := by
          rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hMem6, hEa6, getReg_q, hRcx6, hRip7]
      have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
      have hMem7 : s7.mem = e.cpu.mem := by rw [hs7, hMem6]
      have hRdx7 : s7.regs.get .rdx = addr a.out := by rw [hs7, hRdx6]
      have hRax7 : s7.regs.get .rax = 0#64 := by rw [hs7, hRax6]
      have hRsp7 : s7.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs7, hRsp6]
      have hCS7 : ∀ g ∈ sysvCalleeSaved, s7.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs7]; exact hCS6 g hg
      have hDf7 : s7.flags.df = false := by rw [hs7]; exact hDf6
      -- Step 7: seta %al at 28
      have hf7 : e.fetch s7 = some i28 := by
        rw [hFetchEq]
        apply fetchAt_of_loaded bytes0 instrAt e.base s7 28 i28 (hMem7 ▸ hLoad) (by rw [hs7]) rfl
          (by rw [bytes0_size]; decide)
      let outVal : Val := if eligibleBool m a then 1#64 else 0#64
      have hBalNat : balVal.toNat = u64At m a.balance :=
        readSize_q_u64At e.cpu.mem m a.balance hMem hBalFits
      have hSetEq : Cc.eval .a s7.flags = eligibleBool m a := by
        rw [hs7, cc_a_sub_q, hBalNat, hMinActNat, eligibleBool_eq,
          decide_eq_true hExitEq, decide_eq_true hEffGe]
        simp
      obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i28 s7 := ⟨_, rfl⟩
      have hWriteView : Value.writeView .b 0#64 (if eligibleBool m a then 1 else 0) = outVal := by
        dsimp only [outVal]; cases eligibleBool m a <;> decide
      have hs8 : s8 = { s7 with
          regs := s7.regs.set .rax outVal,
          rip := e.base + BitVec.ofNat 64 31 } := by
        rw [hs8_raw]
        rw [step_setcc_reg .a .rax 3 s7 hLive7, hRax7, hSetEq, hWriteView]
        have hRip8 : s7.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 31 := by
          rw [hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hRip8]
      have hLive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hLive7
      have hMem8 : s8.mem = e.cpu.mem := by rw [hs8, hMem7]
      have hRax8 : s8.regs.get .rax = outVal := by rw [hs8]; simp [Regs.get, Regs.set]
      have hRdx8 : s8.regs.get .rdx = addr a.out := by
        rw [hs8, Regs.get_set_ne _ _ _ _ (by decide), hRdx7]
      have hRsp8 : s8.regs.get .rsp = e.cpu.regs.get .rsp := by
        rw [hs8, Regs.get_set_ne _ _ _ _ (by decide), hRsp7]
      have hCS8 : ∀ g ∈ sysvCalleeSaved, s8.regs.get g = e.cpu.regs.get g := fun g hg => by
        simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
        have hne : g ≠ .rax := by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs8, Regs.get_set_ne _ _ _ _ hne.symm]; exact hCS7 g (by simp [sysvCalleeSaved, hg])
      have hDf8 : s8.flags.df = false := by rw [hs8]; exact hDf7
      obtain ⟨tail, final, hTailRun, hTailClose, hTailLen, hTailNoCall, hTailStk,
        hTailReads, hTailWrites, hTailStatus, hTailMem, hTailRet⟩ :=
        tail_exec e m a hOutFits hImg' hAdm hBnd s8 outVal hLive8 (by rw [hs8]) hMem8 hRax8 hRdx8 hRsp8 hCS8 hDf8
      let pfx : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7), (s3.rip, i9),
         (s4.rip, i19), (s5.rip, i23), (s6.rip, i25), (s7.rip, i28)]
      have hPfxRun : Run e.fetch e.cpu pfx s8 := by
        refine .step hLive0 hf0 ?_
        rw [← hs1_raw]; refine .step hLive1 hf1 ?_
        rw [← hs2_raw]; refine .step hLive2 hf2 ?_
        rw [← hs3_raw]; refine .step hLive3 hf3 ?_
        rw [← hs4_raw]; refine .step hLive4 hf4 ?_
        rw [← hs5_raw]; refine .step hLive5 hf5 ?_
        rw [← hs6_raw]; refine .step hLive6 hf6 ?_
        rw [← hs7_raw]; refine .step hLive7 hf7 ?_
        rw [← hs8_raw]; exact .nil s8
      have hFullRun : Run e.fetch e.cpu (pfx ++ tail) final := hPfxRun.append hTailRun
      have hFullClose : closes 0 (pfx ++ tail) = true := by
        simpa [pfx, closes, isReturn, isCall] using hTailClose
      have hObsPfx : observe e.cpu (pfx.map Prod.snd) =
          [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9),
           (s4, i19), (s5, i23), (s6, i25), (s7, i28)] := by
        simp only [pfx, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw,
          ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hObsAll : observe e.cpu ((pfx ++ tail).map Prod.snd) =
          [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9),
           (s4, i19), (s5, i23), (s6, i25), (s7, i28)] ++ observe s8 (tail.map Prod.snd) := by
        rw [List.map_append, observe_append, hObsPfx, run_foldl_eq hPfxRun]
      have hAcc6 : accessOf i25 s6 = [⟨false, addr a.balance, 8⟩] := by
        simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hRsi6]
      have hAcc7 : accessOf i28 s7 = [] := by simp [accessOf, dataAccesses, operandAccess]
      have hReadsAll : dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)) =
          (addrList8 (a.validator + 112) ++ addrList8 (a.validator + 80) ++ addrList8 a.balance).filter
            (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
        rw [hObsAll, dataBytes_append, hTailReads, List.append_nil]
        unfold dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6, hAcc7]
        rfl
      have hWritesPfx : dataBytes e true [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9),
          (s4, i19), (s5, i23), (s6, i25), (s7, i28)] = [] := by
        unfold dataBytes accessList
        simp [hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5, hAcc6, hAcc7]
      have hWritesAll : dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd)) = addrList8 a.out := by
        rw [hObsAll, dataBytes_append, hWritesPfx, hTailWrites, List.nil_append]
      have hCallsPfx : calls e [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9),
          (s4, i19), (s5, i23), (s6, i25), (s7, i28)] = [] := by
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hCallsAll : calls e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = [] := by
        rw [hObsAll, calls_append, hCallsPfx, calls_eq_nil_of_no_call e _ hTailNoCall]; rfl
      have hStackAll : stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = 8 := by
        apply stackUse_eq_of_const
        · intro x hx
          rw [hObsAll, List.mem_append] at hx
          rcases hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hSub8 _ rfl
            · exact hSub8 _ hRsp1
            · exact hSub8 _ hRsp2
            · exact hSub8 _ hRsp3
            · exact hSub8 _ hRsp4
            · exact hSub8 _ hRsp5
            · exact hSub8 _ hRsp6
            · exact hSub8 _ hRsp7
          · exact hTailStk x hx
        · rw [hObsAll]; simp
      have hStepsAll : (pfx ++ tail).length = 11 := by simp [pfx, hTailLen]
      have hReadsSub : ∀ p ∈ dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)), readable m a p := by
        intro p hp
        rw [hReadsAll] at hp
        have hp' := (List.mem_filter.mp hp).1
        simp only [List.mem_append] at hp'
        rcases hp' with (hp112 | hp80) | hpBal
        · exact Or.inl (addrList8_within hValFits (by decide) p hp112)
        · exact Or.inl (addrList8_within hValFits (by decide) p hp80)
        · exact Or.inr (addrList8_within hBalFits (off := 0) (by decide) p hpBal)
      refine ⟨pfx ++ tail, final, hFullRun, hFullClose, ?_, hTailRet, ?_, ?_, ?_⟩
      · exact mkGuar final outVal (observe e.cpu ((pfx ++ tail).map Prod.snd))
          (pfx ++ tail).length hTailStatus hTailMem rfl hReadsSub hWritesAll hCallsAll hStackAll (by omega)
      · intro hne; exact absurd hExitEq hne
      · intro _ hlt; omega
      · intro _ _
        dsimp only [project]
        exact ⟨hReadsAll, hWritesAll, hCallsAll, hStackAll, hStepsAll⟩
    · -- effective_balance < MIN_ACTIVATION_BALANCE: jb taken -> 31 with rax = 0
      have hEffLt : u64At m (a.validator + 80) < 32000000000 := by omega
      have hCc5 : Cc.eval .b s5.flags = true := by
        rw [hs5, cc_b_sub_q, hEffNat, hMinActNat]
        exact decide_eq_true hEffLt
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i23 s5 := ⟨_, rfl⟩
      have hs6 : s6 = { s5 with rip := e.base + BitVec.ofNat 64 31 } := by
        rw [hs6_raw]
        have hCan : canonical (e.base + BitVec.ofNat 64 31) = true :=
          bytesLoaded_canonical_at hLoad 31 (by rw [bytes0_size]; decide)
        have hJmp : s5.rip + BitVec.ofNat 64 2 + 0x6#64 = e.base + BitVec.ofNat 64 31 := by
          rw [hs5, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        rw [step_jcc .b 0x6#64 hLive5 (fun _ => by rw [hJmp]; exact hCan), hCc5]
        simp [hJmp]
      have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
      have hMem6 : s6.mem = e.cpu.mem := by rw [hs6, hMem5]
      have hRax6 : s6.regs.get .rax = 0#64 := by rw [hs6, hRax5]
      have hRdx6 : s6.regs.get .rdx = addr a.out := by rw [hs6, hRdx5]
      have hRsp6 : s6.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs6, hRsp5]
      have hCS6 : ∀ g ∈ sysvCalleeSaved, s6.regs.get g = e.cpu.regs.get g := fun g hg => by
        rw [hs6]; exact hCS5 g hg
      have hDf6 : s6.flags.df = false := by rw [hs6]; exact hDf5
      have hEligFalse : eligibleBool m a = false := by
        rw [eligibleBool_eq, decide_eq_false (by omega : ¬(32000000000 ≤ u64At m (a.validator + 80)))]
        simp
      obtain ⟨tail, final, hTailRun, hTailClose, hTailLen, hTailNoCall, hTailStk,
        hTailReads, hTailWrites, hTailStatus, hTailMem, hTailRet⟩ :=
        tail_exec e m a hOutFits hImg' hAdm hBnd s6 0#64 hLive6 (by rw [hs6]) hMem6 hRax6 hRdx6 hRsp6 hCS6 hDf6
      let pfx : List (Val × Instr) :=
        [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7), (s3.rip, i9), (s4.rip, i19), (s5.rip, i23)]
      have hPfxRun : Run e.fetch e.cpu pfx s6 := by
        refine .step hLive0 hf0 ?_
        rw [← hs1_raw]; refine .step hLive1 hf1 ?_
        rw [← hs2_raw]; refine .step hLive2 hf2 ?_
        rw [← hs3_raw]; refine .step hLive3 hf3 ?_
        rw [← hs4_raw]; refine .step hLive4 hf4 ?_
        rw [← hs5_raw]; refine .step hLive5 hf5 ?_
        rw [← hs6_raw]; exact .nil s6
      have hFullRun : Run e.fetch e.cpu (pfx ++ tail) final := hPfxRun.append hTailRun
      have hFullClose : closes 0 (pfx ++ tail) = true := by
        simpa [pfx, closes, isReturn, isCall] using hTailClose
      have hObsPfx : observe e.cpu (pfx.map Prod.snd) =
          [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9), (s4, i19), (s5, i23)] := by
        simp only [pfx, List.map, observe, ← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw]
      have hObsAll : observe e.cpu ((pfx ++ tail).map Prod.snd) =
          [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9), (s4, i19), (s5, i23)] ++ observe s6 (tail.map Prod.snd) := by
        rw [List.map_append, observe_append, hObsPfx, run_foldl_eq hPfxRun]
      have hReadsAll : dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)) =
          (addrList8 (a.validator + 112) ++ addrList8 (a.validator + 80)).filter
            (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
        rw [hObsAll, dataBytes_append, hTailReads, List.append_nil]
        unfold dataBytes accessList
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5]
        rfl
      have hWritesPfx : dataBytes e true [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9), (s4, i19), (s5, i23)] = [] := by
        unfold dataBytes accessList
        simp [hAcc0, hAcc1, hAcc2, hAcc3, hAcc4, hAcc5]
      have hWritesAll : dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd)) = addrList8 a.out := by
        rw [hObsAll, dataBytes_append, hWritesPfx, hTailWrites, List.nil_append]
      have hCallsPfx : calls e [(e.cpu, i0), (s1, i2), (s2, i7), (s3, i9), (s4, i19), (s5, i23)] = [] := by
        apply calls_eq_nil_of_no_call
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have hCallsAll : calls e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = [] := by
        rw [hObsAll, calls_append, hCallsPfx, calls_eq_nil_of_no_call e _ hTailNoCall]; rfl
      have hStackAll : stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = 8 := by
        apply stackUse_eq_of_const
        · intro x hx
          rw [hObsAll, List.mem_append] at hx
          rcases hx with hx | hx
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hSub8 _ rfl
            · exact hSub8 _ hRsp1
            · exact hSub8 _ hRsp2
            · exact hSub8 _ hRsp3
            · exact hSub8 _ hRsp4
            · exact hSub8 _ hRsp5
          · exact hTailStk x hx
        · rw [hObsAll]; simp
      have hStepsAll : (pfx ++ tail).length = 9 := by simp [pfx, hTailLen]
      have hReadsSub : ∀ p ∈ dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)), readable m a p := by
        intro p hp
        rw [hReadsAll] at hp
        have hp' := (List.mem_filter.mp hp).1
        simp only [List.mem_append] at hp'
        rcases hp' with hp112 | hp80
        · exact Or.inl (addrList8_within hValFits (by decide) p hp112)
        · exact Or.inl (addrList8_within hValFits (by decide) p hp80)
      refine ⟨pfx ++ tail, final, hFullRun, hFullClose, ?_, hTailRet, ?_, ?_, ?_⟩
      · exact mkGuar final 0#64 (observe e.cpu ((pfx ++ tail).map Prod.snd))
          (pfx ++ tail).length hTailStatus hTailMem (by simp [hEligFalse])
          hReadsSub hWritesAll hCallsAll hStackAll (by omega)
      · intro hne; exact absurd hExitEq hne
      · intro _ _
        dsimp only [project]
        exact ⟨hReadsAll, hWritesAll, hCallsAll, hStackAll, hStepsAll⟩
      · intro _ hge; omega
  · -- exit_epoch != FAR_FUTURE_EPOCH: jne taken -> 31 with rax = 0
    have hCc2 : Cc.eval .ne s2.flags = true := by
      rw [hs2, cc_ne_sub_q]
      refine decide_eq_true (fun heq => hExitEq ?_)
      have ht := congrArg BitVec.toNat heq
      rwa [hExitNat, hFarNat] at ht
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 31 } := by
      rw [hs3_raw]
      have hCan : canonical (e.base + BitVec.ofNat 64 31) = true :=
        bytesLoaded_canonical_at hLoad 31 (by rw [bytes0_size]; decide)
      have hJmp : s2.rip + BitVec.ofNat 64 2 + 0x16#64 = e.base + BitVec.ofNat 64 31 := by
        rw [hs2, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rw [step_jcc .ne 0x16#64 hLive2 (fun _ => by rw [hJmp]; exact hCan), hCc2]
      simp [hJmp]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hMem3 : s3.mem = e.cpu.mem := by rw [hs3, hMem2]
    have hRax3 : s3.regs.get .rax = 0#64 := by rw [hs3, hRax2]
    have hRdx3 : s3.regs.get .rdx = addr a.out := by rw [hs3, hRdx2]
    have hRsp3 : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3, hRsp2]
    have hCS3 : ∀ g ∈ sysvCalleeSaved, s3.regs.get g = e.cpu.regs.get g := fun g hg => by
      rw [hs3]; exact hCS2 g hg
    have hDf3 : s3.flags.df = false := by rw [hs3]; exact hDf2
    have hEligFalse : eligibleBool m a = false := by
      rw [eligibleBool_eq, decide_eq_false hExitEq]
      simp
    obtain ⟨tail, final, hTailRun, hTailClose, hTailLen, hTailNoCall, hTailStk,
      hTailReads, hTailWrites, hTailStatus, hTailMem, hTailRet⟩ :=
      tail_exec e m a hOutFits hImg' hAdm hBnd s3 0#64 hLive3 (by rw [hs3]) hMem3 hRax3 hRdx3 hRsp3 hCS3 hDf3
    let pfx : List (Val × Instr) := [(e.cpu.rip, i0), (s1.rip, i2), (s2.rip, i7)]
    have hPfxRun : Run e.fetch e.cpu pfx s3 := by
      refine .step hLive0 hf0 ?_
      rw [← hs1_raw]; refine .step hLive1 hf1 ?_
      rw [← hs2_raw]; refine .step hLive2 hf2 ?_
      rw [← hs3_raw]; exact .nil s3
    have hFullRun : Run e.fetch e.cpu (pfx ++ tail) final := hPfxRun.append hTailRun
    have hFullClose : closes 0 (pfx ++ tail) = true := by
      simpa [pfx, closes, isReturn, isCall] using hTailClose
    have hObsPfx : observe e.cpu (pfx.map Prod.snd) = [(e.cpu, i0), (s1, i2), (s2, i7)] := by
      simp only [pfx, List.map, observe, ← hs1_raw, ← hs2_raw]
    have hObsAll : observe e.cpu ((pfx ++ tail).map Prod.snd) =
        [(e.cpu, i0), (s1, i2), (s2, i7)] ++ observe s3 (tail.map Prod.snd) := by
      rw [List.map_append, observe_append, hObsPfx, run_foldl_eq hPfxRun]
    have hReadsAll : dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)) =
        (addrList8 (a.validator + 112)).filter
          (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e p) && !decide (code e p)) := by
      rw [hObsAll, dataBytes_append, hTailReads, List.append_nil]
      unfold dataBytes accessList
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hAcc0, hAcc1, hAcc2]
      rfl
    have hWritesPfx : dataBytes e true [(e.cpu, i0), (s1, i2), (s2, i7)] = [] := by
      unfold dataBytes accessList
      simp [hAcc0, hAcc1, hAcc2]
    have hWritesAll : dataBytes e true (observe e.cpu ((pfx ++ tail).map Prod.snd)) = addrList8 a.out := by
      rw [hObsAll, dataBytes_append, hWritesPfx, hTailWrites, List.nil_append]
    have hCallsPfx : calls e [(e.cpu, i0), (s1, i2), (s2, i7)] = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> rfl
    have hCallsAll : calls e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = [] := by
      rw [hObsAll, calls_append, hCallsPfx, calls_eq_nil_of_no_call e _ hTailNoCall]; rfl
    have hStackAll : stackUse e (observe e.cpu ((pfx ++ tail).map Prod.snd)) = 8 := by
      apply stackUse_eq_of_const
      · intro x hx
        rw [hObsAll, List.mem_append] at hx
        rcases hx with hx | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact hSub8 _ rfl
          · exact hSub8 _ hRsp1
          · exact hSub8 _ hRsp2
        · exact hTailStk x hx
      · rw [hObsAll]; simp
    have hStepsAll : (pfx ++ tail).length = 6 := by simp [pfx, hTailLen]
    have hReadsSub : ∀ p ∈ dataBytes e false (observe e.cpu ((pfx ++ tail).map Prod.snd)), readable m a p := by
      intro p hp
      rw [hReadsAll] at hp
      exact Or.inl (addrList8_within hValFits (by decide) p (List.mem_filter.mp hp).1)
    refine ⟨pfx ++ tail, final, hFullRun, hFullClose, ?_, hTailRet, ?_, ?_, ?_⟩
    · exact mkGuar final 0#64 (observe e.cpu ((pfx ++ tail).map Prod.snd))
        (pfx ++ tail).length hTailStatus hTailMem (by simp [hEligFalse])
        hReadsSub hWritesAll hCallsAll hStackAll (by omega)
    · intro _
      dsimp only [project]
      exact ⟨hReadsAll, hWritesAll, hCallsAll, hStackAll, hStepsAll⟩
    · intro heq; exact absurd heq hExitEq
    · intro heq; exact absurd heq hExitEq

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hEnt ⟨hFix, hAdm, hBnd⟩
  obtain ⟨trace, final, hRun, hClose, hGuar, hRet, _⟩ := exec_raw e m a hEnt hFix hAdm hBnd
  refine ⟨⟨final, _, trace, hRun, hClose, rfl⟩, ?_⟩
  rintro f' run' ⟨t', htRun, htClose, rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique htRun htClose hRun hClose
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hEnt₁ hEnt₂ ⟨hFix₁, hAdm₁, hBnd₁⟩
    ⟨hFix₂, hAdm₂, hBnd₂⟩ hPub hAgree ⟨t₁, hr₁, hc₁, heq₁⟩ ⟨t₂, hr₂, hc₂, heq₂⟩
  subst heq₁; subst heq₂
  obtain ⟨tr₁, fn₁, hRun₁, hCl₁, _, _, hBr1a, hBr1b, hBr1c⟩ := exec_raw e₁ m₁ a hEnt₁ hFix₁ hAdm₁ hBnd₁
  obtain ⟨tr₂, fn₂, hRun₂, hCl₂, _, _, hBr2a, hBr2b, hBr2c⟩ := exec_raw e₂ m₂ a hEnt₂ hFix₂ hAdm₂ hBnd₂
  obtain ⟨rfl, rfl⟩ := closes_unique hr₁ hc₁ hRun₁ hCl₁
  obtain ⟨rfl, rfl⟩ := closes_unique hr₂ hc₂ hRun₂ hCl₂
  obtain ⟨_, _, hValFits, _, _, _, _, _, _⟩ := hEnt₁
  have hValFits' : a.validator + 128 ≤ 2 ^ 64 := hValFits
  have hReadValU64 : ∀ off, off + 8 ≤ 128 → u64At m₁ (a.validator + off) = u64At m₂ (a.validator + off) := by
    intro off hoff
    have hbytes : ∀ w idx, off + idx + w ≤ 128 →
        readLE m₁ (a.validator + (off + idx)) w = readLE m₂ (a.validator + (off + idx)) w := by
      intro w
      induction w with
      | zero => intro _ _; rfl
      | succ w ih =>
        intro idx hbound
        have hp : readable m₁ a (addr (a.validator + (off + idx))) := by
          left; unfold Within
          have hnat : (addr (a.validator + (off + idx))).toNat = a.validator + (off + idx) := by
            simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a.validator + (off + idx) < 2 ^ 64)]
          rw [hnat]; omega
        have hb := hAgree _ hp (by simp [Lantern.Reference.IsEligibleForPartialWithdrawals.spec])
        simp only [readLE, byteAt, hb]
        rw [Nat.add_assoc, show off + idx + 1 = off + (idx + 1) by omega, ih (idx + 1) (by omega)]
    exact hbytes 8 0 (by omega)
  have hSame112 : u64At m₁ (a.validator + 112) = u64At m₂ (a.validator + 112) :=
    hReadValU64 112 (by decide)
  have hSame80 : u64At m₁ (a.validator + 80) = u64At m₂ (a.validator + 80) :=
    hReadValU64 80 (by decide)
  change Lantern.Proofs.X86_64.Contract.Env at e₁ e₂
  obtain ⟨hBase, hText, _, hBound, _, hRsp, _⟩ := hPub
  have hFilterEq : ∀ (L : List Lantern.Reference.Address),
      L.filter (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) && !decide (code e₁ p)) =
      L.filter (fun p => !decide (Lantern.Proofs.X86_64.Contract.stack e₂ p) && !decide (code e₂ p)) := by
    intro L
    apply List.filter_congr
    intro p _
    have hs : decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) =
        decide (Lantern.Proofs.X86_64.Contract.stack e₂ p) := by
      have hiff : Lantern.Proofs.X86_64.Contract.stack e₁ p ↔ Lantern.Proofs.X86_64.Contract.stack e₂ p := by
        simp [Lantern.Proofs.X86_64.Contract.stack, stackLow, hRsp, hBound]
      cases h1 : decide (Lantern.Proofs.X86_64.Contract.stack e₁ p) <;>
        cases h2 : decide (Lantern.Proofs.X86_64.Contract.stack e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    have hc : decide (code e₁ p) = decide (code e₂ p) := by
      have hiff : code e₁ p ↔ code e₂ p := by simp [code, hBase, hText]
      cases h1 : decide (code e₁ p) <;> cases h2 : decide (code e₂ p)
      · rfl
      · exact absurd (hiff.mpr (of_decide_eq_true h2)) (of_decide_eq_false h1)
      · exact absurd (hiff.mp (of_decide_eq_true h1)) (of_decide_eq_false h2)
      · rfl
    rw [hs, hc]
  by_cases h112 : u64At m₁ (a.validator + 112) = 2 ^ 64 - 1
  · have h112' : u64At m₂ (a.validator + 112) = 2 ^ 64 - 1 := by rw [← hSame112]; exact h112
    by_cases h80 : 32000000000 ≤ u64At m₁ (a.validator + 80)
    · have h80' : 32000000000 ≤ u64At m₂ (a.validator + 80) := by rw [← hSame80]; exact h80
      obtain ⟨hrd1, hwr1, hcl1, _, hsp1⟩ := hBr1c h112 h80
      obtain ⟨hrd2, hwr2, hcl2, _, hsp2⟩ := hBr2c h112' h80'
      refine ⟨?_, hwr1.trans hwr2.symm, hcl1.trans hcl2.symm, rfl, hsp1.trans hsp2.symm⟩
      rw [hrd1, hrd2]; exact hFilterEq _
    · have h80lt : u64At m₁ (a.validator + 80) < 32000000000 := by omega
      have h80lt' : u64At m₂ (a.validator + 80) < 32000000000 := by rw [← hSame80]; exact h80lt
      obtain ⟨hrd1, hwr1, hcl1, _, hsp1⟩ := hBr1b h112 h80lt
      obtain ⟨hrd2, hwr2, hcl2, _, hsp2⟩ := hBr2b h112' h80lt'
      refine ⟨?_, hwr1.trans hwr2.symm, hcl1.trans hcl2.symm, rfl, hsp1.trans hsp2.symm⟩
      rw [hrd1, hrd2]; exact hFilterEq _
  · have h112' : u64At m₂ (a.validator + 112) ≠ 2 ^ 64 - 1 := by rw [← hSame112]; exact h112
    obtain ⟨hrd1, hwr1, hcl1, _, hsp1⟩ := hBr1a h112
    obtain ⟨hrd2, hwr2, hcl2, _, hsp2⟩ := hBr2a h112'
    refine ⟨?_, hwr1.trans hwr2.symm, hcl1.trans hcl2.symm, rfl, hsp1.trans hsp2.symm⟩
    rw [hrd1, hrd2]; exact hFilterEq _

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.mainnet, .electra, 0x20000, 0x30000, 0x40000⟩
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let mem : Mem := mkCodeMem base bytes0
  let cpu : Cpu :=
    { regs := (((({} : Regs).set .rsp rsp).set .rdi (addr a.validator)).set .rsi (addr a.balance)).set .rdx (addr a.out)
      rip := base
      flags := {}
      mem := mem }
  let auth : Lantern.Reference.Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.out 8 p ∨ (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes0.size }
  let e : Env :=
    { base := base
      textSize := bytes0.size
      fetch := fetchAt bytes0 instrAt base
      loaded := bytesLoaded bytes0 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes0 base mem := mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  refine ⟨e, mem.read, a, ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
  · refine ⟨rfl, by decide, by unfold Fits; simp [a], by decide, by unfold Fits; simp [a],
      by decide, by unfold Fits; simp [a], ?_, ?_⟩
    · unfold Apart; simp [a]
    · unfold Apart; simp [a]
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, cpu, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := ⟨by decide, by decide⟩
        returnCanonical := by decide
        stackApart := fun p hp => by
          have hp' : (p - (0x10008#64 + 8 - BitVec.ofNat 64 8)).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, stackLow, e, cpu, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x1000#64).toNat < 37
            bv_omega
          · rintro (hw | hw) <;> unfold Within at hw <;> simp only [a] at hw <;> bv_omega
          · change ¬Within 0x40000 8 p
            unfold Within
            bv_omega
        dataApart := fun p hp => by
          change Within 0x40000 8 p at hp
          change ¬(p - 0x1000#64).toNat < 37
          unfold Within at hp
          bv_omega
        codePerm := fun p hp => ⟨trivial, hp⟩
        stackPerm := fun p hp => ⟨trivial, Or.inr hp⟩
        readPerm := fun _ _ => trivial
        writePerm := fun p hp => ⟨trivial, Or.inl hp⟩ }

end Lantern.X86_64.lantern_is_eligible_for_partial_withdrawals
