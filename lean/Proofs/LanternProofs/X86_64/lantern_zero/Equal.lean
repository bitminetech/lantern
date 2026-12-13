import X86.Theorems
import LanternReference.Zero
import LanternModels.X86_64.lantern_zeroImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence, public-trace
non-interference, and non-vacuity proofs for `lantern_zero` (11-byte leaf).
-/
namespace Lantern.Proofs.X86_64.lantern_zero

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_zero
open Lantern.Reference
open Lantern.Reference.Zero

attribute [local irreducible] count
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 6500000
set_option maxRecDepth 4096

abbrev spec := Lantern.Reference.Zero.spec
abbrev argsList := Lantern.Reference.Zero.argsList

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  count m a + 5

private abbrev iLoad : Instr := ⟨.mov .q (.reg .rcx false)
  (.mem { base := some .rdi, index := none, disp := 0, ripRel := false }), 3⟩
private abbrev iMove : Instr := ⟨.mov .q (.reg .rdi false) (.reg .rsi false), 3⟩
private abbrev iClear : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev iRep : Instr := ⟨.repstrop .rep .stos .b, 2⟩
private abbrev iRet : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0 => some iLoad
  | 3 => some iMove
  | 6 => some iClear
  | 8 => some iRep
  | 10 => some iRet
  | _ => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def floatState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv with
    returned := fun e f => Returned e f ∧ floatState f = floatState e.cpu }

private theorem bytes0_size : bytes0.size = 11 := by decide

private theorem writeView_d_zero (v : Val) : Value.writeView .d v 0#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (Value.trunc .d 0#64).toNat = 0
  decide

private theorem readN_eq_of_pointwise (m1 m2 : Mem) (p : Val) :
    ∀ n, (∀ i < n, m1.read (p + BitVec.ofNat 64 i) = m2.read (p + BitVec.ofNat 64 i)) →
      m1.readN p n = m2.readN p n
  | 0, _ => rfl
  | n + 1, h => by
    have h0 : m1.read p = m2.read p := by simpa using h 0 (Nat.zero_lt_succ n)
    have hrest : m1.readN (p + 1) n = m2.readN (p + 1) n :=
      readN_eq_of_pointwise m1 m2 (p + 1) n fun i hi => by
        have hadd : (p + 1) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
          rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat]
          rw [Nat.add_comm]
        rw [hadd]
        exact h (i + 1) (by omega)
    unfold Mem.readN
    rw [h0, hrest]

private theorem step_iLoad (s : Cpu) (hlive : s.ms = none) :
    X86.step iLoad s =
      { s with
        regs := s.regs.set .rcx (s.mem.readSize .q (s.regs.get .rdi))
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_mem .q .rcx _ hlive rfl]
  simp [Value.writeView, Ea.addr, Ea.offset]

private theorem step_iMove (s : Cpu) (hlive : s.ms = none) :
    X86.step iMove s =
      { s with
        regs := s.regs.set .rdi (s.regs.get .rsi)
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_reg .q .rdi .rsi hlive]
  simp [getReg_q, Value.writeView]

private theorem step_iClear (s : Cpu) (hlive : s.ms = none) :
    X86.step iClear s =
      { s with
        regs := s.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2#64 } := by
  rw [step_xor_reg_reg .d .rax .rax hlive]
  have hx : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc]
  rw [hx]
  simp only [writeView_d_zero]

private theorem step_iRep_nonzero (s : Cpu) (hlive : s.ms = none)
    (hcx : s.regs.get .rcx ≠ 0#64) (hdf : s.flags.df = false) (hrax : s.regs.get .rax = 0#64) :
    X86.step iRep s =
      { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } := by
  have hrep : repApplies .rep .stos = true := rfl
  simp [X86.step, Cpu.stopped, hlive, hrep, hcx, stringIter, hdf, Size.bytes,
    Cpu.getReg, hrax, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Cpu.setReg, Cpu.setRip, RepPrefix.terminates]

private theorem step_iRep_zero (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx = 0#64) :
    X86.step iRep s = { s with rip := s.rip + 2#64 } :=
  step_repstrop_rcx_zero hlive rfl hcx

private theorem bytesLoaded_write_outside {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes0 base mem) {p : Val} (v : BitVec 8)
    (hnot : ¬((p - base).toNat < bytes0.size)) :
    bytesLoaded bytes0 base (mem.write p v) := by
  refine ⟨hload.1, fun k => ?_⟩
  have hkb := hload.2 k
  refine ⟨hkb.1, ?_⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ p := by
    intro heq
    apply hnot
    have hklt : k.val < bytes0.size := k.isLt
    have hklt64 : k.val < 2 ^ 64 := by have hsz : bytes0.size = 11 := bytes0_size; omega
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hklt64]
    exact hklt
  rw [Mem.read_write_ne _ _ _ _ hne]
  exact hkb.2

private theorem addr_add_succ (a k : Nat) (_hk : a + k + 1 ≤ 2 ^ 64) :
    addr (a + k) + 1#64 = addr (a + (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private structure LoopState (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (written rem : Nat) (s : Cpu) : Prop where
  live : s.ms = none
  rip : s.rip = e.base + 8#64
  df : s.flags.df = false
  floating : floatState s = floatState e.cpu
  rax : s.regs.get .rax = 0#64
  rdi : s.regs.get .rdi = addr (a.dst + written)
  rcx : s.regs.get .rcx = BitVec.ofNat 64 rem
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  loaded : bytesLoaded bytes0 e.base s.mem
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  zeroed : ∀ j < written, s.mem.read (addr (a.dst + j)) = 0#8
  unchanged : ∀ p, ¬Within a.dst (count m a) p → s.mem.read p = m p

private def repTrace (base : Val) : Nat → List (Val × Instr)
  | 0 => [(base + 8#64, iRep), (base + 10#64, iRet)]
  | rem + 1 => (base + 8#64, iRep) :: repTrace base rem

private theorem repTrace_length (base : Val) :
    ∀ rem, (repTrace base rem).length = rem + 2
  | 0 => rfl
  | rem + 1 => by simp [repTrace, repTrace_length base rem]

private theorem repTrace_closes (base : Val) :
    ∀ rem, closes 0 (repTrace base rem) = true
  | 0 => rfl
  | rem + 1 => by
    simp only [repTrace, closes, isReturn, isCall, Bool.false_eq_true, ↓reduceIte]
    exact repTrace_closes base rem

private theorem repLoop (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∀ rem written s, written + rem = (count m a) → LoopState e m a written rem s →
      ∃ f,
        Run e.fetch s (repTrace e.base rem) f ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.flags.df = false ∧
        f.regs.get .rax = 0 ∧
        floatState f = floatState e.cpu ∧
        (∀ j < (count m a), f.mem.read (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst (count m a) p → f.mem.read p = m p) ∧
        dataBytes e false (observe s ((repTrace e.base rem).map Prod.snd)) = [] ∧
        dataBytes e true (observe s ((repTrace e.base rem).map Prod.snd)) =
          (List.range rem).map (fun k => addr (a.dst + (written + k))) ∧
        calls e (observe s ((repTrace e.base rem).map Prod.snd)) = [] ∧
        (∀ x ∈ observe s ((repTrace e.base rem).map Prod.snd),
          x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
        accessList (observe s ((repTrace e.base rem).map Prod.snd)) =
          ((List.range rem).map fun k => ⟨true, addr (a.dst + (written + k)), 1⟩) ++
            [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
  intro rem
  induction rem with
  | zero =>
    intro written s hsum hs
    have hrem : written = (count m a) := by omega
    subst hrem
    have hcx : s.regs.get .rcx = 0#64 := hs.rcx
    have hf5 : e.fetch s = some iRep := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 8 iRep hs.loaded hs.rip rfl
        (by rw [bytes0_size]; decide) (by decide)
    let s1 := X86.step iRep s
    have hs1_eq : s1 = { s with rip := s.rip + 2#64 } := step_iRep_zero s hs.live hcx
    have hs1_rip : s1.rip = e.base + 10#64 := by
      rw [hs1_eq]; dsimp only; rw [hs.rip]; bv_omega
    have hf7 : e.fetch s1 = some iRet := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 10 iRet (by rw [hs1_eq]; exact hs.loaded)
        hs1_rip rfl (by rw [bytes0_size]; decide) (by decide)
    let f := X86.step iRet s1
    have hcan : canonical (s1.readMem .q (s1.regs.get .rsp)) = true := by
      change canonical (s1.mem.readSize .q (s1.regs.get .rsp)) = true
      rw [hs1_eq]; dsimp only
      rw [hs.rsp, hs.retSlot]
      exact hadm.returnCanonical
    have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hs.live
    have hf_eq : f = { s1.setReg .q .rsp (s1.regs.get .rsp + 8) with
        rip := s1.readMem .q (s1.regs.get .rsp) } :=
      step_ret_taken hs1_live hcan
    have hrun : Run e.fetch s (repTrace e.base 0) f := by
      rw [repTrace, ← hs.rip]
      refine .step hs.live hf5 ?_
      rw [← hs1_rip]
      exact .step hs1_live hf7 (.nil f)
    have hbound_eq : e.bound = 8 := hbound
    have hbound_le : 8 ≤ e.bound := by omega
    have hbound_lt : e.bound < 2 ^ 64 := by
      have := hadm.stackFits.2
      omega
    have hrsp_eq : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_eq]; exact hs.rsp
    have hret_filt := ret_accesses_filtered e s1 iRet rfl hbound_le hbound_lt hrsp_eq
    have hr7 : dataBytes e false (observe s1 [iRet]) = [] := by
      change dataBytes e false [(s1, iRet)] = []
      unfold dataBytes accessList
      simpa using hret_filt.1
    have hw7 : dataBytes e true (observe s1 [iRet]) = [] := by
      change dataBytes e true [(s1, iRet)] = []
      unfold dataBytes accessList
      simpa using hret_filt.2
    have hda5 : accessOf iRep s = [] := by
      simp [accessOf, dataAccesses, hcx]
    have hr_obs : dataBytes e false (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons, List.map_nil]
      change dataBytes e false ([(s, iRep)] ++ observe s1 [iRet]) = []
      rw [dataBytes_append, hr7, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hw_obs : dataBytes e true (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons, List.map_nil]
      change dataBytes e true ([(s, iRep)] ++ observe s1 [iRet]) = []
      rw [dataBytes_append, hw7, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hcalls_obs : calls e (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      change x ∈ [(s, iRep), (s1, iRet)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hrsp_obs : ∀ x ∈ observe s ((repTrace e.base 0).map Prod.snd),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro x hx
      change x ∈ [(s, iRep), (s1, iRet)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs.rsp
      · exact hrsp_eq
    refine ⟨f, hrun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr_obs, ?_, hcalls_obs, hrsp_obs, ?_⟩
    · rw [hf_eq]; dsimp only [Cpu.readMem]; rw [hs1_eq]; dsimp only; rw [hs.rsp, hs.retSlot]
    · rw [hf_eq, setReg_q_same, hrsp_eq]
    · intro g hg
      rw [hf_eq]; dsimp only [Cpu.setReg]
      have hne : .rsp ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [Regs.get_set_ne _ _ _ _ hne, hs1_eq]
      exact hs.saved g hg
    · rw [hf_eq, hs1_eq]; exact hs.df
    · rw [hf_eq, hs1_eq]
      dsimp only [Cpu.setReg]
      rw [Regs.get_set_ne _ _ _ _ (by decide)]
      exact hs.rax
    · rw [hf_eq, hs1_eq]; exact hs.floating
    · intro j hj
      rw [hf_eq, hs1_eq]; exact hs.zeroed j hj
    · intro p hp
      rw [hf_eq, hs1_eq]; exact hs.unchanged p hp
    · simpa using hw_obs
    · have hret : accessOf iRet s1 = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
        simp [accessOf, dataAccesses, hrsp_eq]
      change accessOf iRep s ++ (accessOf iRet s1 ++ []) = _
      simp [hda5, hret]
  | succ rem ih =>
    intro written s hsum hs
    have hnz : s.regs.get .rcx ≠ 0#64 := by
      rw [hs.rcx]
      have hlt : rem + 1 < 2 ^ 64 := by have hb : count m a < 2 ^ 64 := count_lt m a; omega
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#64 : Val).toNat = 0 from rfl] at this
      omega
    have hf5 : e.fetch s = some iRep := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 8 iRep hs.loaded hs.rip rfl
        (by rw [bytes0_size]; decide) (by decide)
    let s1 := X86.step iRep s
    have hs1_eq : s1 = { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := (s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64) } :=
      step_iRep_nonzero s hs.live hnz hs.df hs.rax
    have hwithin_cur : Within a.dst (count m a) (addr (a.dst + written)) := by
      unfold Within
      have hfit : a.dst + written < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
      omega
    have hnot_code : ¬((addr (a.dst + written) - e.base).toNat < bytes0.size) := by
      have h := hadm.dataApart (addr (a.dst + written)) hwithin_cur
      change ¬((addr (a.dst + written) - e.base).toNat < e.textSize) at h
      rwa [hfix.1] at h
    have hnot_stack : ¬stack e (addr (a.dst + written)) :=
      fun hstk => (hadm.stackApart _ hstk).2.2 hwithin_cur
    have hrdi_ne_rsp : ∀ k < 8, addr (a.dst + written) ≠ e.cpu.regs.get .rsp + BitVec.ofNat 64 k := by
      intro k hk heq
      have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 k) := by
        unfold stack stackLow
        have hbd : e.bound = 8 := hbound
        rw [hbd]
        have heq_sub : e.cpu.regs.get .rsp + BitVec.ofNat 64 k -
            (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) = BitVec.ofNat 64 k := by
          bv_omega
        rw [heq_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
        exact hk
      exact (hadm.stackApart _ hstk).2.2 (heq ▸ hwithin_cur)
    have hretSlot1 : s1.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
      rw [hs1_eq]; dsimp only
      rw [← hs.retSlot, hs.rdi]
      unfold Mem.readSize Size.bytes
      apply readN_eq_of_pointwise
      intro k hk
      exact Mem.read_write_ne _ _ _ _ (hrdi_ne_rsp k hk).symm
    have hfit_succ : a.dst + written + 1 ≤ 2 ^ 64 := by
      have := hent.dstFits; unfold Fits at this; omega
    have hs1_inv : LoopState e m a (written + 1) rem s1 :=
      { live := by rw [hs1_eq]; exact hs.live
        rip := by rw [hs1_eq]; exact hs.rip
        df := by rw [hs1_eq]; exact hs.df
        floating := by rw [hs1_eq]; exact hs.floating
        rax := by
          rw [hs1_eq]; dsimp only
          rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
          exact hs.rax
        rdi := by
          rw [hs1_eq]; dsimp only
          rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, hs.rdi]
          exact addr_add_succ a.dst written hfit_succ
        rcx := by
          rw [hs1_eq]; dsimp only
          rw [Regs.get_set_same, hs.rcx]
          apply BitVec.eq_of_toNat_eq
          have hlt : rem + 1 < 2 ^ 64 := by have hb : count m a < 2 ^ 64 := count_lt m a; omega
          simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
            Nat.mod_eq_of_lt (by omega : rem < 2 ^ 64)]
          omega
        rsp := by
          rw [hs1_eq]; dsimp only
          rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
          exact hs.rsp
        saved := fun g hg => by
          rw [hs1_eq]; dsimp only
          have hne1 : .rcx ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
          have hne2 : .rdi ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
          rw [Regs.get_set_ne _ _ _ _ hne1, Regs.get_set_ne _ _ _ _ hne2]
          exact hs.saved g hg
        loaded := by
          rw [hs1_eq]; dsimp only; rw [hs.rdi]
          exact bytesLoaded_write_outside hs.loaded 0#8 hnot_code
        retSlot := hretSlot1
        zeroed := fun j hj => by
          rw [hs1_eq]; dsimp only; rw [hs.rdi]
          by_cases hjw : j = written
          · subst hjw; rw [Mem.read_write_same]
          · have hne : addr (a.dst + j) ≠ addr (a.dst + written) := by
              intro heq
              have := congrArg BitVec.toNat heq
              have hj1 : a.dst + j < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
              have hj2 : a.dst + written < 2 ^ 64 := by have := hent.dstFits; unfold Fits at this; omega
              simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at this
              omega
            rw [Mem.read_write_ne _ _ _ _ hne]
            exact hs.zeroed j (by omega)
        unchanged := fun p hp => by
          rw [hs1_eq]; dsimp only; rw [hs.rdi]
          have hne : p ≠ addr (a.dst + written) := fun heq => hp (heq ▸ hwithin_cur)
          rw [Mem.read_write_ne _ _ _ _ hne]
          exact hs.unchanged p hp }
    obtain ⟨f, hrun1, hrip1, hrsp1, hsaved1, hdf1, hrax1, hfloat1, hzero1, hunch1,
      hr1, hw1, hcalls1, hrsp_obs1, hraw1⟩ := ih (written + 1) s1 (by omega) hs1_inv
    have hrun : Run e.fetch s (repTrace e.base (rem + 1)) f := by
      rw [repTrace, ← hs.rip]
      exact .step hs.live hf5 hrun1
    have hda5 : accessOf iRep s = [⟨true, addr (a.dst + written), 1⟩] := by
      simp [accessOf, dataAccesses, hnz, hs.rdi]
    have hr_obs : dataBytes e false (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons]
      change dataBytes e false ([(s, iRep)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = []
      rw [dataBytes_append, hr1, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hw_obs : dataBytes e true (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) =
        (List.range (rem + 1)).map (fun k => addr (a.dst + (written + k))) := by
      simp only [repTrace, List.map_cons]
      change dataBytes e true ([(s, iRep)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = _
      rw [dataBytes_append, hw1]
      have hhead : dataBytes e true [(s, iRep)] = [addr (a.dst + written)] := by
        have hnc : ¬code e (addr (a.dst + written)) := hadm.dataApart _ hwithin_cur
        simp [dataBytes, accessList, hda5, DataAccess.addresses, hnot_stack, hnc]
      rw [hhead, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons_append, List.nil_append]
      congr 1
      apply List.map_congr_left
      intro k _
      congr 1
      omega
    have hcalls_obs : calls e (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons]
      change calls e ([(s, iRep)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = []
      rw [calls_append, hcalls1, List.append_nil]
      simp [calls, callName]
    have hrsp_obs : ∀ x ∈ observe s ((repTrace e.base (rem + 1)).map Prod.snd),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro x hx
      simp only [repTrace, List.map_cons, observe, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs.rsp
      · exact hrsp_obs1 x hx
    have hraw : accessList (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) =
        ((List.range (rem + 1)).map fun k => ⟨true, addr (a.dst + (written + k)), 1⟩) ++
          [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
      change accessOf iRep s ++ accessList (observe s1 ((repTrace e.base rem).map Prod.snd)) = _
      rw [hda5, hraw1, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_zero, Function.comp_def, List.cons_append, List.nil_append]
      have hmap :
          ((List.range rem).map fun k =>
            (⟨true, addr (a.dst + (written + 1 + k)), 1⟩ : DataAccess)) =
          ((List.range rem).map fun k =>
            (⟨true, addr (a.dst + (written + (k + 1))), 1⟩ : DataAccess)) := by
        apply List.map_congr_left
        intro k _
        rw [show written + 1 + k = written + (k + 1) by omega]
      rw [hmap]
    exact ⟨f, hrun, hrip1, hrsp1, hsaved1, hdf1, hrax1, hfloat1, hzero1, hunch1,
      hr_obs, hw_obs, hcalls_obs, hrsp_obs, hraw⟩

/-- The retired PC and instruction pairs, including the return. -/
def fullTrace (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  [(e.base, iLoad), (e.base + 3#64, iMove), (e.base + 6#64, iClear)] ++
    repTrace e.base (count m a)

private def readAddresses (e : Env) (a : Args) : List Lantern.Reference.Address :=
  ((List.range 8).map fun k => addr a.length + BitVec.ofNat 64 k).filter
    fun p => !(decide (stack e p)) && !(decide (code e p))

private theorem initial (e : Env) (m : Memory) (a : Args) (hent : Entry m a)
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (readable m a) (writable m a) e m) :
    ∃ s1 s2 s3 : Cpu,
      Run e.fetch e.cpu [(e.base, iLoad), (e.base + 3#64, iMove), (e.base + 6#64, iClear)] s3 ∧
      LoopState e m a 0 (count m a) s3 ∧
      observe e.cpu [iLoad, iMove, iClear] = [(e.cpu, iLoad), (s1, iMove), (s2, iClear)] ∧
      s1.regs.get .rsp = e.cpu.regs.get .rsp ∧ s2.regs.get .rsp = e.cpu.regs.get .rsp := by
  have hload : bytesLoaded bytes0 e.base e.cpu.mem := hfix.2.2.1 ▸ hadm.loaded
  have hp0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hfix.2.2.2.1]
  have hrdi : e.cpu.regs.get .rdi = addr a.length := hadm.argValues 0 (by change 0 < 2; decide)
  have hrsi : e.cpu.regs.get .rsi = addr a.dst := hadm.argValues 1 (by change 1 < 2; decide)
  have hvalue : e.cpu.mem.readSize .q (e.cpu.regs.get .rdi) = addr (count m a) := by
    rw [hrdi]
    unfold count
    exact readSize_q_eq_ofNat_u64At _ _ _ hadm.memory hent.lengthFits
  let s1 := X86.step iLoad e.cpu
  have hs1 : s1 = { e.cpu with
      regs := e.cpu.regs.set .rcx (addr (count m a))
      rip := e.cpu.rip + 3#64 } := by
    dsimp only [s1]
    rw [step_iLoad _ hadm.live, hvalue]
  have hp1 : s1.rip = e.base + 3#64 := by rw [hs1]; dsimp only; rw [hp0]; bv_omega
  have h₁ : s1.ms = none := by rw [hs1]; exact hadm.live
  let s2 := X86.step iMove s1
  have hs2 : s2 = { s1 with regs := s1.regs.set .rdi (s1.regs.get .rsi), rip := s1.rip + 3#64 } :=
    step_iMove _ h₁
  have hp2 : s2.rip = e.base + 6#64 := by rw [hs2]; dsimp only; rw [hp1]; bv_omega
  have h₂ : s2.ms = none := by rw [hs2]; exact h₁
  let s3 := X86.step iClear s2
  have hs3 := step_iClear s2 h₂
  have hp3 : s3.rip = e.base + 8#64 := by
    change (X86.step iClear s2).rip = _
    rw [hs3]; dsimp only; rw [hp2]; bv_omega
  have hf0 : e.fetch e.cpu = some iLoad := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 iLoad hload hp0 rfl (by decide) (by decide)
  have hf1 : e.fetch s1 = some iMove := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 iMove
      (by rw [hs1]; exact hload) hp1 rfl (by decide) (by decide)
  have hf2 : e.fetch s2 = some iClear := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s2 6 iClear
      (by rw [hs2, hs1]; exact hload) hp2 rfl (by decide) (by decide)
  refine ⟨s1, s2, s3, ?_, ?_, rfl, ?_, ?_⟩
  · rw [← hp1, ← hp2, show e.base = e.cpu.rip by rw [hp0]; bv_omega]
    exact .step hadm.live hf0 (.step h₁ hf1 (.step h₂ hf2 (.nil s3)))
  · have hstate : s3 = _ := hs3
    refine
      { live := by rw [hstate]; exact h₂
        rip := hp3
        df := by rw [hstate, hs2, hs1]; exact hadm.direction
        floating := by rw [hstate, hs2, hs1]; rfl
        rax := by rw [hstate]; dsimp only; rw [Regs.get_set_same]
        rdi := by
          rw [hstate, hs2, hs1]; dsimp only
          rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same,
            Regs.get_set_ne _ _ _ _ (by decide), hrsi, Nat.add_zero]
        rcx := by
          rw [hstate, hs2, hs1]; dsimp only
          rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide),
            Regs.get_set_same]
        rsp := by
          rw [hstate, hs2, hs1]; dsimp only
          repeat rw [Regs.get_set_ne _ _ _ _ (by decide)]
        saved := fun g hg => by
          rw [hstate, hs2, hs1]; dsimp only
          have ha : .rax ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
          have hd : .rdi ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
          have hc : .rcx ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
          rw [Regs.get_set_ne _ _ _ _ ha, Regs.get_set_ne _ _ _ _ hd, Regs.get_set_ne _ _ _ _ hc]
        loaded := by rw [hstate, hs2, hs1]; exact hload
        retSlot := by rw [hstate, hs2, hs1]
        zeroed := fun _ hj => by omega
        unchanged := fun p _ => by rw [hstate, hs2, hs1]; exact hadm.memory p }
  · rw [hs1]; dsimp only; rw [Regs.get_set_ne _ _ _ _ (by decide)]
  · rw [hs2, hs1]; dsimp only
    rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]

/-- Execute the leaf through its actual return, yielding its unfiltered accesses as well. -/
theorem eval_fn (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f, Run e.fetch e.cpu (fullTrace e m a) f ∧ closes 0 (fullTrace e m a) = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f (fullTrace e m a)) ∧
      (Returned e f ∧ floatState f = floatState e.cpu) ∧
      (project e f (fullTrace e m a)).reads = readAddresses e a ∧
      (project e f (fullTrace e m a)).writes = (List.range (count m a)).map (fun k => addr (a.dst + k)) ∧
      (project e f (fullTrace e m a)).calls = [] ∧
      (project e f (fullTrace e m a)).effects = [] ∧
      (project e f (fullTrace e m a)).steps = count m a + 5 ∧
      accessList (observe e.cpu ((fullTrace e m a).map Prod.snd)) =
        ⟨false, addr a.length, 8⟩ ::
          (((List.range (count m a)).map fun k => ⟨true, addr (a.dst + k), 1⟩) ++
            [⟨false, e.cpu.regs.get .rsp, 8⟩]) := by
  obtain ⟨s1, s2, s3, hinit, hinv, hobs_init, hsp1, hsp2⟩ := initial e m a hent hfix hadm
  obtain ⟨f, hrun_loop, hripf, hrspf, hsavedf, hdff, hrax, hfloat, hzerof, hunchf,
    hr_loop, hw_loop, hcalls_loop, hrsp_loop, hraw_loop⟩ :=
    repLoop e m a hent hfix hadm hbound (count m a) 0 s3 (by omega) hinv
  have hrun : Run e.fetch e.cpu (fullTrace e m a) f := hinit.append hrun_loop
  have hcl : closes 0 (fullTrace e m a) = true := by
    simp only [fullTrace, List.cons_append, List.nil_append, closes, isReturn, isCall,
      Bool.false_eq_true, ↓reduceIte]
    exact repTrace_closes e.base (count m a)
  have hobs : observe e.cpu ((fullTrace e m a).map Prod.snd) =
      [(e.cpu, iLoad), (s1, iMove), (s2, iClear)] ++
        observe s3 ((repTrace e.base (count m a)).map Prod.snd) := by
    simp only [fullTrace, List.map_append, observe_append, run_foldl_eq hinit]
    exact congrArg (fun xs => xs ++ _) hobs_init
  have hrdi : e.cpu.regs.get .rdi = addr a.length := hadm.argValues 0 (by change 0 < 2; decide)
  have hrPrefix : dataBytes e false [(e.cpu, iLoad), (s1, iMove), (s2, iClear)] =
      readAddresses e a := by
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess,
      readAddresses, DataAccess.addresses, Ea.addr, Ea.offset, hrdi]
  have hwPrefix : dataBytes e true [(e.cpu, iLoad), (s1, iMove), (s2, iClear)] = [] := by
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
  let run := project e f (fullTrace e m a)
  have hr : run.reads = readAddresses e a := by
    change dataBytes e false (observe e.cpu ((fullTrace e m a).map Prod.snd)) = readAddresses e a
    rw [hobs, dataBytes_append, hr_loop, List.append_nil, hrPrefix]
  have hw : run.writes = (List.range (count m a)).map (fun k => addr (a.dst + k)) := by
    change dataBytes e true (observe e.cpu ((fullTrace e m a).map Prod.snd)) =
      (List.range (count m a)).map (fun k => addr (a.dst + k))
    rw [hobs, dataBytes_append, hw_loop, hwPrefix, List.nil_append]
    simp only [Nat.zero_add]
  have hc : run.calls = [] := by
    change calls e (observe e.cpu ((fullTrace e m a).map Prod.snd)) = []
    rw [hobs, calls_append, hcalls_loop, List.append_nil]
    simp [calls, callName]
  have hs : run.stack ≤ spec.stackBound .x86_64 m a := by
    change stackUse e (observe e.cpu ((fullTrace e m a).map Prod.snd)) ≤ 8
    apply stackUse_le_of_all
    intro x hx
    rw [hobs, List.mem_append] at hx
    have hsp : x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      rcases hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl
        · rfl
        · exact hsp1
        · exact hsp2
      · exact hrsp_loop x hx
    rw [hsp, BitVec.add_comm, BitVec.add_sub_cancel]
    decide
  have ht : run.steps = count m a + 5 := by
    change (fullTrace e m a).length = _
    simp [fullTrace, repTrace_length]
  have hraw : accessList (observe e.cpu ((fullTrace e m a).map Prod.snd)) =
      ⟨false, addr a.length, 8⟩ ::
        (((List.range (count m a)).map fun k => ⟨true, addr (a.dst + k), 1⟩) ++
          [⟨false, e.cpu.regs.get .rsp, 8⟩]) := by
    rw [hobs]
    change accessOf iLoad e.cpu ++ (accessOf iMove s1 ++
      (accessOf iClear s2 ++ accessList (observe s3 ((repTrace e.base (count m a)).map Prod.snd)))) = _
    rw [hraw_loop]
    simp [accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset, hrdi]
  refine ⟨f, hrun, hcl, ?_, ⟨⟨hripf, hrspf, hsavedf, hdff⟩, hfloat⟩, hr, hw, hc, rfl, ht, hraw⟩
  refine
    { result := ⟨by change (f.regs.get .rax).toNat = _; rw [hrax]; rfl,
        (expected_iff m a _).2 hzerof, hunchf⟩
      writes := fun p hp => by
        rw [hw, List.mem_map] at hp
        obtain ⟨k, hk, rfl⟩ := hp
        rw [List.mem_range] at hk
        apply Or.inl
        change Within a.dst (count m a) _
        have h := within_of_add hent.dstFits hk
        rwa [← BitVec.ofNat_add] at h
      reads := fun p hp => by
        rw [hr] at hp
        have hp' := (List.mem_filter.mp hp).1
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp'
        rw [List.mem_range] at hk
        exact Or.inl (within_of_add hent.lengthFits hk)
      unchanged := fun p hnw _ _ => hunchf p hnw
      rollback := fun _ _ hst => by contradiction
      noFailedEffects := fun _ => rfl
      calls := fun c hc' => by rw [hc] at hc'; contradiction
      stack := hs
      steps := by rw [ht]; exact Nat.le_refl _
      effects := rfl }

/-- Actual data accesses before code and stack addresses are filtered from the projection. -/
theorem rawAccesses (e : Env) (m : Memory) (a : Args)
    (hent : spec.entry m a) (hadm : machine.admissible e m a) :
    accessList (observe e.cpu ((fullTrace e m a).map Prod.snd)) =
      ⟨false, addr a.length, 8⟩ ::
        (((List.range (count m a)).map fun k => ⟨true, addr (a.dst + k), 1⟩) ++
          [⟨false, e.cpu.regs.get .rsp, 8⟩]) := by
  obtain ⟨hfix, hargs, hbound⟩ := hadm
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hraw⟩ := eval_fn e m a hent hfix hargs hbound
  exact hraw

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f (fullTrace e m a), fullTrace e m a, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he1 he2 ⟨hf1, ha1, hb1⟩ ⟨hf2, ha2, hb2⟩ hp hd ⟨tr1, h1, hc1, p1⟩ ⟨tr2, h2, hc2, p2⟩
  obtain ⟨_, hrun1, hcl1, _, _, hrd1, hwr1, hcll1, heff1, hst1, _⟩ := eval_fn e₁ m₁ a he1 hf1 ha1 hb1
  obtain ⟨_, hrun2, hcl2, _, _, hrd2, hwr2, hcll2, heff2, hst2, _⟩ := eval_fn e₂ m₂ a he2 hf2 ha2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 h1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 h2 hc2
  have hn := count_public m₁ m₂ a he1 hd
  have hrs : readAddresses e₁ a = readAddresses e₂ a := by
    have hs : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp := hp.2.2.2.2.2.1
    simp [readAddresses, stack, stackLow, code, hp.1, hp.2.1, hp.2.2.2.1, hs]
  rw [p1, p2, hrd1, hrd2, hwr1, hwr2, hcll1, hcll2, heff1, heff2, hst1, hst2, hn]
  exact ⟨hrs, rfl, rfl, rfl, rfl⟩

private def InstructionTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu)
    (t₁ t₂ : List (Val × Instr)),
    Entry m₁ a → Entry m₂ a → machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a →
    SamePublic e₁ e₂ →
    (∀ p, readable m₁ a p → ¬secret m₁ a p → m₁ p = m₂ p) →
    Run e₁.fetch e₁.cpu t₁ f₁ → closes 0 t₁ = true →
    Run e₂.fetch e₂.cpu t₂ f₂ → closes 0 t₂ = true → t₁ = t₂

private theorem instructionTrace : InstructionTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he1 he2 ⟨hf1, ha1, hb1⟩ ⟨hf2, ha2, hb2⟩ hp hd h1 hc1 h2 hc2
  obtain ⟨_, hr1, hclose1, _⟩ := eval_fn e₁ m₁ a he1 hf1 ha1 hb1
  obtain ⟨_, hr2, hclose2, _⟩ := eval_fn e₂ m₂ a he2 hf2 ha2 hb2
  rw [(closes_unique h1 hc1 hr1 hclose1).1, (closes_unique h2 hc2 hr2 hclose2).1]
  simp [fullTrace, hp.1, count_public m₁ m₂ a he1 hd]

private def controlExecution (e : Env) (f : Cpu) (pcs : List Val) : Prop :=
  ∃ trace : List (Val × Instr), Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧ pcs = trace.map Prod.fst

def ControlTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : Cpu) (pcs₁ pcs₂ : List Val),
    Entry m₁ a → Entry m₂ a → machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a →
    SamePublic e₁ e₂ → (∀ p, readable m₁ a p → ¬secret m₁ a p → m₁ p = m₂ p) →
    controlExecution e₁ f₁ pcs₁ → controlExecution e₂ f₂ pcs₂ → pcs₁ = pcs₂

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hd ht₁ ht₂
  obtain ⟨t₁, hw₁, hc₁, rfl⟩ := ht₁
  obtain ⟨t₂, hw₂, hc₂, rfl⟩ := ht₂
  rw [instructionTrace e₁ e₂ m₁ m₂ a f₁ f₂ t₁ t₂ he₁ he₂ ha₁ ha₂ hpub hd hw₁ hc₁ hw₂ hc₂]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 0x30000⟩
  let mem : Mem := (mkCodeMem base bytes0).write (addr a.length) 16
  let regs : Regs :=
    ((Regs.set default .rdi (addr a.length)).set .rsi (addr a.dst)).set .rsp rsp
  let cpu : Cpu := { (default : Cpu) with rip := base, regs := regs, mem := mem }
  let auth : Authority := ⟨fun _ => true, fun _ => true, fun _ => true⟩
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
  have hload : bytesLoaded bytes0 base mem :=
    bytesLoaded_write_outside
      (mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)) 16 (by decide)
  have hcount : count mem.read a = 16 := by unfold count; decide
  have hent : spec.entry mem.read a :=
    ⟨by decide, by unfold Fits; decide, by decide, by decide, by rw [hcount]; unfold Fits; decide,
      .inr (by rw [hcount]; unfold Apart; decide)⟩
  refine ⟨e, mem.read, a, hent, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩⟩
  refine
    { valid := trivial
      loaded := hload
      live := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argFit := fun x hx => by simp [argsList, Zero.argsList, a] at hx; rcases hx with rfl | rfl <;> decide
      argValues := fun i hi => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | n + 2 => have hlen : (argsList a).length = 2 := rfl; omega
      direction := rfl
      aligned := by decide
      stackFits := by decide
      returnCanonical := by decide
      stackApart := fun p hp => by
        simp only [Contract.stack, Contract.stackLow, e, cpu, rsp, regs] at hp
        have hp_range : 0x10008 ≤ p.toNat ∧ p.toNat < 0x10010 := by
          change (p - (0x10008#64 + 8 - 8#64)).toNat < 8 at hp
          have hsub : (0x10008#64 + 8 - 8#64 : Val) = 0x10008#64 := by decide
          rw [hsub] at hp
          bv_omega
        refine ⟨?_, ?_, ?_⟩
        · change ¬((p - base).toNat < bytes0.size)
          rw [bytes0_size]; dsimp only [base]; bv_omega
        · change ¬Within a.length 8 p
          unfold Within
          dsimp only [a]
          omega
        · change ¬Within a.dst (count mem.read a) p
          rw [hcount]
          unfold Within
          dsimp only [a]
          omega
      dataApart := fun p hp => by
        change Within a.dst (count mem.read a) p at hp
        rw [hcount] at hp
        unfold Within at hp
        dsimp only [a] at hp
        change ¬((p - base).toNat < bytes0.size)
        rw [bytes0_size]; dsimp only [base]; bv_omega
      codePerm := fun _ _ => ⟨rfl, rfl⟩
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ _ => rfl
      writePerm := fun _ _ => ⟨rfl, rfl⟩ }

end Lantern.Proofs.X86_64.lantern_zero

namespace Lantern.X86_64.lantern_zero

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Zero.Args :=
  Lantern.Proofs.X86_64.lantern_zero.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Zero.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_zero.stepBound

theorem equal : Lantern.Reference.Zero.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_zero.equal

theorem publicTrace : Lantern.Reference.Zero.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_zero.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.Zero.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_zero.nonVacuity

theorem controlTrace : Lantern.Proofs.X86_64.lantern_zero.ControlTrace :=
  Lantern.Proofs.X86_64.lantern_zero.controlTrace

end Lantern.X86_64.lantern_zero
