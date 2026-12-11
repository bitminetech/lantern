import X86.Theorems
import LanternReference.Zero
import LanternModels.X86_64.lantern_zeroImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal equivalence, public-trace
non-interference, and non-vacuity proofs for `lantern_zero` (`common` object, 8 bytes).
-/
namespace Lantern.Proofs.X86_64.lantern_zero

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_zero
open Lantern.Reference
open Lantern.Reference.Zero
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.Zero.spec
abbrev argsList := Lantern.Reference.Zero.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  a.n + 4

private abbrev i0 : Instr := ⟨.mov .q (.reg .rcx false) (.reg .rsi false), 3⟩
private abbrev i3 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev i5 : Instr := ⟨.repstrop .rep .stos .b, 2⟩
private abbrev i7 : Instr := ⟨.ret, 1⟩

def instrAt : Nat → Option Instr
  | 0 => some i0
  | 3 => some i3
  | 5 => some i5
  | 7 => some i7
  | _ => none

def HasImage (e : Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.fetch = fetchAt bytes0 instrAt e.base ∧
  e.loaded = bytesLoaded bytes0 e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  HasImage e

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem bytes0_size : bytes0.size = 8 := by decide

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

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    X86.step i0 s =
      { s with
        regs := s.regs.set .rcx (s.regs.get .rsi)
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_reg .q .rcx .rsi hlive]
  simp [getReg_q, Value.writeView]

private theorem step_i3 (s : Cpu) (hlive : s.ms = none) :
    X86.step i3 s =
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

private theorem step_i5_nonzero (s : Cpu) (hlive : s.ms = none)
    (hcx : s.regs.get .rcx ≠ 0#64) (hdf : s.flags.df = false) (hrax : s.regs.get .rax = 0#64) :
    X86.step i5 s =
      { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } := by
  have hrep : repApplies .rep .stos = true := rfl
  simp [X86.step, Cpu.stopped, hlive, hrep, hcx, stringIter, hdf, Size.bytes,
    Cpu.getReg, hrax, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Cpu.setReg, Cpu.setRip, RepPrefix.terminates]

private theorem step_i5_zero (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx = 0#64) :
    X86.step i5 s = { s with rip := s.rip + 2#64 } :=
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
    have hklt64 : k.val < 2 ^ 64 := by have hsz : bytes0.size = 8 := bytes0_size; omega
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
  rip : s.rip = e.base + 5#64
  df : s.flags.df = false
  rax : s.regs.get .rax = 0#64
  rdi : s.regs.get .rdi = addr (a.dst + written)
  rcx : s.regs.get .rcx = BitVec.ofNat 64 rem
  rsp : s.regs.get .rsp = e.cpu.regs.get .rsp
  saved : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g
  loaded : bytesLoaded bytes0 e.base s.mem
  retSlot : s.mem.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp)
  zeroed : ∀ j < written, s.mem.read (addr (a.dst + j)) = 0#8
  unchanged : ∀ p, ¬Within a.dst a.n p → s.mem.read p = m p

private def repTrace (base : Val) : Nat → List (Val × Instr)
  | 0 => [(base + 5#64, i5), (base + 7#64, i7)]
  | rem + 1 => (base + 5#64, i5) :: repTrace base rem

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
    ∀ rem written s, written + rem = a.n → LoopState e m a written rem s →
      ∃ f,
        Run e.fetch s (repTrace e.base rem) f ∧
        f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) ∧
        f.regs.get .rsp = e.cpu.regs.get .rsp + 8 ∧
        (∀ g ∈ sysvCalleeSaved, f.regs.get g = e.cpu.regs.get g) ∧
        f.flags.df = false ∧
        (∀ j < a.n, f.mem.read (addr (a.dst + j)) = 0#8) ∧
        (∀ p, ¬Within a.dst a.n p → f.mem.read p = m p) ∧
        dataBytes e false (observe s ((repTrace e.base rem).map Prod.snd)) = [] ∧
        dataBytes e true (observe s ((repTrace e.base rem).map Prod.snd)) =
          (List.range rem).map (fun k => addr (a.dst + (written + k))) ∧
        calls e (observe s ((repTrace e.base rem).map Prod.snd)) = [] ∧
        (∀ x ∈ observe s ((repTrace e.base rem).map Prod.snd),
          x.1.regs.get .rsp = e.cpu.regs.get .rsp) := by
  intro rem
  induction rem with
  | zero =>
    intro written s hsum hs
    have hrem : written = a.n := by omega
    subst hrem
    have hcx : s.regs.get .rcx = 0#64 := hs.rcx
    have hf5 : e.fetch s = some i5 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 5 i5 hs.loaded hs.rip rfl
        (by rw [bytes0_size]; decide) (by decide)
    let s1 := X86.step i5 s
    have hs1_eq : s1 = { s with rip := s.rip + 2#64 } := step_i5_zero s hs.live hcx
    have hs1_rip : s1.rip = e.base + 7#64 := by
      rw [hs1_eq]; dsimp only; rw [hs.rip]; bv_omega
    have hf7 : e.fetch s1 = some i7 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s1 7 i7 (by rw [hs1_eq]; exact hs.loaded)
        hs1_rip rfl (by rw [bytes0_size]; decide) (by decide)
    let f := X86.step i7 s1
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
    have hret_filt := ret_accesses_filtered e s1 i7 rfl hbound_le hbound_lt hrsp_eq
    have hr7 : dataBytes e false (observe s1 [i7]) = [] := by
      change dataBytes e false [(s1, i7)] = []
      unfold dataBytes accessList
      simpa using hret_filt.1
    have hw7 : dataBytes e true (observe s1 [i7]) = [] := by
      change dataBytes e true [(s1, i7)] = []
      unfold dataBytes accessList
      simpa using hret_filt.2
    have hda5 : accessOf i5 s = [] := by
      simp [accessOf, dataAccesses, hcx]
    have hr_obs : dataBytes e false (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons, List.map_nil]
      change dataBytes e false ([(s, i5)] ++ observe s1 [i7]) = []
      rw [dataBytes_append, hr7, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hw_obs : dataBytes e true (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons, List.map_nil]
      change dataBytes e true ([(s, i5)] ++ observe s1 [i7]) = []
      rw [dataBytes_append, hw7, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hcalls_obs : calls e (observe s ((repTrace e.base 0).map Prod.snd)) = [] := by
      apply calls_eq_nil_of_no_call
      intro x hx
      change x ∈ [(s, i5), (s1, i7)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rfl
    have hrsp_obs : ∀ x ∈ observe s ((repTrace e.base 0).map Prod.snd),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro x hx
      change x ∈ [(s, i5), (s1, i7)] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hs.rsp
      · exact hrsp_eq
    refine ⟨f, hrun, ?_, ?_, ?_, ?_, ?_, ?_, hr_obs, ?_, hcalls_obs, hrsp_obs⟩
    · rw [hf_eq]; dsimp only [Cpu.readMem]; rw [hs1_eq]; dsimp only; rw [hs.rsp, hs.retSlot]
    · rw [hf_eq, setReg_q_same, hrsp_eq]
    · intro g hg
      rw [hf_eq]; dsimp only [Cpu.setReg]
      have hne : .rsp ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
      rw [Regs.get_set_ne _ _ _ _ hne, hs1_eq]
      exact hs.saved g hg
    · rw [hf_eq, hs1_eq]; exact hs.df
    · intro j hj
      rw [hf_eq, hs1_eq]; exact hs.zeroed j hj
    · intro p hp
      rw [hf_eq, hs1_eq]; exact hs.unchanged p hp
    · simpa using hw_obs
  | succ rem ih =>
    intro written s hsum hs
    have hnz : s.regs.get .rcx ≠ 0#64 := by
      rw [hs.rcx]
      have hlt : rem + 1 < 2 ^ 64 := by have := hent.2.1; omega
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show (0#64 : Val).toNat = 0 from rfl] at this
      omega
    have hf5 : e.fetch s = some i5 := by
      rw [hfix.2.1]
      exact fetchAt_of_loaded bytes0 instrAt e.base s 5 i5 hs.loaded hs.rip rfl
        (by rw [bytes0_size]; decide) (by decide)
    let s1 := X86.step i5 s
    have hs1_eq : s1 = { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := (s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64) } :=
      step_i5_nonzero s hs.live hnz hs.df hs.rax
    have hwithin_cur : Within a.dst a.n (addr (a.dst + written)) := by
      unfold Within
      have hfit : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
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
      have := hent.2.2; unfold Fits at this; omega
    have hs1_inv : LoopState e m a (written + 1) rem s1 :=
      { live := by rw [hs1_eq]; exact hs.live
        rip := by rw [hs1_eq]; exact hs.rip
        df := by rw [hs1_eq]; exact hs.df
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
          have hlt : rem + 1 < 2 ^ 64 := by have := hent.2.1; omega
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
              have hj1 : a.dst + j < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              have hj2 : a.dst + written < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
              simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj1, Nat.mod_eq_of_lt hj2] at this
              omega
            rw [Mem.read_write_ne _ _ _ _ hne]
            exact hs.zeroed j (by omega)
        unchanged := fun p hp => by
          rw [hs1_eq]; dsimp only; rw [hs.rdi]
          have hne : p ≠ addr (a.dst + written) := fun heq => hp (heq ▸ hwithin_cur)
          rw [Mem.read_write_ne _ _ _ _ hne]
          exact hs.unchanged p hp }
    obtain ⟨f, hrun1, hrip1, hrsp1, hsaved1, hdf1, hzero1, hunch1, hr1, hw1, hcalls1, hrsp_obs1⟩ :=
      ih (written + 1) s1 (by omega) hs1_inv
    have hrun : Run e.fetch s (repTrace e.base (rem + 1)) f := by
      rw [repTrace, ← hs.rip]
      exact .step hs.live hf5 hrun1
    have hda5 : accessOf i5 s = [⟨true, addr (a.dst + written), 1⟩] := by
      simp [accessOf, dataAccesses, hnz, hs.rdi]
    have hr_obs : dataBytes e false (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) = [] := by
      simp only [repTrace, List.map_cons]
      change dataBytes e false ([(s, i5)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = []
      rw [dataBytes_append, hr1, List.append_nil]
      simp [dataBytes, accessList, hda5]
    have hw_obs : dataBytes e true (observe s ((repTrace e.base (rem + 1)).map Prod.snd)) =
        (List.range (rem + 1)).map (fun k => addr (a.dst + (written + k))) := by
      simp only [repTrace, List.map_cons]
      change dataBytes e true ([(s, i5)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = _
      rw [dataBytes_append, hw1]
      have hhead : dataBytes e true [(s, i5)] = [addr (a.dst + written)] := by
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
      change calls e ([(s, i5)] ++ observe s1 ((repTrace e.base rem).map Prod.snd)) = []
      rw [calls_append, hcalls1, List.append_nil]
      simp [calls, callName]
    have hrsp_obs : ∀ x ∈ observe s ((repTrace e.base (rem + 1)).map Prod.snd),
        x.1.regs.get .rsp = e.cpu.regs.get .rsp := by
      intro x hx
      simp only [repTrace, List.map_cons, observe, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hs.rsp
      · exact hrsp_obs1 x hx
    exact ⟨f, hrun, hrip1, hrsp1, hsaved1, hdf1, hzero1, hunch1, hr_obs, hw_obs, hcalls_obs, hrsp_obs⟩

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ trace f, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = [] ∧
      (project e f trace).writes = (List.range a.n).map (fun k => addr (a.dst + k)) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = a.n + 4 := by
  have hload0 : bytesLoaded bytes0 e.base e.cpu.mem := hfix.2.2.1 ▸ hadm.loaded
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hfix.2.2.2.1]
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base e.cpu 0 i0 hload0 hrip0 rfl
      (by rw [bytes0_size]; decide) (by decide)
  let s1 := X86.step i0 e.cpu
  have hs1_eq : s1 = { e.cpu with
      regs := e.cpu.regs.set .rcx (e.cpu.regs.get .rsi)
      rip := e.cpu.rip + 3#64 } :=
    step_i0 e.cpu hadm.live
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    rw [hs1_eq]; dsimp only; rw [hrip0]; bv_omega
  have hf3 : e.fetch s1 = some i3 := by
    rw [hfix.2.1]
    exact fetchAt_of_loaded bytes0 instrAt e.base s1 3 i3 (by rw [hs1_eq]; exact hload0)
      hs1_rip rfl (by rw [bytes0_size]; decide) (by decide)
  let s2 := X86.step i3 s1
  have hs2_eq : s2 = { s1 with
      regs := s1.regs.set .rax 0#64
      flags := Flags.logic .d 0#64 (s1.oracle.bits s1.oracle.cursor) s1.flags
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
      rip := s1.rip + 2#64 } :=
    step_i3 s1 (by rw [hs1_eq]; exact hadm.live)
  have hs2_rip : s2.rip = e.base + 5#64 := by
    rw [hs2_eq]; dsimp only; rw [hs1_rip]; bv_omega
  have hlen : (argsList a).length = 2 := rfl
  have hrdi0 : e.cpu.regs.get .rdi = addr a.dst := hadm.argValues 0 (by rw [hlen]; omega)
  have hrsi0 : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.n := hadm.argValues 1 (by rw [hlen]; omega)
  have hs2_inv : LoopState e m a 0 a.n s2 :=
    { live := by rw [hs2_eq, hs1_eq]; exact hadm.live
      rip := hs2_rip
      df := by rw [hs2_eq, hs1_eq]; exact hadm.direction
      rax := by rw [hs2_eq]; dsimp only; rw [Regs.get_set_same]
      rdi := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
        simpa using hrdi0
      rcx := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, hrsi0]
      rsp := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
      saved := fun g hg => by
        rw [hs2_eq, hs1_eq]; dsimp only
        have hne1 : .rax ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
        have hne2 : .rcx ≠ g := fun h => by subst h; simp [sysvCalleeSaved] at hg
        rw [Regs.get_set_ne _ _ _ _ hne1, Regs.get_set_ne _ _ _ _ hne2]
      loaded := by rw [hs2_eq, hs1_eq]; exact hload0
      retSlot := by rw [hs2_eq, hs1_eq]
      zeroed := fun j hj => by omega
      unchanged := fun p _ => by rw [hs2_eq, hs1_eq]; exact hadm.memory p }
  obtain ⟨f, hrun_loop, hripf, hrspf, hsavedf, hdff, hzerof, hunchf, hr_loop, hw_loop, hcalls_loop, hrsp_loop⟩ :=
    repLoop e m a hent hfix hadm hbound a.n 0 s2 (by omega) hs2_inv
  let fullTrace : List (Val × Instr) := [(e.base, i0), (e.base + 3#64, i3)] ++ repTrace e.base a.n
  have hrun : Run e.fetch e.cpu fullTrace f := by
    have htr : fullTrace = (e.cpu.rip, i0) :: (s1.rip, i3) :: repTrace e.base a.n := by
      simp [fullTrace, hrip0, hs1_rip]
    rw [htr]
    have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hadm.live
    exact .step hadm.live hf0 (.step hs1_live hf3 hrun_loop)
  have hcl : closes 0 fullTrace = true := by
    simp only [fullTrace, List.cons_append, List.nil_append, closes, isReturn, isCall,
      Bool.false_eq_true, ↓reduceIte]
    exact repTrace_closes e.base a.n
  have hobs_eq : observe e.cpu (fullTrace.map Prod.snd) =
      [(e.cpu, i0), (s1, i3)] ++ observe s2 ((repTrace e.base a.n).map Prod.snd) := rfl
  have hr_full : (project e f fullTrace).reads = [] := by
    change dataBytes e false (observe e.cpu (fullTrace.map Prod.snd)) = []
    rw [hobs_eq, dataBytes_append, hr_loop, List.append_nil]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
  have hw_full : (project e f fullTrace).writes = (List.range a.n).map (fun k => addr (a.dst + k)) := by
    change dataBytes e true (observe e.cpu (fullTrace.map Prod.snd)) = _
    rw [hobs_eq, dataBytes_append, hw_loop]
    simp [dataBytes, accessList, accessOf, dataAccesses, operandAccess]
  have hcalls_full : (project e f fullTrace).calls = [] := by
    change calls e (observe e.cpu (fullTrace.map Prod.snd)) = []
    rw [hobs_eq, calls_append, hcalls_loop, List.append_nil]
    simp [calls, callName]
  have hstack_full : (project e f fullTrace).stack ≤ spec.stackBound .x86_64 m a := by
    change stackUse e (observe e.cpu (fullTrace.map Prod.snd)) ≤ 8
    apply stackUse_le_of_all
    intro x hx
    rw [hobs_eq, List.mem_append] at hx
    rcases hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · dsimp only
        have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by bv_omega
        omega
      · dsimp only
        rw [show s1.regs.get .rsp = e.cpu.regs.get .rsp by
          rw [hs1_eq]; exact Regs.get_set_ne e.cpu.regs .rcx .rsp _ (by decide)]
        have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by bv_omega
        omega
    · rw [hrsp_loop x hx]
      have h8 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8 := by bv_omega
      omega
  have hsteps_full : (project e f fullTrace).steps = a.n + 4 := by
    change fullTrace.length = a.n + 4
    simp [fullTrace, repTrace_length]
  refine ⟨fullTrace, f, hrun, hcl, ?_, ⟨hripf, hrspf, hsavedf, hdff⟩,
    hr_full, hw_full, hcalls_full, rfl, hsteps_full⟩
  refine
    { result := fun j hj => hzerof j hj
      writes := fun p hp => by
        rw [hw_full, List.mem_map] at hp
        obtain ⟨k, hk, rfl⟩ := hp
        rw [List.mem_range] at hk
        have hfit : a.dst + k < 2 ^ 64 := by have := hent.2.2; unfold Fits at this; omega
        rw [← addr_add_nat a.dst k hfit]
        exact Or.inl (within_of_add hent.2.2 hk)
      reads := fun p hp => by rw [hr_full] at hp; contradiction
      unchanged := fun p hnw _ _ => hunchf p hnw
      rollback := fun _ _ hst => by contradiction
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by rw [hcalls_full] at hc; contradiction
      stack := hstack_full
      steps := by rw [hsteps_full]; exact Nat.le_refl _
      effects := rfl }

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm, hbound⟩
  obtain ⟨trace, f, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ _hpub _hnonsec hex1 hex2
  obtain ⟨tr1, f1', hrun1, hcl1, _, _, hrd1, hwr1, hcll1, heff1, hst1⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1
  obtain ⟨tr2, f2', hrun2, hcl2, _, _, hrd2, hwr2, hcll2, heff2, hst2⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2
  rcases hex1 with ⟨tr1', hr1', hc1', hp1⟩
  rcases hex2 with ⟨tr2', hr2', hc2', hp2⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1' hc1'
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2' hc2'
  rw [hp1, hp2]
  exact ⟨hrd1.trans hrd2.symm, hwr1.trans hwr2.symm, hcll1.trans hcll2.symm,
    heff1.trans heff2.symm, hst1.trans hst2.symm⟩

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let base : Val := 0x1000#64
  let rsp : Val := 0x10008#64
  let a : Args := ⟨0x20000, 16⟩
  let mem : Mem := mkCodeMem base bytes0
  let regs : Regs :=
    ((Regs.set default .rdi (addr a.dst)).set .rsi (BitVec.ofNat 64 a.n)).set .rsp rsp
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
    mkCodeMem_bytesLoaded base bytes0 (by decide) (by decide)
  have hent : spec.entry mem.read a := by
    refine ⟨by decide, by decide, by unfold Fits a; decide⟩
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
        · intro h; exact h
        · intro h; have h' : Within a.dst a.n p := h; unfold Within at h'; dsimp only [a] at h'; omega
      dataApart := fun p hp => by
        have hp' : Within a.dst a.n p := hp
        unfold Within at hp'
        dsimp only [a] at hp'
        change ¬((p - base).toNat < bytes0.size)
        rw [bytes0_size]; dsimp only [base]; bv_omega
      codePerm := fun _ _ => ⟨rfl, rfl⟩
      stackPerm := fun _ _ => ⟨rfl, rfl⟩
      readPerm := fun _ h => False.elim h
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

end Lantern.X86_64.lantern_zero
