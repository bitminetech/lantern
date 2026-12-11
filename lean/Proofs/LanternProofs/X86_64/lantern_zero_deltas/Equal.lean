import X86.Theorems
import LanternReference.Zero
import LanternReference.ZeroDeltas
import LanternModels.X86_64.lantern_zeroImage
import LanternModels.X86_64.lantern_zero_deltasImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import LanternProofs.X86_64.lantern_zero.Equal

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_zero_deltas` (`phase0..gloas` × `mainnet`/`minimal`, 25 bytes),
composing with `Lantern.X86_64.lantern_zero.equal` across the tail jump at `+0x14`.
-/
namespace Lantern.Proofs.X86_64.lantern_zero_deltas

open X86
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_zero_deltas
open Lantern.Reference
open Lantern.Reference.ZeroDeltas
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.ZeroDeltas.spec
abbrev argsList := Lantern.Reference.ZeroDeltas.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  8 * a.n + 9

private abbrev zBytes : ByteArray := Lantern.Models.X86_64.lantern_zero.bytes0
private abbrev zInstrAt : Nat → Option Instr := Lantern.Proofs.X86_64.lantern_zero.instrAt

private theorem bytes0_size : bytes0.size = 25 := by decide
private theorem zBytes_size : zBytes.size = 8 := by decide

private abbrev i0  : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 8#64 }) (.imm 24#64), 8⟩
private abbrev i8  : Instr := ⟨.mov .q (.mem { base := some .rdi, disp := 16#64 }) (.reg .rsi false), 4⟩
private abbrev i12 : Instr := ⟨.bin .add .q (.reg .rdi false) (.imm 24#64), 4⟩
private abbrev i16 : Instr := ⟨.shift .shl .q (.reg .rsi false) (.imm8 3#8), 4⟩
private def i20 (disp : Val) : Instr := ⟨.jmp (.rel disp), 5⟩

def linkedBytes (disp : Val) : ByteArray :=
  ByteArray.mk #[
    0x48, 0xc7, 0x47, 0x08, 0x18, 0x00, 0x00, 0x00,
    0x48, 0x89, 0x77, 0x10,
    0x48, 0x83, 0xc7, 0x18,
    0x48, 0xc1, 0xe6, 0x03,
    0xe9,
    UInt8.ofNat disp.toNat,
    UInt8.ofNat (disp.toNat >>> 8),
    UInt8.ofNat (disp.toNat >>> 16),
    UInt8.ofNat (disp.toNat >>> 24)
  ]

private theorem linkedBytes_size (disp : Val) : (linkedBytes disp).size = 25 := rfl

def instrAt (disp : Val) : Nat → Option Instr
  | 0 => some i0
  | 8 => some i8
  | 12 => some i12
  | 16 => some i16
  | 20 => some (i20 disp)
  | _ => none

def combinedFetch (disp : Val) (callerBase calleeBase : Val) (s : Cpu) : Option Instr :=
  match fetchAt (linkedBytes disp) (instrAt disp) callerBase s with
  | some i => some i
  | none => fetchAt zBytes zInstrAt calleeBase s

def fixEnv (e : Contract.Env) : Prop :=
  e.textSize = bytes0.size ∧
  e.entryOffset = 0 ∧
  e.valid = True ∧
  ∃ calleeBase : Val,
    let disp := calleeBase - (e.base + 25#64)
    disp = (disp.setWidth 32).signExtend 64 ∧
    (∀ p, (p - calleeBase).toNat < zBytes.size →
      e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) ∧
    (∀ p, code e p → ¬((p - calleeBase).toNat < zBytes.size)) ∧
    e.fetch = combinedFetch disp e.base calleeBase ∧
    e.loaded = (fun mem => bytesLoaded (linkedBytes disp) e.base mem ∧
      bytesLoaded zBytes calleeBase mem)

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv

private theorem run_mono {f1 f2 : Cpu → Option Instr}
    (hagree : ∀ s i, f1 s = some i → f2 s = some i) :
    ∀ {a b : Cpu} {tr : List (Val × Instr)},
      Run f1 a tr b → Run f2 a tr b
  | _, _, _, .nil s => .nil s
  | _, _, _, .step hlive hf hrest => .step hlive (hagree _ _ hf) (run_mono hagree hrest)

private theorem instrAt_lt {disp : Val} {n : Nat} {i : Instr} (h : instrAt disp n = some i) :
    n < (linkedBytes disp).size := by
  by_cases hlt : n < 25
  · rw [linkedBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [instrAt] at h

private theorem zInstrAt_lt {n : Nat} {i : Instr} (h : zInstrAt n = some i) :
    n < zBytes.size := by
  by_cases hlt : n < 8
  · rw [zBytes_size]; exact hlt
  · exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.not_lt.mp hlt)
    simp [zInstrAt, Lantern.Proofs.X86_64.lantern_zero.instrAt] at h

private theorem fetchAt_callee_lift (disp base calleeBase : Val)
    (hdisj : ∀ p, (p - base).toNat < bytes0.size → ¬((p - calleeBase).toNat < zBytes.size))
    (s : Cpu) (i : Instr)
    (hf : fetchAt zBytes zInstrAt calleeBase s = some i) :
    combinedFetch disp base calleeBase s = some i := by
  have hmemC : (s.rip - calleeBase).toNat < zBytes.size := by
    unfold fetchAt at hf; dsimp only at hf
    cases hi : zInstrAt (s.rip - calleeBase).toNat with
    | none => rw [hi] at hf; cases hf
    | some ins => exact zInstrAt_lt hi
  have hncode : ¬((s.rip - base).toNat < (linkedBytes disp).size) := by
    rw [linkedBytes_size, ← bytes0_size]
    exact fun hc => hdisj s.rip hc hmemC
  have hcallerNone : fetchAt (linkedBytes disp) (instrAt disp) base s = none := by
    unfold fetchAt; dsimp only
    cases hi : instrAt disp (s.rip - base).toNat with
    | none => rfl
    | some ins => exact absurd (instrAt_lt hi) hncode
  simp [combinedFetch, hcallerNone, hf]

private theorem closes_prefix_noncall_nonret {p : Val × Instr} {tr : List (Val × Instr)}
    (hnc : isCall p.2 = false) (hnr : isReturn p.2 = false) :
    closes 0 (p :: tr) = closes 0 tr := by
  simp [closes, hnr, hnc]

/-! ## Caller Prefix Step Lemmas -/

private theorem step_i0 (s : Cpu) (hlive : s.ms = none) :
    X86.step i0 s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rdi + 8#64) 24#64
        rip := s.rip + 8#64 } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hmask : (24#64 &&& Size.q.mask : Val) = 24#64 := by decide
  simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
    Ea.addr, Ea.offset, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
    Value.trunc, Cpu.setRip, hmask]

private theorem step_i8 (s : Cpu) (hlive : s.ms = none) :
    X86.step i8 s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rdi + 16#64) (s.regs.get .rsi)
        rip := s.rip + 4#64 } := by
  rw [step_mov_mem_reg .q { base := some .rdi, disp := 16#64 } .rsi hlive rfl]
  simp [Ea.addr, Ea.offset, getReg_q]

private theorem step_i12 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i12 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdi = s.regs.get .rdi + 24#64 ∧
    (∀ g, g ≠ .rdi → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have htr : Value.trunc .q 24#64 = 24#64 := by decide
  have heq : X86.step i12 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rdi) 24#64 s.flags)).setReg .q .rdi
        (Value.trunc .q (s.getReg .q .rdi + 24#64))).setRip (s.rip + 4#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Flags.addResult, htr]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same, getReg_q]; exact trunc_q _
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_i16 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i16 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rsi = (s.regs.get .rsi) <<< 3 ∧
    (∀ g, g ≠ .rsi → s'.regs.get g = s.regs.get g) := by
  have hcne : Flags.shiftCount .q 3#8 ≠ 0 := by decide
  have hc3 : Flags.shiftCount .q 3#8 = 3 := by decide
  rw [step_shift_reg_nonzero .shl .q .rsi 3#8 hlive hcne]
  dsimp only
  rw [hc3]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Regs.get_set_same, getReg_q, Value.writeView, trunc_q]
  · intro g hg; rw [Regs.get_set_ne _ _ _ _ hg.symm]

private theorem step_i20 (s : Cpu) (disp : Val) (hlive : s.ms = none)
    (hcanon : canonical (s.rip + 5#64 + disp) = true) :
    let s' := X86.step (i20 disp) s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 + disp ∧
    s'.flags.df = s.flags.df ∧ s'.regs = s.regs := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step (i20 disp) s = { s with rip := s.rip + 5#64 + disp } := by
    simp [X86.step, hstop, i20, Cpu.setRipChecked, hcanon]
  rw [heq]
  exact ⟨hlive, rfl, rfl, rfl, rfl⟩

/-! ## Callee `lantern_zero` Trace Characterization (For `PublicTrace`) -/

private abbrev c0 : Instr := ⟨.mov .q (.reg .rcx false) (.reg .rsi false), 3⟩
private abbrev c3 : Instr := ⟨.bin .xor .d (.reg .rax false) (.reg .rax false), 2⟩
private abbrev c5 : Instr := ⟨.repstrop .rep .stos .b, 2⟩
private abbrev c7 : Instr := ⟨.ret, 1⟩

private theorem c_writeView_d_zero (v : Val) : Value.writeView .d v 0#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (Value.trunc .d 0#64).toNat = 0
  decide

private theorem c_step_0 (s : Cpu) (hlive : s.ms = none) :
    X86.step c0 s =
      { s with
        regs := s.regs.set .rcx (s.regs.get .rsi)
        rip := s.rip + 3#64 } := by
  rw [step_mov_reg_reg .q .rcx .rsi hlive]
  simp [getReg_q, Value.writeView]

private theorem c_step_3 (s : Cpu) (hlive : s.ms = none) :
    X86.step c3 s =
      { s with
        regs := s.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
        oracle := { s.oracle with cursor := s.oracle.cursor + 1 }
        rip := s.rip + 2#64 } := by
  rw [step_xor_reg_reg .d .rax .rax hlive]
  have hx : Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax) = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [Value.trunc]
  rw [hx]; simp only [c_writeView_d_zero]

private theorem c_step_5_nonzero (s : Cpu) (hlive : s.ms = none)
    (hcx : s.regs.get .rcx ≠ 0#64) (hdf : s.flags.df = false) (hrax : s.regs.get .rax = 0#64) :
    X86.step c5 s =
      { s with
        mem := s.mem.write (s.regs.get .rdi) 0#8
        regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } := by
  have hrep : repApplies .rep .stos = true := rfl
  simp [X86.step, Cpu.stopped, hlive, hrep, hcx, stringIter, hdf, Size.bytes,
    Cpu.getReg, hrax, Cpu.writeMem, Mem.writeSize, Mem.writeN,
    Value.trunc, Size.mask, Cpu.setReg, Cpu.setRip, RepPrefix.terminates]

private theorem c_step_5_zero (s : Cpu) (hlive : s.ms = none) (hcx : s.regs.get .rcx = 0#64) :
    X86.step c5 s = { s with rip := s.rip + 2#64 } :=
  step_repstrop_rcx_zero hlive rfl hcx

private theorem zBytes_loaded_write_outside {base : Val} {mem : Mem}
    (hload : bytesLoaded zBytes base mem) {p : Val} (v : BitVec 8)
    (hnot : ¬((p - base).toNat < zBytes.size)) :
    bytesLoaded zBytes base (mem.write p v) := by
  refine ⟨hload.1, fun k => ?_⟩
  have hkb := hload.2 k
  refine ⟨hkb.1, ?_⟩
  have hne : base + BitVec.ofNat 64 k.val ≠ p := by
    intro heq; apply hnot
    have hklt : k.val < zBytes.size := k.isLt
    have h8 : zBytes.size = 8 := zBytes_size
    have hklt64 : k.val < 2 ^ 64 := by omega
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hklt64]
    exact hklt
  rw [Mem.read_write_ne mem p (base + BitVec.ofNat 64 k.val) v hne]
  exact hkb.2

private theorem readN_write_outside_all (mem : Mem) (p : Val) (v : BitVec 8)
    (q : Val) (hdisj : ∀ j < 8, p ≠ q + BitVec.ofNat 64 j) :
    ∀ m off, off + m ≤ 8 →
      (mem.write p v).readN (q + BitVec.ofNat 64 off) m = mem.readN (q + BitVec.ofNat 64 off) m
  | 0, _, _ => rfl
  | m + 1, off, hoff => by
    have h0 : (mem.write p v).read (q + BitVec.ofNat 64 off) = mem.read (q + BitVec.ofNat 64 off) :=
      Mem.read_write_ne mem p _ v (hdisj off (by omega)).symm
    have hadd : (q + BitVec.ofNat 64 off) + 1 = q + BitVec.ofNat 64 (off + 1) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
    have hrest := readN_write_outside_all mem p v q hdisj m (off + 1) (by omega)
    unfold Mem.readN
    rw [h0, hadd, hrest]

private def repTrace (base : Val) : Nat → List (Val × Instr)
  | 0 => [(base + 5#64, c5), (base + 7#64, c7)]
  | k + 1 => (base + 5#64, c5) :: repTrace base k

private theorem repTrace_length (base : Val) : ∀ k, (repTrace base k).length = k + 2
  | 0 => rfl
  | k + 1 => by simp [repTrace, repTrace_length]

private theorem callee_rep_loop_trace {calleeBase : Val} {dst n : Nat}
    (_hfit : Fits dst n) (hn64 : n < 2 ^ 64)
    (hdisjCode : ∀ i < n, ¬((addr (dst + i) - calleeBase).toNat < zBytes.size))
    (rsp : Val) (hdisjRsp : ∀ j < 8, ∀ i < n, addr (dst + i) ≠ rsp + BitVec.ofNat 64 j) :
      ∀ rem written (s f : Cpu) {tr : List (Val × Instr)},
        written + rem = n →
        s.ms = none →
        s.rip = calleeBase + 5#64 →
        s.flags.df = false →
        s.regs.get .rax = 0#64 →
        s.regs.get .rdi = addr (dst + written) →
        s.regs.get .rcx = BitVec.ofNat 64 rem →
        s.regs.get .rsp = rsp →
        bytesLoaded zBytes calleeBase s.mem →
        canonical (s.mem.readSize .q rsp) = true →
        Run (fetchAt zBytes zInstrAt calleeBase) s tr f →
        closes 0 tr = true →
        tr = repTrace calleeBase rem ∧
        (observe s (tr.map Prod.snd)).length = rem + 2 ∧
        (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
          [⟨false, rsp, 8⟩] ∧
        ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true)).flatMap
            DataAccess.addresses =
          (List.range rem).map (fun j => addr (dst + (written + j))) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
        (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = rsp) := by
  intro rem
  induction rem with
  | zero =>
    intro written s f tr hsum hlive hrip hdf hrax hrdi hrcx hrsp hload hcanon hrun hcl
    have hpc5 : s.rip = calleeBase + BitVec.ofNat 64 5 := hrip
    have hf5 : fetchAt zBytes zInstrAt calleeBase s = some c5 :=
      fetchAt_of_loaded zBytes zInstrAt calleeBase s 5 c5 hload hpc5 rfl (by decide)
    rcases hrun with _ | ⟨_, hf5', hrun1⟩
    · simp [closes] at hcl
    · rw [hf5] at hf5'; cases hf5'
      obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step c5 s := ⟨_, rfl⟩
      have hs1_eq : s1 = { s with rip := s.rip + 2#64 } := hs1_def ▸ c_step_5_zero s hlive hrcx
      have hpc7 : s1.rip = calleeBase + BitVec.ofNat 64 7 := by
        rw [hs1_eq]; dsimp only; rw [hrip, BitVec.add_assoc]; rfl
      have hload1 : bytesLoaded zBytes calleeBase s1.mem := by rw [hs1_eq]; exact hload
      have hf7 : fetchAt zBytes zInstrAt calleeBase s1 = some c7 :=
        fetchAt_of_loaded zBytes zInstrAt calleeBase s1 7 c7 hload1 hpc7 rfl (by decide)
      rw [← hs1_def] at hrun1
      rcases hrun1 with _ | ⟨_, hf7', hrun2⟩
      · simp [closes, isReturn, isCall] at hcl
      · rw [hf7] at hf7'; cases hf7'
        rcases hrun2 with _ | ⟨_, _, _⟩
        · have hobs : observe s [c5, c7] = [(s, c5), (s1, c7)] := by
            simp only [observe, hs1_def]
          have hs1_rsp : s1.regs.get .rsp = rsp := by rw [hs1_eq]; exact hrsp
          refine ⟨by rw [hrip, hpc7]; rfl, rfl, ?_, ?_, ?_, ?_⟩
          · simp [hobs, accessList, accessOf, dataAccesses, operandAccess, c5, c7, hrcx, hs1_rsp]
          · simp [hobs, accessList, accessOf, dataAccesses, operandAccess, c5, c7, hrcx]
          · intro x hx
            simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl
          · intro x hx
            simp only [List.map_cons, List.map_nil, hobs, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hrsp
            · exact hs1_rsp
        · simp [closes, isReturn, isCall] at hcl
  | succ rem ih =>
    intro written s f tr hsum hlive hrip hdf hrax hrdi hrcx hrsp hload hcanon hrun hcl
    have hpc5 : s.rip = calleeBase + BitVec.ofNat 64 5 := hrip
    have hf5 : fetchAt zBytes zInstrAt calleeBase s = some c5 :=
      fetchAt_of_loaded zBytes zInstrAt calleeBase s 5 c5 hload hpc5 rfl (by decide)
    rcases hrun with _ | ⟨_, hf5', hrun1⟩
    · simp [closes] at hcl
    · rw [hf5] at hf5'; cases hf5'
      have hcx_ne : s.regs.get .rcx ≠ 0#64 := by
        rw [hrcx]; intro h0
        have hn := congrArg BitVec.toNat h0
        have hlt : rem + 1 < 2 ^ 64 := by omega
        have hz : (0#64 : Val).toNat = 0 := rfl
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hz] at hn
      obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step c5 s := ⟨_, rfl⟩
      have hs1_eq : s1 = { s with
          mem := s.mem.write (s.regs.get .rdi) 0#8
          regs := ((s.regs.set .rdi (s.regs.get .rdi + 1#64)).set .rcx (s.regs.get .rcx - 1#64)) } :=
        hs1_def ▸ c_step_5_nonzero s hlive hcx_ne hdf hrax
      have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hlive
      have hs1_rip : s1.rip = calleeBase + 5#64 := by rw [hs1_eq]; exact hrip
      have hs1_df : s1.flags.df = false := by rw [hs1_eq]; exact hdf
      have hs1_rax : s1.regs.get .rax = 0#64 := by
        rw [hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
        exact hrax
      have hs1_rdi : s1.regs.get .rdi = addr (dst + (written + 1)) := by
        rw [hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, hrdi]
        simp only [addr, ← BitVec.ofNat_add, Nat.add_assoc]
      have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 rem := by
        rw [hs1_eq]; dsimp only
        rw [Regs.get_set_same, hrcx]
        apply BitVec.eq_of_toNat_eq
        have hlt1 : rem + 1 < 2 ^ 64 := by omega
        have hlt2 : rem < 2 ^ 64 := by omega
        rw [BitVec.toNat_sub]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
        omega
      have hs1_rsp : s1.regs.get .rsp = rsp := by
        rw [hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
        exact hrsp
      have hdisjW : ¬((addr (dst + written) - calleeBase).toNat < zBytes.size) :=
        hdisjCode written (by omega)
      have hs1_load : bytesLoaded zBytes calleeBase s1.mem := by
        rw [hs1_eq]; dsimp only; rw [hrdi]
        exact zBytes_loaded_write_outside hload 0#8 hdisjW
      have hs1_canon : canonical (s1.mem.readSize .q rsp) = true := by
        rw [hs1_eq]; dsimp only; rw [hrdi]
        have hread_eq : (s.mem.write (addr (dst + written)) 0#8).readSize .q rsp =
            s.mem.readSize .q rsp := by
          simp only [Mem.readSize]
          have h8 := readN_write_outside_all s.mem (addr (dst + written)) 0#8 rsp
            (fun j hj => hdisjRsp j hj written (by omega)) 8 0 (by omega)
          simpa [BitVec.add_zero] using h8
        rw [hread_eq]; exact hcanon
      rw [← hs1_def] at hrun1
      obtain ⟨htr1, hlen1, hrd1, hwr1, hnc1, hrsp1⟩ :=
        ih (written + 1) s1 f (by omega) hs1_live hs1_rip hs1_df hs1_rax hs1_rdi hs1_rcx
          hs1_rsp hs1_load hs1_canon hrun1 (by simpa [closes, isReturn, isCall] using hcl)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [htr1, hrip]; rfl
      · simp [htr1, List.map_cons, observe, ← hs1_def] at hlen1 ⊢; omega
      · simp only [List.map_cons, observe, ← hs1_def, accessList, List.flatMap_cons,
          List.filter_append]
        have ha5 : ((accessOf c5 s).filter (·.write == false)) = [] := by
          simp [accessOf, dataAccesses, hcx_ne]
        rw [ha5, List.nil_append]
        exact hrd1
      · simp only [List.map_cons, observe, ← hs1_def, accessList, List.flatMap_cons,
          List.filter_append, List.flatMap_append]
        have ha5 : (((accessOf c5 s).filter (·.write == true)).flatMap DataAccess.addresses) =
            [addr (dst + written)] := by
          simp [accessOf, dataAccesses, hcx_ne, DataAccess.addresses, hrdi]
        dsimp only [accessList] at hwr1
        rw [ha5, List.singleton_append, hwr1]
        rw [show rem + 1 = 1 + rem by omega, List.range_add]
        simp [Nat.add_assoc]
      · intro x hx
        simp only [List.map_cons, observe, ← hs1_def, List.mem_cons] at hx
        rcases hx with rfl | hx
        · rfl
        · exact hnc1 x hx
      · intro x hx
        simp only [List.map_cons, observe, ← hs1_def, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hrsp
        · exact hrsp1 x hx

private theorem readLE_eq_of_pointwise (m1 m2 : Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by
      simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

private theorem callee_trace_info {calleeBase : Val} {dst n : Nat}
    (hfit : Fits dst n) (hn64 : n < 2 ^ 64)
    (hdisjCode : ∀ i < n, ¬((addr (dst + i) - calleeBase).toNat < zBytes.size))
    {s f : Cpu} {tr : List (Val × Instr)}
    (hload : bytesLoaded zBytes calleeBase s.mem)
    (hlive : s.ms = none)
    (hpc : s.rip = calleeBase)
    (hdf : s.flags.df = false)
    (hrdi : s.regs.get .rdi = addr dst)
    (hrsi : s.regs.get .rsi = BitVec.ofNat 64 n)
    (hdisjStack : ∀ j < 8, ∀ i < n, addr (dst + i) ≠ s.regs.get .rsp + BitVec.ofNat 64 j)
    (hcanonRet : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (hrun : Run (fetchAt zBytes zInstrAt calleeBase) s tr f)
    (hcl : closes 0 tr = true) :
    tr.length = n + 4 ∧
    (accessList (observe s (tr.map Prod.snd))).filter (·.write == false) =
      [⟨false, s.regs.get .rsp, 8⟩] ∧
    ((accessList (observe s (tr.map Prod.snd))).filter (·.write == true)).flatMap
        DataAccess.addresses =
      (List.range n).map (fun j => addr (dst + j)) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), isCall x.2 = false) ∧
    (∀ x ∈ observe s (tr.map Prod.snd), x.1.regs.get .rsp = s.regs.get .rsp) := by
  have hpc0 : s.rip = calleeBase + BitVec.ofNat 64 0 := by simpa using hpc
  have hf0 : fetchAt zBytes zInstrAt calleeBase s = some c0 :=
    fetchAt_of_loaded zBytes zInstrAt calleeBase s 0 c0 hload hpc0 rfl (by decide)
  rcases hrun with _ | ⟨_, hf0', hrun1⟩
  · simp [closes] at hcl
  · rw [hf0] at hf0'; cases hf0'
    obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step c0 s := ⟨_, rfl⟩
    have hs1_eq : s1 = { s with regs := s.regs.set .rcx (s.regs.get .rsi), rip := s.rip + 3#64 } :=
      hs1_def ▸ c_step_0 s hlive
    have hpc3 : s1.rip = calleeBase + BitVec.ofNat 64 3 := by
      rw [hs1_eq]; dsimp only; rw [hpc0, BitVec.add_assoc]; rfl
    have hload1 : bytesLoaded zBytes calleeBase s1.mem := by rw [hs1_eq]; exact hload
    have hf3 : fetchAt zBytes zInstrAt calleeBase s1 = some c3 :=
      fetchAt_of_loaded zBytes zInstrAt calleeBase s1 3 c3 hload1 hpc3 rfl (by decide)
    rw [← hs1_def] at hrun1
    rcases hrun1 with _ | ⟨_, hf3', hrun2⟩
    · simp [closes, isReturn, isCall] at hcl
    · rw [hf3] at hf3'; cases hf3'
      obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step c3 s1 := ⟨_, rfl⟩
      have hs2_eq : s2 = { s1 with
          regs := s1.regs.set .rax 0#64
          flags := Flags.logic .d 0#64 (s1.oracle.bits s1.oracle.cursor) s1.flags
          oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
          rip := s1.rip + 2#64 } :=
        hs2_def ▸ c_step_3 s1 (by rw [hs1_eq]; exact hlive)
      have hlive2 : s2.ms = none := by rw [hs2_eq, hs1_eq]; exact hlive
      have hpc5 : s2.rip = calleeBase + 5#64 := by
        rw [hs2_eq]; dsimp only; rw [hpc3, BitVec.add_assoc]; rfl
      have hdf2 : s2.flags.df = false := by rw [hs2_eq, hs1_eq]; exact hdf
      have hrax2 : s2.regs.get .rax = 0#64 := by rw [hs2_eq]; dsimp only; rw [Regs.get_set_same]
      have hrdi2 : s2.regs.get .rdi = addr (dst + 0) := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), Nat.add_zero]
        exact hrdi
      have hrcx2 : s2.regs.get .rcx = BitVec.ofNat 64 n := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, hrsi]
      have hrsp2 : s2.regs.get .rsp = s.regs.get .rsp := by
        rw [hs2_eq, hs1_eq]; dsimp only
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)]
      have hload2 : bytesLoaded zBytes calleeBase s2.mem := by rw [hs2_eq]; exact hload1
      have hcanon2 : canonical (s2.mem.readSize .q (s.regs.get .rsp)) = true := by
        rw [hs2_eq, hs1_eq]; exact hcanonRet
      rw [← hs2_def] at hrun2
      obtain ⟨htr2, _, hrd2, hwr2, hnc2, hrsp_loop⟩ :=
        callee_rep_loop_trace hfit hn64 hdisjCode (s.regs.get .rsp) hdisjStack n 0 s2 f
          (by omega) hlive2 hpc5 hdf2 hrax2 hrdi2 hrcx2 hrsp2 hload2 hcanon2 hrun2
          (by simpa [closes, isReturn, isCall] using hcl)
      have hobs : observe s (c0 :: c3 :: (repTrace calleeBase n).map Prod.snd) =
          (s, c0) :: (s1, c3) :: observe s2 ((repTrace calleeBase n).map Prod.snd) := by
        simp only [observe, hs1_def, hs2_def]
      have hs1_rsp : s1.regs.get .rsp = s.regs.get .rsp := by
        rw [hs1_eq]; dsimp only; exact Regs.get_set_ne _ _ _ _ (by decide)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [htr2, repTrace_length]
      · rw [htr2]; simp only [List.map_cons]; rw [hobs]
        simp only [accessList, List.flatMap_cons, List.filter_append]
        have ha0 : (accessOf c0 s).filter (·.write == false) = [] := rfl
        have ha3 : (accessOf c3 s1).filter (·.write == false) = [] := rfl
        rw [ha0, ha3, List.nil_append, List.nil_append, ← htr2]
        exact hrd2
      · rw [htr2]; simp only [List.map_cons]; rw [hobs]
        simp only [accessList, List.flatMap_cons, List.filter_append, List.flatMap_append]
        have ha0 : ((accessOf c0 s).filter (·.write == true)).flatMap DataAccess.addresses = [] := rfl
        have ha3 : ((accessOf c3 s1).filter (·.write == true)).flatMap DataAccess.addresses = [] := rfl
        rw [ha0, ha3, List.nil_append, List.nil_append, ← htr2]
        simpa [accessList] using hwr2
      · intro x hx
        rw [List.map_cons, List.map_cons, observe, observe, ← hs1_def, ← hs2_def] at hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · rfl
        · rfl
        · exact hnc2 x hx
      · intro x hx
        rw [List.map_cons, List.map_cons, observe, observe, ← hs1_def, ← hs2_def] at hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · rfl
        · exact hs1_rsp
        · exact hrsp_loop x hx


private theorem readN_write2_outside (mem : Mem) (a1 a2 : Nat) (v1 v2 p : Val)
    (hf1 : Fits a1 8) (hf2 : Fits a2 8)
    (hd1 : ∀ j < 8, ¬Within a1 8 (p + BitVec.ofNat 64 j))
    (hd2 : ∀ j < 8, ¬Within a2 8 (p + BitVec.ofNat 64 j)) :
    ((mem.writeSize .q (addr a1) v1).writeSize .q (addr a2) v2).readSize .q p = mem.readSize .q p := by
  have hreadN : ∀ k (hk : k ≤ 8) (off : Nat) (hoff : off + k ≤ 8),
      ((mem.writeN (addr a1) v1 8).writeN (addr a2) v2 8).readN (p + BitVec.ofNat 64 off) k =
      mem.readN (p + BitVec.ofNat 64 off) k := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro hk off hoff
      simp only [Mem.readN]
      have hw1 : ((mem.writeN (addr a1) v1 8).writeN (addr a2) v2 8).read (p + BitVec.ofNat 64 off) =
          mem.read (p + BitVec.ofNat 64 off) := by
        rw [writeN_read_outside_within _ _ 8 a2 hf2 _ (hd2 off (by omega))]
        rw [writeN_read_outside_within _ _ 8 a1 hf1 _ (hd1 off (by omega))]
      have hadd : p + BitVec.ofNat 64 off + 1 = p + BitVec.ofNat 64 (off + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
      rw [hw1, hadd, ih (by omega) (off + 1) (by omega)]
  have h8 := hreadN 8 (Nat.le_refl _) 0 (by omega)
  simp only [Mem.readSize, Mem.writeSize] at h8 ⊢
  simpa [BitVec.add_zero] using h8

/-! ## Main Simulation & Contract Theorems -/

private theorem eval_fn (e : Contract.Env) (m : Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Contract.Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) (hentry : spec.entry m a) :
    ∃ f trace,
      Run e.fetch e.cpu trace f ∧
      closes 0 trace = true ∧
      trace.length = 8 * a.n + 9 ∧
      listOffset f.mem.read a.list = 24 ∧
      listCount f.mem.read a.list = a.n ∧
      Zero.ZeroBytes f.mem.read (a.list + 24) (8 * a.n) ∧
      (∀ p, ¬spec.writable m a p → ¬stack e p → f.mem.read p = m p) ∧
      Returned e f ∧
      dataBytes e false (observe e.cpu (trace.map Prod.snd)) = [] ∧
      dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
        ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k) ++
         (List.range 8).map (fun k => e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k) ++
         (List.range (8 * a.n)).map (fun k => addr (a.list + 24 + k))) ∧
      calls e (observe e.cpu (trace.map Prod.snd)) = [] ∧
      stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
  rcases hfix with ⟨htextSize, hentryOff, _, calleeBase, hdisp32, hCalleeAuth, hCalleeDisj, hfetch, hloaded⟩
  let disp := calleeBase - (e.base + 25#64)
  have hloadPair : bytesLoaded (linkedBytes disp) e.base e.cpu.mem ∧
      bytesLoaded zBytes calleeBase e.cpu.mem := by simpa [hloaded] using hadm.loaded
  have hdisjCode : ∀ p, (p - e.base).toNat < bytes0.size →
      ¬((p - calleeBase).toNat < zBytes.size) :=
    fun p hp => hCalleeDisj p (by simpa [code, htextSize] using hp)
  have hfitList : Fits a.list (24 + 8 * a.n) := hentry.2.2
  have hlt24 : a.list + 24 < 2 ^ 64 := hentry.2.1
  have hrdi0 : e.cpu.regs.get .rdi = addr a.list := by
    simpa [argsList, ZeroDeltas.argsList, sysvArgRegs] using hadm.argValues 0 (by simp [argsList, ZeroDeltas.argsList])
  have hrsi0 : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.n := by
    simpa [argsList, ZeroDeltas.argsList, sysvArgRegs] using hadm.argValues 1 (by simp [argsList, ZeroDeltas.argsList])
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentryOff]
  have hf0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base e.cpu 0 i0 hloadPair.1 hpc0 rfl
      (by rw [linkedBytes_size]; decide)]
  -- Step 0: movq $24, 8(%rdi)
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq : s1 = { e.cpu with
      mem := e.cpu.mem.writeSize .q (e.cpu.regs.get .rdi + 8#64) 24#64
      rip := e.cpu.rip + 8#64 } := hs1_def ▸ step_i0 e.cpu hadm.live
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hadm.live
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 8 := by
    rw [hs1_eq]; dsimp only; rw [hpc0, BitVec.add_assoc]; rfl
  have haddr8 : e.cpu.regs.get .rdi + 8#64 = addr (a.list + 8) := by
    rw [hrdi0]; exact addr_add_nat a.list 8 (by unfold Fits at hfitList; omega)
  have hdisj8_code : ∀ k < (linkedBytes disp).size,
      ¬Within (a.list + 8) 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hw' : spec.writable m a (e.base + BitVec.ofNat 64 k) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hcode_p : code e (e.base + BitVec.ofNat 64 k) := by
      unfold code; rw [htextSize, bytes0_size]
      rw [linkedBytes_size] at hk
      have hk64 : k < 2 ^ 64 := by omega
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      exact hk
    exact hadm.dataApart _ hw' hcode_p
  have hdisj8_callee : ∀ k < zBytes.size,
      ¬Within (a.list + 8) 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hw' : spec.writable m a (calleeBase + BitVec.ofNat 64 k) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hnw := (hCalleeAuth (calleeBase + BitVec.ofNat 64 k) (by
      have hk64 : k < 2 ^ 64 := by rw [zBytes_size] at hk; omega
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      exact hk)).2.2
    exact hnw (hadm.writePerm _ hw').2
  have hs1_load_caller : bytesLoaded (linkedBytes disp) e.base s1.mem := by
    rw [hs1_eq]; dsimp only; rw [haddr8]
    refine ⟨hloadPair.1.1, fun k => ⟨(hloadPair.1.2 k).1, ?_⟩⟩
    change (e.cpu.mem.writeN (addr (a.list + 8)) 24#64 8).read _ = _
    rw [writeN_read_outside_within _ _ 8 (a.list + 8) (by unfold Fits at hfitList; omega) _
      (hdisj8_code k.val k.isLt)]
    exact (hloadPair.1.2 k).2
  have hs1_load_callee : bytesLoaded zBytes calleeBase s1.mem := by
    rw [hs1_eq]; dsimp only; rw [haddr8]
    refine ⟨hloadPair.2.1, fun k => ⟨(hloadPair.2.2 k).1, ?_⟩⟩
    change (e.cpu.mem.writeN (addr (a.list + 8)) 24#64 8).read _ = _
    rw [writeN_read_outside_within _ _ 8 (a.list + 8) (by unfold Fits at hfitList; omega) _
      (hdisj8_callee k.val k.isLt)]
    exact (hloadPair.2.2 k).2
  have hf8 : e.fetch s1 = some i8 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s1 8 i8 hs1_load_caller hs1_rip rfl
      (by rw [linkedBytes_size]; decide)]
  -- Step 1: mov %rsi, 16(%rdi)
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = X86.step i8 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = { s1 with
      mem := s1.mem.writeSize .q (s1.regs.get .rdi + 16#64) (s1.regs.get .rsi)
      rip := s1.rip + 4#64 } := hs2_def ▸ step_i8 s1 hs1_live
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 12 := by
    rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs1_rdi : s1.regs.get .rdi = addr a.list := by rw [hs1_eq]; exact hrdi0
  have hs1_rsi : s1.regs.get .rsi = BitVec.ofNat 64 a.n := by rw [hs1_eq]; exact hrsi0
  have haddr16 : s1.regs.get .rdi + 16#64 = addr (a.list + 16) := by
    rw [hs1_rdi]; exact addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)
  have hdisj16_code : ∀ k < (linkedBytes disp).size,
      ¬Within (a.list + 16) 8 (e.base + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hw' : spec.writable m a (e.base + BitVec.ofNat 64 k) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hcode_p : code e (e.base + BitVec.ofNat 64 k) := by
      unfold code; rw [htextSize, bytes0_size]
      rw [linkedBytes_size] at hk
      have hk64 : k < 2 ^ 64 := by omega
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      exact hk
    exact hadm.dataApart _ hw' hcode_p
  have hdisj16_callee : ∀ k < zBytes.size,
      ¬Within (a.list + 16) 8 (calleeBase + BitVec.ofNat 64 k) := by
    intro k hk hw
    have hw' : spec.writable m a (calleeBase + BitVec.ofNat 64 k) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hnw := (hCalleeAuth (calleeBase + BitVec.ofNat 64 k) (by
      have hk64 : k < 2 ^ 64 := by rw [zBytes_size] at hk; omega
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
      exact hk)).2.2
    exact hnw (hadm.writePerm _ hw').2
  have hs2_load_caller : bytesLoaded (linkedBytes disp) e.base s2.mem := by
    rw [hs2_eq]; dsimp only; rw [haddr16]
    refine ⟨hs1_load_caller.1, fun k => ⟨(hs1_load_caller.2 k).1, ?_⟩⟩
    change (s1.mem.writeN (addr (a.list + 16)) (s1.regs.get .rsi) 8).read _ = _
    rw [writeN_read_outside_within _ _ 8 (a.list + 16) (by unfold Fits at hfitList; omega) _
      (hdisj16_code k.val k.isLt)]
    exact (hs1_load_caller.2 k).2
  have hs2_load_callee : bytesLoaded zBytes calleeBase s2.mem := by
    rw [hs2_eq]; dsimp only; rw [haddr16]
    refine ⟨hs1_load_callee.1, fun k => ⟨(hs1_load_callee.2 k).1, ?_⟩⟩
    change (s1.mem.writeN (addr (a.list + 16)) (s1.regs.get .rsi) 8).read _ = _
    rw [writeN_read_outside_within _ _ 8 (a.list + 16) (by unfold Fits at hfitList; omega) _
      (hdisj16_callee k.val k.isLt)]
    exact (hs1_load_callee.2 k).2
  have hf12 : e.fetch s2 = some i12 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s2 12 i12 hs2_load_caller hs2_rip rfl
      (by rw [linkedBytes_size]; decide)]
  -- Step 2: add $24, %rdi
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = X86.step i12 s2 := ⟨_, rfl⟩
  have hstep3 := step_i12 s2 hs2_live
  rw [← hs3_def] at hstep3
  obtain ⟨hs3_live, hs3_mem, hs3_rip', hs3_df', hs3_rdi', hs3_other⟩ := hstep3
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 16 := by
    rw [hs3_rip', hs2_rip, BitVec.add_assoc]; rfl
  have hs3_load_caller : bytesLoaded (linkedBytes disp) e.base s3.mem := by
    rw [hs3_mem]; exact hs2_load_caller
  have hs3_load_callee : bytesLoaded zBytes calleeBase s3.mem := by
    rw [hs3_mem]; exact hs2_load_callee
  have hf16 : e.fetch s3 = some i16 := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s3 16 i16 hs3_load_caller hs3_rip rfl
      (by rw [linkedBytes_size]; decide)]
  -- Step 3: shl $3, %rsi
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = X86.step i16 s3 := ⟨_, rfl⟩
  have hstep4 := step_i16 s3 hs3_live
  rw [← hs4_def] at hstep4
  obtain ⟨hs4_live, hs4_mem, hs4_rip', hs4_df', hs4_rsi', hs4_other⟩ := hstep4
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 20 := by
    rw [hs4_rip', hs3_rip, BitVec.add_assoc]; rfl
  have hs4_load_caller : bytesLoaded (linkedBytes disp) e.base s4.mem := by
    rw [hs4_mem]; exact hs3_load_caller
  have hs4_load_callee : bytesLoaded zBytes calleeBase s4.mem := by
    rw [hs4_mem]; exact hs3_load_callee
  have hf20 : e.fetch s4 = some (i20 disp) := by
    rw [hfetch]; simp only [combinedFetch]
    rw [fetchAt_of_loaded (linkedBytes disp) (instrAt disp) e.base s4 20 (i20 disp) hs4_load_caller hs4_rip rfl
      (by rw [linkedBytes_size]; dsimp only [i20]; omega)]
  -- Step 4: jmp rel32
  have hrip_cb : s4.rip + 5#64 + disp = calleeBase := by
    rw [hs4_rip]; dsimp only [disp]
    change e.base + BitVec.ofNat 64 20 + 5#64 + (calleeBase - (e.base + 25#64)) = calleeBase
    bv_omega
  have hcanon_cb : canonical (s4.rip + 5#64 + disp) = true := by
    have hcb : canonical calleeBase = true := by
      simpa using (hloadPair.2.2 ⟨0, by decide⟩).1
    rw [hrip_cb]; exact hcb
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = X86.step (i20 disp) s4 := ⟨_, rfl⟩
  have hstep5 := step_i20 s4 disp hs4_live hcanon_cb
  rw [← hs5_def] at hstep5
  obtain ⟨hs5_live, hs5_mem, hs5_rip', hs5_df', hs5_regs⟩ := hstep5
  have hs5_rip : s5.rip = calleeBase := hs5_rip'.trans hrip_cb
  have hs5_mem_eq : s5.mem = s2.mem := hs5_mem.trans (hs4_mem.trans hs3_mem)
  have hs5_load_callee : bytesLoaded zBytes calleeBase s5.mem := by
    rw [hs5_mem]; exact hs4_load_callee
  have hs2_rdi : s2.regs.get .rdi = addr a.list := by rw [hs2_eq]; exact hs1_rdi
  have hs2_rsi : s2.regs.get .rsi = BitVec.ofNat 64 a.n := by rw [hs2_eq]; exact hs1_rsi
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_eq, hs1_eq]
  have hs2_df : s2.flags.df = e.cpu.flags.df := by rw [hs2_eq, hs1_eq]
  have hs5_rdi : s5.regs.get .rdi = addr (a.list + 24) := by
    rw [hs5_regs, hs4_other .rdi (by decide), hs3_rdi', hs2_rdi]
    exact addr_add_nat a.list 24 hlt24
  have hs5_rsi : s5.regs.get .rsi = BitVec.ofNat 64 (8 * a.n) := by
    rw [hs5_regs, hs4_rsi', hs3_other .rsi (by decide), hs2_rsi]
    apply BitVec.eq_of_toNat_eq
    have hn64 : a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    have h8n64 : 8 * a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
      Nat.shiftLeft_eq, show (2 ^ 3 : Nat) = 8 from rfl, Nat.mul_comm a.n 8,
      Nat.mod_eq_of_lt h8n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8n64]
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_regs, hs4_other .rsp (by decide), hs3_other .rsp (by decide), hs2_rsp]
  have hs5_df : s5.flags.df = e.cpu.flags.df := by
    rw [hs5_df', hs4_df', hs3_df', hs2_df]
  have hs5_saved : ∀ g ∈ sysvCalleeSaved, s5.regs.get g = e.cpu.regs.get g := by
    intro g hg
    have hne_rdi : g ≠ .rdi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    have hne_rsi : g ≠ .rsi := by intro h; subst h; simp [sysvCalleeSaved] at hg
    rw [hs5_regs, hs4_other g hne_rsi, hs3_other g hne_rdi, hs2_eq, hs1_eq]
  have haddr16' : e.cpu.regs.get .rdi + 16#64 = addr (a.list + 16) := by
    rw [hrdi0]; exact addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)
  have hdisjRsp16 : ∀ j < 8, ¬Within (a.list + 16) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hw' : spec.writable m a (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hstk).2.2 hw'
  have hdisjRsp8 : ∀ j < 8, ¬Within (a.list + 8) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hw' : spec.writable m a (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within at hw ⊢; omega
    have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hstk).2.2 hw'
  have hfit8 : Fits (a.list + 8) 8 := by unfold Fits at hfitList ⊢; omega
  have hfit16 : Fits (a.list + 16) 8 := by unfold Fits at hfitList ⊢; omega
  have hs2_read_rsp : s2.mem.readSize .q (e.cpu.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hs2_eq]; dsimp only; rw [hs1_eq]; dsimp only
    rw [haddr16', haddr8]
    exact readN_write2_outside e.cpu.mem (a.list + 8) (a.list + 16) 24#64 (e.cpu.regs.get .rsi)
      (e.cpu.regs.get .rsp) hfit8 hfit16 hdisjRsp8 hdisjRsp16
  have hs5_retCanon : canonical (s5.mem.readSize .q (s5.regs.get .rsp)) = true := by
    rw [hs5_rsp, hs5_mem_eq, hs2_read_rsp]
    exact hadm.returnCanonical
  -- Compose with `Lantern.X86_64.lantern_zero`
  let cArgs : Lantern.Reference.Zero.Args := ⟨a.list + 24, 8 * a.n⟩
  have hcEnt : Lantern.Reference.Zero.spec.entry s5.mem.read cArgs :=
    zeroEntry_of_entry (m := m) hentry
  let eC : Contract.Env :=
    { base := calleeBase
      textSize := zBytes.size
      fetch := fetchAt zBytes zInstrAt calleeBase
      loaded := bytesLoaded zBytes calleeBase
      valid := True
      calleeName := e.calleeName
      cpu := s5
      authority := e.authority
      bound := 8
      entryOffset := 0 }
  have hcAdm : Lantern.X86_64.lantern_zero.machine.admissible eC s5.mem.read cArgs := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, rfl⟩
    refine
      { valid := trivial
        loaded := hs5_load_callee
        live := hs5_live
        pc := by simpa [eC] using hs5_rip
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.Zero.argsList]
        argFit := by
          intro x hx
          simp only [cArgs, Lantern.Reference.Zero.argsList, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> unfold Fits at hfitList <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => simpa [eC, cArgs, Lantern.Reference.Zero.argsList, sysvArgRegs, addr] using hs5_rdi
          | 1 => simpa [eC, cArgs, Lantern.Reference.Zero.argsList, sysvArgRegs] using hs5_rsi
          | _ + 2 => change _ < 2 at hi; omega
        direction := by rw [hs5_df]; exact hadm.direction
        aligned := by rw [hs5_rsp]; exact hadm.aligned
        stackFits := by
          rw [hs5_rsp]
          have hsf := hadm.stackFits
          rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl] at hsf
          exact hsf
        returnCanonical := hs5_retCanon
        stackApart := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
            simpa [eC, hs5_rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · intro hc; exact (hCalleeAuth p hc).2.2 (hadm.stackPerm p hp').2
          · exact fun h => False.elim h
          · intro hw; exact (hadm.stackApart p hp').2.2 (writable_zero_subset (m := m) hw)
        dataApart := fun p hp hc => (hCalleeAuth p hc).2.2 (hadm.writePerm p (writable_zero_subset (m := m) hp)).2
        codePerm := fun p hc => ⟨(hCalleeAuth p hc).1, (hCalleeAuth p hc).2.1⟩
        stackPerm := fun p hp => by
          have hp' : stack e p := by
            unfold stack stackLow at hp ⊢; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
            simpa [eC, hs5_rsp] using hp
          exact hadm.stackPerm p hp'
        readPerm := fun _ h => False.elim h
        writePerm := fun p hp => hadm.writePerm p (writable_zero_subset (m := m) hp) }
  obtain ⟨⟨fc, runC, trC, hrunC, hclC, rfl⟩, hForallC⟩ :=
    Lantern.X86_64.lantern_zero.equal eC s5.mem.read cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc trC) ⟨trC, hrunC, hclC, rfl⟩
  have hfitC : Fits (a.list + 24) (8 * a.n) := by unfold Fits at hfitList ⊢; omega
  have hdisjC_code : ∀ i < 8 * a.n, ¬((addr (a.list + 24 + i) - calleeBase).toNat < zBytes.size) := by
    intro i hi hbad
    have hw : spec.writable m a (addr (a.list + 24 + i)) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
      have hlt64 : a.list + 24 + i < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    exact (hCalleeAuth _ hbad).2.2 (hadm.writePerm _ hw).2
  have hdisjC_stack : ∀ j < 8, ∀ i < 8 * a.n,
      addr (a.list + 24 + i) ≠ s5.regs.get .rsp + BitVec.ofNat 64 j := by
    intro j hj i hi heq
    have hw : spec.writable m a (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
      rw [← heq]
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
      have hlt64 : a.list + 24 + i < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    have hstk : stack e (s5.regs.get .rsp + BitVec.ofNat 64 j) := by
      rw [hs5_rsp]; unfold stack stackLow; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
      have hlow : e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8 = e.cpu.regs.get .rsp := by bv_omega
      rw [hlow, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hstk).2.2 hw
  obtain ⟨hlenC, hreadsC, hwritesC, hnocallC, hrspC⟩ :=
    callee_trace_info hfitC (by unfold Fits at hfitList; omega) hdisjC_code hs5_load_callee hs5_live hs5_rip
      (hs5_df.trans hadm.direction) hs5_rdi hs5_rsi
      hdisjC_stack hs5_retCanon hrunC hclC
  -- Lift callee Run & prepend 5 prefix instructions
  have hAgree : ∀ s i, fetchAt zBytes zInstrAt calleeBase s = some i → e.fetch s = some i := by
    intro s i hf; rw [hfetch]; exact fetchAt_callee_lift disp e.base calleeBase hdisjCode s i hf
  have hrunC_lifted : Run e.fetch s5 trC fc := run_mono hAgree hrunC
  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i8), (s2.rip, i12), (s3.rip, i16), (s4.rip, i20 disp)] ++ trC
  have hrun : Run e.fetch e.cpu trace fc :=
    .step hadm.live hf0 (hs1_def ▸ .step hs1_live hf8 (hs2_def ▸ .step hs2_live hf12
      (hs3_def ▸ .step hs3_live hf16 (hs4_def ▸ .step hs4_live hf20 (hs5_def ▸ hrunC_lifted)))))
  have hcl : closes 0 trace = true := by
    dsimp only [trace]
    rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.cons_append, List.nil_append]
    rw [closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl),
        closes_prefix_noncall_nonret (by rfl) (by rfl), hclC]
  have hlen : trace.length = 8 * a.n + 9 := by
    simp [trace, hlenC]
  -- Post-memory properties
  have hs2_off : listOffset s2.mem.read a.list = 24 := by
    change readLE s2.mem.read (a.list + 8) 8 = 24
    have hdisj : ∀ j < 8, ¬Within (a.list + 16) 8 (addr (a.list + 8 + j)) := by
      intro j hj hw; unfold Within at hw
      have hlt64 : a.list + 8 + j < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at hw; omega
    have h1 : ∀ j < 8, s2.mem.read (addr (a.list + 8 + j)) =
        (e.cpu.mem.writeN (addr (a.list + 8)) 24#64 8).read (addr (a.list + 8 + j)) := by
      intro j hj
      rw [hs2_eq]; dsimp only [Mem.writeSize, Size.bytes]; rw [haddr16]
      rw [writeN_read_outside_within _ _ 8 (a.list + 16) (by unfold Fits at hfitList; omega) _ (hdisj j hj)]
      rw [hs1_eq]; dsimp only [Mem.writeSize, Size.bytes]; rw [haddr8]
    have hread_eq : readLE s2.mem.read (a.list + 8) 8 =
        readLE (e.cpu.mem.writeN (addr (a.list + 8)) 24#64 8).read (a.list + 8) 8 :=
      readLE_eq_of_pointwise _ _ (a.list + 8) 8 h1
    have hval : readLE (e.cpu.mem.writeN (addr (a.list + 8)) 24#64 8).read (a.list + 8) 8 = 24 := by
      rw [readLE_write8 _ (a.list + 8) 24#64 (by unfold Fits at hfitList; omega)]
      decide
    exact hread_eq.trans hval
  have hs2_cnt : listCount s2.mem.read a.list = a.n := by
    change readLE s2.mem.read (a.list + 16) 8 = a.n
    rw [hs2_eq]; dsimp only [Mem.writeSize, Size.bytes]; rw [haddr16, hs1_rsi]
    rw [readLE_write8 _ (a.list + 16) (BitVec.ofNat 64 a.n) (by unfold Fits at hfitList; omega)]
    have hn64 : a.n < 2 ^ 64 := by unfold Fits at hfitList; omega
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hfc_same_hdr : ∀ i < 16, fc.mem.read (addr (a.list + 8 + i)) = s5.mem.read (addr (a.list + 8 + i)) := by
    intro i hi
    have hnw : ¬Zero.writable s5.mem.read cArgs (addr (a.list + 8 + i)) := by
      change ¬Within (a.list + 24) (8 * a.n) (addr (a.list + 8 + i))
      unfold Within
      have hlt64 : a.list + 8 + i < 2 ^ 64 := by unfold Fits at hfitList; omega
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
    have hnst : ¬Contract.stack eC (addr (a.list + 8 + i)) := by
      intro hst
      have hp' : stack e (addr (a.list + 8 + i)) := by
        unfold stack stackLow at hst ⊢; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
        simpa [eC, hs5_rsp] using hst
      have hw : spec.writable m a (addr (a.list + 8 + i)) := by
        change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
        have hlt64 : a.list + 8 + i < 2 ^ 64 := by unfold Fits at hfitList; omega
        simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]; omega
      exact (hadm.stackApart _ hp').2.2 hw
    exact hGC.unchanged _ hnw (fun h => h) hnst
  have hfc_off : listOffset fc.mem.read a.list = 24 := by
    change readLE fc.mem.read (a.list + 8) 8 = 24
    rw [← hs2_off]; change readLE fc.mem.read (a.list + 8) 8 = readLE s2.mem.read (a.list + 8) 8
    rw [← hs5_mem_eq]
    exact readLE_eq_of_pointwise _ _ (a.list + 8) 8 fun j hj => hfc_same_hdr j (by omega)
  have hfc_cnt : listCount fc.mem.read a.list = a.n := by
    change readLE fc.mem.read (a.list + 16) 8 = a.n
    rw [← hs2_cnt]; change readLE fc.mem.read (a.list + 16) 8 = readLE s2.mem.read (a.list + 16) 8
    rw [← hs5_mem_eq]
    exact readLE_eq_of_pointwise _ _ (a.list + 16) 8 fun j hj => by
      rw [show a.list + 16 + j = a.list + 8 + (8 + j) by omega]
      exact hfc_same_hdr (8 + j) (by omega)
  have hfc_zero : Zero.ZeroBytes fc.mem.read (a.list + 24) (8 * a.n) :=
    hGC.result
  have hUnch : ∀ p, ¬spec.writable m a p → ¬stack e p → fc.mem.read p = m p := by
    intro p hnw hnst
    have hnwC : ¬Zero.writable s5.mem.read cArgs p := fun hw => hnw (writable_zero_subset (m := m) hw)
    have hnstC : ¬Contract.stack eC p := by
      intro hst; apply hnst
      unfold stack stackLow at hst ⊢; rw [hbound, show spec.stackBound .x86_64 m a = 8 from rfl]
      simpa [eC, hs5_rsp] using hst
    have h1 := hGC.unchanged p hnwC (fun h => h) hnstC
    dsimp only [project] at h1
    rw [h1, hs5_mem_eq, hs2_eq]; dsimp only; rw [haddr16, hs1_eq]; dsimp only; rw [haddr8]
    have hnw16 : ¬Within (a.list + 16) 8 p := by
      intro hw; apply hnw; change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢; omega
    have hnw8 : ¬Within (a.list + 8) 8 p := by
      intro hw; apply hnw; change Within (a.list + 8) (16 + 8 * a.n) p; unfold Within at hw ⊢; omega
    dsimp only [Mem.writeSize, Size.bytes]
    rw [writeN_read_outside_within _ _ 8 (a.list + 16) (by unfold Fits at hfitList; omega) _ hnw16]
    rw [writeN_read_outside_within _ _ 8 (a.list + 8) (by unfold Fits at hfitList; omega) _ hnw8]
    exact hadm.memory p
  have hret : Returned e fc := by
    rcases hRetC with ⟨hripC, hrspC', hsavedC, hdfC⟩
    refine ⟨?_, ?_, ?_, hdfC⟩
    · rw [hripC, hs5_mem_eq, hs5_rsp, hs2_read_rsp]
    · rw [hrspC', hs5_rsp]
    · intro g hg; exact (hsavedC g hg).trans (hs5_saved g hg)
  -- Trace projections
  have hobs : observe e.cpu (trace.map Prod.snd) =
      [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)] ++
        observe s5 (trC.map Prod.snd) := by
    simp only [trace, List.map_cons, List.map_append, hs1_def, hs2_def, hs3_def, hs4_def, hs5_def]
    rfl
  have hb8 : e.bound = 8 := by rw [hbound]; rfl
  have hretFilt := ret_accesses_filtered e s5 c7 rfl (by rw [hb8]; omega) (by rw [hb8]; omega) hs5_rsp
  have hretAcc : accessOf c7 s5 = [⟨false, s5.regs.get .rsp, 8⟩] := rfl
  have hpre_no_read : dataBytes e false [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)] = [] := by
    unfold dataBytes
    have hfilt : (accessList [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)]).filter
        (fun x => x.write == false) = [] := by
      simp [accessList, accessOf, dataAccesses, operandAccess, i0, i8, i12, i16, i20]
    rw [hfilt]; rfl
  have hreads : dataBytes e false (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs, dataBytes_append, hpre_no_read, List.nil_append]
    unfold dataBytes
    rw [hreadsC]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := hretFilt.1
    rw [hretAcc] at h1
    simpa [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons] using h1
  have hs1_rdi_eq : s1.regs.get .rdi = e.cpu.regs.get .rdi := by rw [hs1_eq]
  have hpre_writes : dataBytes e true [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)] =
      (List.range 8).map (fun k => e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k) ++
      (List.range 8).map (fun k => e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k) := by
    unfold dataBytes
    have hflat : ((accessList [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)]).filter
        (fun x => x.write == true)).flatMap DataAccess.addresses =
        (List.range 8).map (fun k => e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k) ++
        (List.range 8).map (fun k => e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k) := by
      simp [accessList, accessOf, dataAccesses, operandAccess, Ea.addr, Ea.offset,
        i0, i8, i12, i16, i20, hs1_rdi_eq, Size.bytes, DataAccess.addresses]
    rw [hflat]
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [List.mem_append, List.mem_map, List.mem_range] at hp
    have hw : spec.writable m a p := by
      rcases hp with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      · change Within (a.list + 8) (16 + 8 * a.n) (e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k)
        rw [haddr8, addr_add_nat (a.list + 8) k (by unfold Fits at hfitList; omega)]
        unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 8 + k < 2 ^ 64)]; omega
      · change Within (a.list + 8) (16 + 8 * a.n) (e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k)
        rw [show e.cpu.regs.get .rdi + 16#64 = addr (a.list + 16) from by rw [hrdi0]; exact addr_add_nat a.list 16 (by unfold Fits at hfitList; omega)]
        rw [addr_add_nat (a.list + 16) k (by unfold Fits at hfitList; omega)]
        unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 16 + k < 2 ^ 64)]; omega
    have hns : ¬stack e p := fun hst => (hadm.stackApart p hst).2.2 hw
    have hnc : ¬code e p := fun hc => hadm.dataApart p hw hc
    simp [hns, hnc]
  have hpost_writes : dataBytes e true (observe s5 (trC.map Prod.snd)) =
      (List.range (8 * a.n)).map (fun k => addr (a.list + 24 + k)) := by
    unfold dataBytes
    rw [hwritesC]
    apply List.filter_eq_self.mpr
    intro p hp
    simp only [List.mem_map, List.mem_range] at hp
    rcases hp with ⟨k, hk, rfl⟩
    have hw : spec.writable m a (addr (a.list + 24 + k)) := by
      change Within (a.list + 8) (16 + 8 * a.n) _; unfold Within
      simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 24 + k < 2 ^ 64)]; omega
    have hns : ¬stack e (addr (a.list + 24 + k)) := fun hst => (hadm.stackApart _ hst).2.2 hw
    have hnc : ¬code e (addr (a.list + 24 + k)) := fun hc => hadm.dataApart _ hw hc
    simp [hns, hnc]
  have hwrites : dataBytes e true (observe e.cpu (trace.map Prod.snd)) =
      ((List.range 8).map (fun k => e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k) ++
       (List.range 8).map (fun k => e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k) ++
       (List.range (8 * a.n)).map (fun k => addr (a.list + 24 + k))) := by
    rw [hobs, dataBytes_append, hpre_writes, hpost_writes, List.append_assoc]
  have hcalls : calls e (observe e.cpu (trace.map Prod.snd)) = [] := by
    rw [hobs, calls_append]
    have h1 : calls e [(e.cpu, i0), (s1, i8), (s2, i12), (s3, i16), (s4, i20 disp)] = [] :=
      calls_eq_nil_of_no_call e _ fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl
    have h2 : calls e (observe s5 (trC.map Prod.snd)) = [] :=
      calls_eq_nil_of_no_call e _ hnocallC
    rw [h1, h2, List.nil_append]
  have hs1_rsp_eq : s1.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs1_eq]
  have hs2_rsp_eq : s2.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs2_eq, hs1_eq]
  have hs3_rsp_eq : s3.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs3_other .rsp (by decide), hs2_rsp_eq]
  have hs4_rsp_eq : s4.regs.get .rsp = e.cpu.regs.get .rsp := by rw [hs4_other .rsp (by decide), hs3_rsp_eq]
  have hstack : stackUse e (observe e.cpu (trace.map Prod.snd)) = 8 := by
    rw [hobs]
    apply stackUse_eq_of_const
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl | rfl | rfl) | hxC
      · change (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat = 8; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat = 8; rw [hs1_rsp_eq]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat = 8; rw [hs2_rsp_eq]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat = 8; rw [hs3_rsp_eq]; bv_omega
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat = 8; rw [hs4_rsp_eq]; bv_omega
      · rw [hrspC x hxC, hs5_rsp]; bv_omega
    · simp
  exact ⟨fc, trace, hrun, hcl, hlen, hfc_off, hfc_cnt, hfc_zero, hUnch, hret, hreads, hwrites, hcalls, hstack⟩

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hentry hadm
  rcases hadm with ⟨hfix, hadm_base, hbound⟩
  obtain ⟨f, trace, hrun, hcloses, hlen, hoff, hcnt, hzero, hUnch, hret, hreads, hwrites, hcalls, hstack⟩ :=
    eval_fn e m a hfix hadm_base hbound hentry
  refine ⟨⟨f, project e f trace, trace, hrun, hcloses, rfl⟩, ?_⟩
  intro f' run' hexec'
  rcases hexec' with ⟨trace', hrun', hcloses', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun' hcloses' hrun hcloses
  refine ⟨?_, hret⟩
  refine
    { result := ⟨by simp only [project]; exact hoff, by simp only [project]; exact hcnt,
                 by simp only [project]; exact hzero⟩
      writes := ?_
      reads := by intro p hp; simp only [project, hreads] at hp; cases hp
      unchanged := fun p hnw _ hnst => by simp only [project]; exact hUnch p hnw hnst
      rollback := fun _ p hs => False.elim hs
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by simp only [project, hcalls] at hc; cases hc
      stack := by simp only [project, hstack]; exact Nat.le_refl _
      steps := by simp only [project, hlen, stepBound]; exact Nat.le_refl _
      effects := rfl }
  · intro p hp
    simp only [project, hwrites, List.mem_append, List.mem_map, List.mem_range] at hp
    left
    have hrdi0 : e.cpu.regs.get .rdi = addr a.list := by
      simpa [argsList, ZeroDeltas.argsList, sysvArgRegs] using hadm_base.argValues 0 (by simp [argsList, ZeroDeltas.argsList])
    have hfitList : Fits a.list (24 + 8 * a.n) := hentry.2.2
    rcases hp with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩
    · change Within (a.list + 8) (16 + 8 * a.n) (e.cpu.regs.get .rdi + 8#64 + BitVec.ofNat 64 k)
      rw [hrdi0, addr_add_nat a.list 8 (by unfold Fits at hfitList; omega),
        addr_add_nat (a.list + 8) k (by unfold Fits at hfitList; omega)]
      unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 8 + k < 2 ^ 64)]; omega
    · change Within (a.list + 8) (16 + 8 * a.n) (e.cpu.regs.get .rdi + 16#64 + BitVec.ofNat 64 k)
      rw [hrdi0, addr_add_nat a.list 16 (by unfold Fits at hfitList; omega),
        addr_add_nat (a.list + 16) k (by unfold Fits at hfitList; omega)]
      unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 16 + k < 2 ^ 64)]; omega
    · change Within (a.list + 8) (16 + 8 * a.n) (addr (a.list + 24 + k))
      unfold Within; simp [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfitList; omega : a.list + 24 + k < 2 ^ 64)]; omega

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨hfix1, hadm1, hb1⟩ ⟨hfix2, hadm2, hb2⟩ hpub _ hex1 hex2
  obtain ⟨f1', tr1, hrun1, hcl1, hlen1, _, _, _, _, _, hrd1, hwr1, hcll1, _⟩ :=
    eval_fn e₁ m₁ a hfix1 hadm1 hb1 hent1
  obtain ⟨f2', tr2, hrun2, hcl2, hlen2, _, _, _, _, _, hrd2, hwr2, hcll2, _⟩ :=
    eval_fn e₂ m₂ a hfix2 hadm2 hb2 hent2
  rcases hex1 with ⟨tr1', hr1', hc1', rfl⟩
  rcases hex2 with ⟨tr2', hr2', hc2', rfl⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hr1' hc1' hrun1 hcl1
  obtain ⟨rfl, rfl⟩ := closes_unique hr2' hc2' hrun2 hcl2
  have hrdi_eq : e₁.cpu.regs.get .rdi = e₂.cpu.regs.get .rdi :=
    hpub.2.2.2.2.2.2.2 .rdi (by simp [sysvArgRegs])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [project, hrd1, hrd2, hwr1, hwr2, hcll1, hcll2, hrdi_eq, hlen1, hlen2]

section Witness

private def wBase : Val := 0x1000#64
private def wCalleeBase : Val := 0x1100#64
private def wDisp : Val := wCalleeBase - (wBase + 25#64)
private def wRsp : Val := 0x10008#64
private def wArgs : Args := ⟨0x20000, 2⟩

private def wBytes : ByteArray := linkedBytes wDisp

private def wMem : Mem :=
  { bytes := (mkCodeMem wBase wBytes).bytes ++ (mkCodeMem wCalleeBase zBytes).bytes }

private theorem wDisp_eq : wDisp = (wDisp.setWidth 32).signExtend 64 := by decide

private def wCpu : Cpu :=
  { (default : Cpu) with
    rip := wBase
    regs := ((Regs.set default .rdi (addr wArgs.list)).set .rsi (BitVec.ofNat 64 wArgs.n)).set .rsp wRsp
    mem := wMem }

private def wAuth : Authority :=
  { readable := fun _ => true
    writable := fun p => Within (wArgs.list + 8) (16 + 8 * wArgs.n) p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
    executable := fun p => (p - wBase).toNat < bytes0.size ∨
        (p - wCalleeBase).toNat < zBytes.size }

private def wEnv : Env :=
  { base := wBase
    textSize := bytes0.size
    fetch := combinedFetch wDisp wBase wCalleeBase
    loaded := fun mem => bytesLoaded wBytes wBase mem ∧ bytesLoaded zBytes wCalleeBase mem
    valid := True
    calleeName := fun _ => ""
    cpu := wCpu
    authority := wAuth
    bound := 8
    entryOffset := 0 }

private theorem wLoaded : bytesLoaded wBytes wBase wMem ∧ bytesLoaded zBytes wCalleeBase wMem := by
  refine ⟨⟨by decide, fun k => ⟨?_, ?_⟩⟩, ⟨by decide, fun k => ⟨?_, ?_⟩⟩⟩
  · have hDec : ∀ j : Fin wBytes.size, canonical (wBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin wBytes.size,
        wMem.read (wBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 wBytes[j.val].toNat := by decide
    exact hDec k
  · have hDec : ∀ j : Fin zBytes.size, canonical (wCalleeBase + BitVec.ofNat 64 j.val) = true := by decide
    exact hDec k
  · have hDec : ∀ j : Fin zBytes.size,
        wMem.read (wCalleeBase + BitVec.ofNat 64 j.val) = BitVec.ofNat 8 zBytes[j.val].toNat := by decide
    exact hDec k

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read, wArgs, ?_, ?_, ?_, rfl⟩
  · show entry wMem.read wArgs
    unfold entry Fits wArgs
    decide
  · refine ⟨rfl, rfl, rfl, wCalleeBase, wDisp_eq, ?_, ?_, rfl, rfl⟩
    · intro p hp
      rw [zBytes_size] at hp
      refine ⟨rfl, Or.inr (by rw [zBytes_size]; exact hp), ?_⟩
      change ¬(Within (wArgs.list + 8) (16 + 8 * wArgs.n) p ∨
        (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8)
      dsimp only [Within, wArgs, wCalleeBase, wBase, wRsp] at *
      intro hbad
      rcases hbad with hw | hst <;> bv_omega
    · intro p hc
      unfold code at hc; dsimp only [wEnv, wBase] at hc
      rw [bytes0_size] at hc; rw [zBytes_size]
      dsimp only [wCalleeBase, wBase]
      bv_omega
  · refine
      { valid := trivial
        loaded := wLoaded
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp only [argsList, ZeroDeltas.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> omega
        argValues := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by decide
        stackApart := ?_
        dataApart := ?_
        codePerm := fun p hc => ⟨rfl, Or.inl hc⟩
        stackPerm := fun p hs => ⟨rfl, Or.inr hs⟩
        readPerm := fun _ h => False.elim h
        writePerm := fun p hw => ⟨rfl, Or.inl hw⟩ }
    · intro p hstk
      change (p - (wRsp + 8 - BitVec.ofNat 64 8)).toNat < 8 at hstk
      dsimp only [wRsp] at hstk
      refine ⟨?_, ?_, ?_⟩
      · intro hcode; unfold code at hcode; dsimp only [wEnv, wBase] at hcode; rw [bytes0_size] at hcode; bv_omega
      · exact fun h => False.elim h
      · change ¬Within (wArgs.list + 8) (16 + 8 * wArgs.n) p
        dsimp only [Within, wArgs]; bv_omega
    · intro p hw hcode
      change Within (wArgs.list + 8) (16 + 8 * wArgs.n) p at hw
      dsimp only [Within, wArgs] at hw
      unfold code at hcode; dsimp only [wEnv, wBase] at hcode; rw [bytes0_size] at hcode; bv_omega

end Witness

end Lantern.Proofs.X86_64.lantern_zero_deltas

namespace Lantern.X86_64.lantern_zero_deltas

abbrev machine : Lantern.Contract.Machine Lantern.Reference.ZeroDeltas.Args :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.ZeroDeltas.Args → Nat :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.stepBound

theorem equal : Lantern.Reference.ZeroDeltas.spec.Equal .x86_64 stepBound machine :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.equal

theorem publicTrace : Lantern.Reference.ZeroDeltas.spec.PublicTrace machine :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.ZeroDeltas.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.X86_64.lantern_zero_deltas.nonVacuity

end Lantern.X86_64.lantern_zero_deltas

