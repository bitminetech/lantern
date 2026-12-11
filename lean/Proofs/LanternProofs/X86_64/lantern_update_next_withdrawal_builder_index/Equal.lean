import LanternReference.UpdateNextWithdrawalBuilderIndex
import LanternModels.X86_64.lantern_update_next_withdrawal_builder_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_update_next_withdrawal_builder_index` (`fork` object, 45 bytes,
presets `mainnet` and `minimal`, fork `gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_update_next_withdrawal_builder_index

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_update_next_withdrawal_builder_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalBuilderIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalBuilderIndex.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 11

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem presetBytes_size (p : Preset) : (presetBytes p).size = 45 := by
  cases p <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> · subst hp; rfl

private def i0 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rcx) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset p) }), 7⟩
private def i7 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def i10 : Instr := ⟨.jcc .e 0x18#64, 2⟩
private def i12 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalBuilderIndexOffset p) }), 7⟩
private def i19 : Instr := ⟨.bin .add .q (.reg .rax) (.mem { base := some .rsi }), 3⟩
private def i22 : Instr := ⟨.jcc .b 0x0f#64, 2⟩
private def i24 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩
private def i26 : Instr := ⟨.muldiv .div .q (.reg .rcx), 3⟩
private def i29 (p : Preset) : Instr :=
  ⟨.mov .q (.mem { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalBuilderIndexOffset p) }) (.reg .rdx), 7⟩
private def i36 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i38 : Instr := ⟨.ret, 1⟩
private def i39 : Instr := ⟨.mov .d (.reg .rax) (.imm 4#64), 5⟩
private def i44 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0  => some (i0 p)
  | 7  => some i7
  | 10 => some i10
  | 12 => some (i12 p)
  | 19 => some i19
  | 22 => some i22
  | 24 => some i24
  | 26 => some i26
  | 29 => some (i29 p)
  | 36 => some i36
  | 38 => some i38
  | 39 => some i39
  | 44 => some i44
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.X86_64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.X86_64.Contract.code e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, hts, _, hbound, _, hrsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.X86_64.Contract.stack, stackLow,
    Lantern.Proofs.X86_64.Contract.code, hbase, hts, hbound, hrsp]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hle : ∀ w ≤ 8, ∀ off, (∀ j < w, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w := by
    intro w
    induction w with
    | zero => intro _ _ _; rfl
    | succ w ih =>
      intro hw off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hb : byteAt m₁ (b + off) = byteAt m₂ (b + off) := by simp [byteAt, h0]
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hsub (j + 1) (by omega))
      simp only [readLE, hb, Nat.add_assoc] at hrest ⊢
      rw [hrest]
  simpa [u64At] using hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem builders_count_offset_fits (p : Preset) :
    buildersCountOffset p + 8 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem fits_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + buildersCountOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  have := builders_count_offset_fits a.preset
  omega

private theorem fits_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset)) :
    Fits (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 := by
  unfold Fits at hfit ⊢
  unfold beaconStateMinBytes at hfit
  omega

private theorem within_builders_count (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_builders_count a hfit
  have hadd : addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + buildersCountOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + buildersCountOffset a.preset + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := builders_count_offset_fits a.preset
  omega

private theorem within_next_idx (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset)
      (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) := by
  have hfit' := fits_next_idx a hfit
  have hadd : addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalBuilderIndexOffset a.preset + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalBuilderIndexOffset a.preset + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold beaconStateMinBytes
  omega

private theorem within_sweep_count (a : Args) (hfit : Fits a.processed_builders_sweep_count 8)
    (j : Nat) (hj : j < 8) :
    Within a.processed_builders_sweep_count 8
      (addr a.processed_builders_sweep_count + BitVec.ofNat 64 j) := by
  have hadd : addr a.processed_builders_sweep_count + BitVec.ofNat 64 j =
      addr (a.processed_builders_sweep_count + j) :=
    addr_add_nat _ j (by unfold Fits at hfit; omega)
  rw [hadd]
  have hlt : a.processed_builders_sweep_count + j < 2 ^ 64 := by unfold Fits at hfit; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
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
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have had : a + BitVec.ofNat 64 off + 1#64 = a + BitVec.ofNat 64 (off + 1) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hstep := hsub (j + 1) (by omega)
        simpa [had, Nat.add_assoc, Nat.add_comm 1 j] using hstep)
      have had : a + BitVec.ofNat 64 off + (1 : Val) = a + BitVec.ofNat 64 (off + 1) := by
        bv_omega
      simp only [Mem.readN, h0]
      rw [had]
      rw [hrest]
  have h0 : a + BitVec.ofNat 64 0 = a := by simp
  simpa [Mem.readSize, Size.bytes, h0] using hN 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem step_add_rax_mem_rsi (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i19 s
    let lhs := s.regs.get .rax
    let rhs := s.mem.readSize .q (s.regs.get .rsi)
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.flags.cf = decide (2 ^ 64 ≤ lhs.toNat + rhs.toNat) ∧
    s'.regs.get .rax = lhs + rhs ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i19 s =
      ((s.setFlags (Flags.add .q (s.getReg .q .rax)
        (s.mem.readSize .q (s.regs.get .rsi)) s.flags)).setReg .q .rax
        (Flags.addResult .q (s.getReg .q .rax)
          (s.mem.readSize .q (s.regs.get .rsi)))).setRip (s.rip + 3#64) := by
    simp [X86.step, hstop, i19, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset]
  rw [heq]
  simp only [getReg_q, Flags.add, Flags.addResult, Flags.addCF, trunc_q, uval_q]
  refine ⟨hlive, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]; rfl

private theorem step_div_rcx (s : Cpu) (hlive : s.ms = none)
    (hrdx : s.regs.get .rdx = 0#64) (hrcx : s.regs.get .rcx ≠ 0#64) :
    let s' := X86.step i26 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 3#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have hhi : s.mdHi .q = 0#64 := by simp [Cpu.mdHi, getReg_q, hrdx]
  have ha : s.readOperand .q (s.rip + 3#64) (.reg .rcx) = s.regs.get .rcx := by
    simp [Cpu.readOperand, getReg_q]
  have hcnz : (s.regs.get .rcx).toNat ≠ 0 := by
    intro h0
    apply hrcx
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  have hdiv : Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
      (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) =
      some (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat),
        BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
    rw [hhi, ha]
    unfold Value.divPairU Value.dividendU
    rw [uval_q, uval_q, uval_q, getReg_q]
    have h0 : (0#64 : Val).toNat = 0 := rfl
    have hbits : Size.q.bits = 64 := rfl
    rw [h0, hbits]
    have hge : ¬ ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat ≥ 2 ^ 64) := by
      have ha_lt := (s.regs.get .rax).isLt
      have := Nat.div_le_self (s.regs.get .rax).toNat (s.regs.get .rcx).toNat
      omega
    simp [hcnz, hge]
  have heq : X86.step i26 s =
      (match Value.divPairU .q (s.mdHi .q) (s.getReg .q .rax)
          (s.readOperand .q (s.rip + 3#64) (.reg .rcx)) with
      | none => s.halt (.byDesign "div: #DE is the instruction's meaning at this divisor")
      | some (q, r) =>
          let (cfU, s1) := s.undefBit
          let (pfU, s2) := s1.undefBit
          let (afU, s3) := s2.undefBit
          let (zfU, s4) := s3.undefBit
          let (sfU, s5) := s4.undefBit
          let (ofU, s6) := s5.undefBit
          ((s6.setFlags (Flags.divFlags cfU pfU afU zfU sfU ofU s6.flags)).setMdPair
            .q q r).setRip (s.rip + 3#64)) := by
    simp [X86.step, hstop, i26, Op.lockIllegal]; rfl
  rw [heq, hdiv]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_same]
  · intro g hg1 hg2
    simp [Cpu.setRip_regs, Cpu.setMdPair, setReg_q_ne _ .rdx g _ hg2, setReg_q_ne _ .rax g _ hg1]

private theorem step_mov_rax_4 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i39 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 5#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get .rax = 4#64 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step i39 s =
      (s.setReg .d .rax (Value.trunc .d 4#64)).setRip (s.rip + 5#64) := by
    simp [X86.step, hstop, i39, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc]; decide
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ .rax g hg.symm]

private theorem step_xor_d_self (s : Cpu) (r : GPR) (i : Instr)
    (hi : i = ⟨.bin .xor .d (.reg r) (.reg r), 2⟩) (hlive : s.ms = none) :
    let s' := X86.step i s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 2#64 ∧
    s'.flags.df = s.flags.df ∧ s'.regs.get r = 0#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  subst hi
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.bin .xor .d (.reg r) (.reg r), 2⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))
        s.undefBit.1 s.flags)).setReg .d r
        (Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r))).setRip (s.rip + 2#64) := by
    simp [X86.step, hstop, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand]
  have htrunc : Value.trunc .d (s.getReg .d r ^^^ s.getReg .d r) = 0#64 := by
    simp [BitVec.xor_self, Value.trunc, BitVec.zero_and]
  rw [heq, htrunc]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Cpu.setRip_regs, Cpu.setReg, Value.writeView, Value.trunc, BitVec.zero_and]
  · intro g hg; simp [Cpu.setRip_regs, Cpu.setReg, regs_set_ne _ r g hg.symm]

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hvm : VariantMatch e a.preset)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        ((List.range 8).map (fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
          (if buildersCount m a = 0 then []
          else (List.range 8).map (fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
            (List.range 8).map (fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j))).filter
          (pubFilter e) ∧
      (project e f trace).writes =
        (if buildersCount m a = 0 ∨ 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then []
        else ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter
          (pubFilter e)) ∧
      trace.length =
        (if buildersCount m a = 0 then 5
        else if 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a then 8
        else 11) := by
  rcases hvm with ⟨v, hvMem, hvp, hts, hfetch, hload, hentry, _⟩
  have hvb := variantBytes_eq hvMem hvp
  rw [hvb] at hts hfetch hload
  rw [hvp] at hfetch
  have hsz : (presetBytes a.preset).size = 45 := presetBytes_size a.preset
  obtain ⟨halS, hSfit, halC, hCfit, hApart⟩ := hent
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live
  have hload0 : bytesLoaded (presetBytes a.preset) e.base s0.mem := hload ▸ hadm.loaded
  have hrip0 : s0.rip = e.base + BitVec.ofNat 64 0 := by
    rw [hadm.pc, hentry]
  have harg0 : s0.regs.get .rdi = addr a.state := by
    have := hadm.argValues 0 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using this
  have harg1 : s0.regs.get .rsi = addr a.processed_builders_sweep_count := by
    have := hadm.argValues 1 (by simp [argsList])
    simpa [argsList, sysvArgRegs, addr] using this
  have hsp0 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8 := by bv_omega
  have hbound8 : e.bound = 8 := hbound
  have hbound_le : 8 ≤ e.bound := by rw [hbound8]; decide
  have hbound_lt : e.bound < 2 ^ 64 := by rw [hbound8]; decide
  have hf0 : e.fetch s0 = some (i0 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s0 0
      (i0 a.preset) hload0 hrip0 rfl (by simp [i0, hsz])
  let cntNat := buildersCount m a
  let cntVal : Val := BitVec.ofNat 64 cntNat
  have hcnt_read : s0.mem.readSize .q (addr (a.state + buildersCountOffset a.preset)) = cntVal :=
    readSize_q_eq_ofNat_u64At s0.mem m (a.state + buildersCountOffset a.preset)
      hadm.memory (fits_builders_count a hSfit)
  -- Step 0: mov buildersCountOffset(%rdi), %rcx
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step (i0 a.preset) s0 := ⟨_, rfl⟩
  have hEa0 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (buildersCountOffset a.preset) }
      s0 (s0.rip + BitVec.ofNat 64 7) = addr (a.state + buildersCountOffset a.preset) := by
    simp only [Ea.addr, Ea.offset]
    dsimp only [s0]
    rw [harg0, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.state (buildersCountOffset a.preset)
      (by have := fits_builders_count a hSfit; unfold Fits at this; omega)
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rcx cntVal
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem .q .rcx _ hLive0 rfl]
    have hRip1 : s0.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 7 := by
      rw [hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa0, hcnt_read, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rw [hs1]; exact hload0
  -- Step 1: test %rcx, %rcx at 7
  have hf7 : e.fetch s1 = some i7 := by
    rw [hfetch]
    exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s1 7 i7
      hLoad1 (by rw [hs1]) rfl (by simp [i7, hsz])
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i7 s1 := ⟨_, rfl⟩
  have hRcx1 : s1.regs.get .rcx = cntVal := by rw [hs1]; exact regs_set_same s0.regs .rcx cntVal
  have hs2 : s2 = { s1 with
      flags := Flags.logic .q cntVal (s1.oracle.bits s1.oracle.cursor) s1.flags
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 10 } := by
    rw [hs2_raw]; dsimp only [i7]
    rw [step_test_reg_reg .q .rcx .rcx hLive1]
    have hRip2 : s1.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 10 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc_q, hRcx1, BitVec.and_self, hRip2]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rw [hs2]; exact hLoad1
  have hzf2 : s2.flags.zf = decide (buildersCount m a = 0) := by
    rw [hs2]
    change Value.isZero .q cntVal = decide (buildersCount m a = 0)
    have hltCnt : buildersCount m a < 2 ^ 64 := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _
    simp only [Value.isZero, Value.trunc_q, cntVal, cntNat]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt] using ht
    · intro h; rw [h]; rfl
  have hacc0 : accessOf (i0 a.preset) s0 =
      [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by
    simp only [accessOf, dataAccesses, i0, operandAccess, hEa0, List.append_nil]; rfl
  have hacc1 : accessOf i7 s1 = [] := by
    simp [accessOf, dataAccesses, i7, operandAccess]
  -- Branch on buildersCount m a = 0
  by_cases hZero : buildersCount m a = 0
  · -- Branch 1: builders.count = 0 -> je taken to offset 36
    have hzf2_true : s2.flags.zf = true := by rw [hzf2, hZero]; rfl
    have hf10 : e.fetch s2 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 10 i10
        hLoad2 (by rw [hs2, hs1]) rfl (by simp [i10, hsz])
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i10 s2 := ⟨_, rfl⟩
    have hCan36 : canonical (s2.rip + BitVec.ofNat 64 2 + 0x18#64) = true := by
      rw [hs2, hs1, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 36 (by rw [hsz]; decide)
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 36 } := by
      rw [hs3_raw]; dsimp only [i10]
      rw [step_jcc .e 0x18#64 hLive2 (fun _ => hCan36)]
      have hcc : Cc.e.eval s2.flags = true := by simp [Cc.eval, hzf2_true]
      have hRip3 : s2.rip + BitVec.ofNat 64 2 + 0x18#64 = e.base + BitVec.ofNat 64 36 := by
        rw [hs2, hs1, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp [hcc, hRip3]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hLoad3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3]; exact hLoad2
    -- Step 3: xor %eax, %eax at 36
    have hf36 : e.fetch s3 = some i36 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 36 i36
        hLoad3 (by rw [hs3]) rfl (by simp [i36, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i36 s3 := ⟨_, rfl⟩
    obtain ⟨hLive4, hMem4_raw, hRip4_raw, hDf4_raw, hRax4, hReg4⟩ :=
      step_xor_d_self s3 .rax i36 rfl hLive3
    rw [← hs4_raw] at hLive4 hMem4_raw hRip4_raw hDf4_raw hRax4 hReg4
    have hRip4 : s4.rip = e.base + BitVec.ofNat 64 38 := by
      rw [hRip4_raw, hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hMem4 : s4.mem = s0.mem := by rw [hMem4_raw, hs3, hs2, hs1]
    have hLoad4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hMem4]; exact hload0
    have hRsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
      rw [hReg4 .rsp (by decide), hs3, hs2, hs1, regs_set_ne s0.regs .rcx .rsp (by decide) cntVal]
    -- Step 4: ret at 38
    have hf38 : e.fetch s4 = some i38 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 38 i38
        hLoad4 hRip4 rfl (by simp [i38, hsz])
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i38 s4 := ⟨_, rfl⟩
    have hCanRet : canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true := by
      rw [hMem4, hRsp4]; exact hadm.returnCanonical
    have hs5 : s5 = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
        rip := s4.mem.readSize .q (s4.regs.get .rsp) } := by
      rw [hs5_raw]; dsimp only [i38]; exact step_ret_taken hLive4 hCanRet
    let tr : List (Val × Instr) :=
      [(s0.rip, i0 a.preset), (s1.rip, i7), (s2.rip, i10), (s3.rip, i36), (s4.rip, i38)]
    have hrun : Run e.fetch e.cpu tr s5 := by
      refine .step hLive0 hf0 ?_; rw [← hs1_raw]
      refine .step hLive1 hf7 ?_; rw [← hs2_raw]
      refine .step hLive2 hf10 ?_; rw [← hs3_raw]
      refine .step hLive3 hf36 ?_; rw [← hs4_raw]
      refine .step hLive4 hf38 ?_; rw [← hs5_raw]
      exact .nil s5
    have hcl : closes 0 tr = true := by
      simp [tr, closes, i0, i7, i10, i36, i38, isReturn, isCall]
    let obs := observe e.cpu (tr.map Prod.snd)
    have hobs_eq : obs = [(s0, i0 a.preset), (s1, i7), (s2, i10), (s3, i36), (s4, i38)] := by
      simp only [obs, tr, List.map, observe]
      rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
    have hacc2 : accessOf i10 s2 = [] := by simp [accessOf, dataAccesses, i10]
    have hacc3 : accessOf i36 s3 = [] := by simp [accessOf, dataAccesses, i36, operandAccess]
    have hret_f := ret_accesses_filtered e s4 i38 rfl hbound_le hbound_lt hRsp4
    have hreads_eq : (project e s5 tr).reads =
        ((List.range 8).map fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j).filter
          (pubFilter e) := by
      change dataBytes e false obs = _
      rw [hobs_eq]
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc1, hacc2, hacc3]
      have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
          (·.write == false) = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by simp
      rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, hf0']
      simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.nil_append, List.filter_append]
      rw [hret_f.1, List.append_nil]
      rfl
    have hwrites_eq : (project e s5 tr).writes = [] := by
      change dataBytes e true obs = []
      rw [hobs_eq]
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc1, hacc2, hacc3]
      have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
          (·.write == true) = [] := by simp
      rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, hf0']
      simp only [List.filter_nil, List.nil_append]
      exact hret_f.2
    have hcalls_eq : (project e s5 tr).calls = [] := by
      change calls e obs = []
      rw [hobs_eq]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hstack1 : s1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs1]; exact regs_set_ne s0.regs .rcx .rsp (by decide) cntVal
    have hstack2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hstack1]
    have hstack3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hstack2]
    have hMem5 : s5.mem = s0.mem := by rw [hs5, Cpu.setReg_mem, hMem4]
    have hRax5 : s5.regs.get .rax = 0#64 := by
      rw [hs5, Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hRax4]
    have hDf5 : s5.flags.df = false := by
      rw [hs5, Cpu.setReg_flags, hDf4_raw, hs3, hs2, hs1]; exact hadm.direction
    refine ⟨s5, tr, hrun, hcl, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hexp := expectedNextWithdrawalBuilderIndex_zero hZero
        dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
        rw [hexp]
        refine ⟨?_, ?_, ?_⟩
        · simp [Status.OK, project, hRax5]
        · refine ⟨Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _, ?_⟩
          change u64At s5.mem.read (a.state + nextWithdrawalBuilderIndexOffset a.preset) =
            nextBuilderIndex m a
          rw [hMem5]
          exact u64At_eq_of_agree s0.mem.read m _ (fun j _ => hadm.memory _)
        · intro i _ _; change s5.mem.read _ = m _; rw [hMem5, hadm.memory]
      · intro p hp; rw [hwrites_eq] at hp; cases hp
      · intro p hp
        rw [hreads_eq, List.mem_filter] at hp
        rcases hp with ⟨hp, _⟩
        simp only [List.mem_map, List.mem_range] at hp
        rcases hp with ⟨j, hj, rfl⟩
        exact Or.inl (Or.inl (within_builders_count a hSfit j hj))
      · intro p _ _ _; change s5.mem.read p = m p; rw [hMem5, hadm.memory]
      · intro hst _; exact absurd (by simp [project, hRax5] : (project e s5 tr).status = 0) hst
      · intro _; rfl
      · intro c hc; rw [hcalls_eq] at hc; cases hc
      · change stackUse e obs ≤ 8
        rw [hobs_eq]
        exact stackUse_le_of_all e _ 8 (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hsp0
          · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hstack1]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hstack2]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hstack3]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hRsp4]; exact hsp0)
      · change tr.length ≤ stepBound m a; simp [tr, stepBound]
      · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs5, hMem4, hRsp4]
      · rw [hs5, Cpu.setReg, regs_set_same, hRsp4]; simp [Value.writeView]; rfl
      · intro g hg
        have hne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rax : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rcx : g ≠ .rcx := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm, hReg4 g hne_rax,
          hs3, hs2, hs1, regs_set_ne s0.regs .rcx g hne_rcx.symm]
      · exact hDf5
    · simp [hZero, hreads_eq]
    · simp [hZero, hwrites_eq]
    · simp [hZero, tr]
  · -- Branch 2: builders.count > 0 -> je not taken
    have hPos : 0 < buildersCount m a := Nat.pos_of_ne_zero hZero
    have hzf2_false : s2.flags.zf = false := by rw [hzf2]; exact decide_eq_false hZero
    -- Step 2: jcc .e 0x18#64 (not taken -> offset 12)
    have hf10 : e.fetch s2 = some i10 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s2 10 i10
        hLoad2 (by rw [hs2, hs1]) rfl (by simp [i10, hsz])
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i10 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 12 } := by
      rw [hs3_raw]; dsimp only [i10]
      rw [step_jcc .e 0x18#64 hLive2 (fun hc => by
        have : Cc.e.eval s2.flags = false := by simp [Cc.eval, hzf2_false]
        rw [this] at hc; cases hc)]
      have hcc : Cc.e.eval s2.flags = false := by simp [Cc.eval, hzf2_false]
      have hRip3 : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 12 := by
        rw [hs2, hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [hcc, hRip3]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hLoad3 : bytesLoaded (presetBytes a.preset) e.base s3.mem := by rw [hs3]; exact hLoad2
    -- Step 3: mov nextWithdrawalBuilderIndexOffset(%rdi), %rax at 12
    have hf12 : e.fetch s3 = some (i12 a.preset) := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s3 12
        (i12 a.preset) hLoad3 (by rw [hs3]) rfl (by simp [i12, hsz])
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step (i12 a.preset) s3 := ⟨_, rfl⟩
    have hRdi3 : s3.regs.get .rdi = addr a.state := by
      rw [hs3, hs2, hs1, regs_set_ne s0.regs .rcx .rdi (by decide), harg0]
    have hRsi3 : s3.regs.get .rsi = addr a.processed_builders_sweep_count := by
      rw [hs3, hs2, hs1, regs_set_ne s0.regs .rcx .rsi (by decide), harg1]
    have hRcx3 : s3.regs.get .rcx = cntVal := by rw [hs3, hs2, hRcx1]
    have hRsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs3, hs2, hs1, regs_set_ne s0.regs .rcx .rsp (by decide) cntVal]
    have hMem3 : s3.mem = s0.mem := by rw [hs3, hs2, hs1]
    have hEa12 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalBuilderIndexOffset a.preset) }
        s3 (s3.rip + BitVec.ofNat 64 7) = addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) := by
      simp only [Ea.addr, Ea.offset]
      rw [hRdi3, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      exact addr_add_nat a.state (nextWithdrawalBuilderIndexOffset a.preset)
        (by have := fits_next_idx a hSfit; unfold Fits at this; omega)
    let curIdxNat := nextBuilderIndex m a
    let curIdxVal : Val := BitVec.ofNat 64 curIdxNat
    have hcur_read : s3.mem.readSize .q (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) = curIdxVal := by
      rw [hMem3]
      exact readSize_q_eq_ofNat_u64At s0.mem m (a.state + nextWithdrawalBuilderIndexOffset a.preset)
        hadm.memory (fits_next_idx a hSfit)
    have hs4 : s4 = { s3 with
        regs := s3.regs.set .rax curIdxVal
        rip := e.base + BitVec.ofNat 64 19 } := by
      rw [hs4_raw]; dsimp only [i12]
      rw [step_mov_reg_mem .q .rax _ hLive3 rfl]
      have hRip4 : s3.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 19 := by
        rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa12, hcur_read, hRip4]
      simp [Value.writeView]
    have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
    have hLoad4 : bytesLoaded (presetBytes a.preset) e.base s4.mem := by rw [hs4]; exact hLoad3
    -- Step 4: add (%rsi), %rax at 19
    have hf19 : e.fetch s4 = some i19 := by
      rw [hfetch]
      exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s4 19 i19
        hLoad4 (by rw [hs4]) rfl (by simp [i19, hsz])
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i19 s4 := ⟨_, rfl⟩
    have hRax4 : s4.regs.get .rax = curIdxVal := by rw [hs4]; exact regs_set_same _ .rax _
    have hRsi4 : s4.regs.get .rsi = addr a.processed_builders_sweep_count := by
      rw [hs4, regs_set_ne _ .rax .rsi (by decide), hRsi3]
    have hRdi4 : s4.regs.get .rdi = addr a.state := by
      rw [hs4, regs_set_ne _ .rax .rdi (by decide), hRdi3]
    have hRcx4 : s4.regs.get .rcx = cntVal := by
      rw [hs4, regs_set_ne _ .rax .rcx (by decide), hRcx3]
    have hRsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs4, regs_set_ne _ .rax .rsp (by decide), hRsp3]
    have hMem4 : s4.mem = s0.mem := by rw [hs4, hMem3]
    let sweepNat := sweepCount m a
    let sweepVal : Val := BitVec.ofNat 64 sweepNat
    have hsweep_read : s4.mem.readSize .q (s4.regs.get .rsi) = sweepVal := by
      rw [hMem4, hRsi4]
      exact readSize_q_eq_ofNat_u64At s0.mem m a.processed_builders_sweep_count hadm.memory hCfit
    obtain ⟨hLive5, hMem5_raw, hRip5_raw, hDf5_raw, hcf5_raw, hRax5_raw, hReg5⟩ :=
      step_add_rax_mem_rsi s4 hLive4
    rw [← hs5_raw] at hLive5 hMem5_raw hRip5_raw hDf5_raw hcf5_raw hRax5_raw hReg5
    have hRip5 : s5.rip = e.base + BitVec.ofNat 64 22 := by
      rw [hRip5_raw, hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hMem5 : s5.mem = s0.mem := by rw [hMem5_raw, hMem4]
    have hLoad5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by rw [hMem5]; exact hload0
    have hcur_toNat : curIdxVal.toNat = curIdxNat := by
      dsimp only [curIdxVal, curIdxNat, nextBuilderIndex]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _)]
    have hsweep_toNat : sweepVal.toNat = sweepNat := by
      dsimp only [sweepVal, sweepNat, sweepCount]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _)]
    have hcf5 : s5.flags.cf = decide (2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a) := by
      rw [hcf5_raw, hRax4, hsweep_read, hcur_toNat, hsweep_toNat]
    have hRax5 : s5.regs.get .rax = curIdxVal + sweepVal := by
      rw [hRax5_raw, hRax4, hsweep_read]
    have hRcx5 : s5.regs.get .rcx = cntVal := by rw [hReg5 .rcx (by decide), hRcx4]
    have hRdi5 : s5.regs.get .rdi = addr a.state := by rw [hReg5 .rdi (by decide), hRdi4]
    have hRsp5 : s5.regs.get .rsp = s0.regs.get .rsp := by rw [hReg5 .rsp (by decide), hRsp4]
    have hacc2 : accessOf i10 s2 = [] := by simp [accessOf, dataAccesses, i10]
    have hacc3 : accessOf (i12 a.preset) s3 =
        [⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] := by
      simp only [accessOf, dataAccesses, i12, operandAccess, hEa12, List.append_nil]; rfl
    have hacc4 : accessOf i19 s4 =
        [⟨false, addr a.processed_builders_sweep_count, 8⟩] := by
      simp only [accessOf, dataAccesses, i19, operandAccess]
      rw [show Ea.addr { base := some .rsi } s4 (s4.rip + 3#64) = addr a.processed_builders_sweep_count from by
        simp [Ea.addr, Ea.offset, hRsi4]]
      rfl
    -- Branch on overflow: 2^64 ≤ nextBuilderIndex m a + sweepCount m a
    by_cases hOv : 2 ^ 64 ≤ nextBuilderIndex m a + sweepCount m a
    · -- Branch 2a: overflow -> jb taken to offset 39
      have hcf5_true : s5.flags.cf = true := by rw [hcf5, decide_eq_true hOv]
      have hf22 : e.fetch s5 = some i22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 22 i22
          hLoad5 hRip5 rfl (by simp [i22, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i22 s5 := ⟨_, rfl⟩
      have hRip6_eq : s5.rip + BitVec.ofNat 64 2 + 0x0f#64 = e.base + BitVec.ofNat 64 39 := by
        rw [hRip5, BitVec.add_assoc, BitVec.add_assoc,
          show (22#64 : Val) + (BitVec.ofNat 64 2 + 0x0f#64) = BitVec.ofNat 64 39 from by decide]
      have hCan39 : canonical (s5.rip + BitVec.ofNat 64 2 + 0x0f#64) = true := by
        rw [hRip6_eq]
        exact bytesLoaded_canonical_at hload0 39 (by rw [hsz]; decide)
      have hs6 : s6 = { s5 with rip := e.base + BitVec.ofNat 64 39 } := by
        rw [hs6_raw]; dsimp only [i22]
        rw [step_jcc .b 0x0f#64 hLive5 (fun _ => hCan39)]
        have hcc : Cc.b.eval s5.flags = true := by simp [Cc.eval, hcf5_true]
        simp only [hcc, ↓reduceIte, hRip6_eq]
      have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
      have hLoad6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6]; exact hLoad5
      -- Step 6: mov $4, %eax at 39
      have hf39 : e.fetch s6 = some i39 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 39 i39
          hLoad6 (by rw [hs6]) rfl (by simp [i39, hsz])
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i39 s6 := ⟨_, rfl⟩
      obtain ⟨hLive7, hMem7_raw, hRip7_raw, hDf7_raw, hRax7, hReg7⟩ :=
        step_mov_rax_4 s6 hLive6
      rw [← hs7_raw] at hLive7 hMem7_raw hRip7_raw hDf7_raw hRax7 hReg7
      have hRip7 : s7.rip = e.base + BitVec.ofNat 64 44 := by
        rw [hRip7_raw, hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hMem7 : s7.mem = s0.mem := by rw [hMem7_raw, hs6, hMem5]
      have hLoad7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hMem7]; exact hload0
      have hRsp7 : s7.regs.get .rsp = s0.regs.get .rsp := by
        rw [hReg7 .rsp (by decide), hs6, hRsp5]
      -- Step 7: ret at 44
      have hf44 : e.fetch s7 = some i44 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 44 i44
          hLoad7 hRip7 rfl (by simp [i44, hsz])
      obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i44 s7 := ⟨_, rfl⟩
      have hCanRet : canonical (s7.mem.readSize .q (s7.regs.get .rsp)) = true := by
        rw [hMem7, hRsp7]; exact hadm.returnCanonical
      have hs8 : s8 = { s7.setReg .q .rsp (s7.regs.get .rsp + 8) with
          rip := s7.mem.readSize .q (s7.regs.get .rsp) } := by
        rw [hs8_raw]; dsimp only [i44]; exact step_ret_taken hLive7 hCanRet
      let tr : List (Val × Instr) :=
        [(s0.rip, i0 a.preset), (s1.rip, i7), (s2.rip, i10), (s3.rip, i12 a.preset), (s4.rip, i19),
         (s5.rip, i22), (s6.rip, i39), (s7.rip, i44)]
      have hrun : Run e.fetch e.cpu tr s8 := by
        refine .step hLive0 hf0 ?_; rw [← hs1_raw]
        refine .step hLive1 hf7 ?_; rw [← hs2_raw]
        refine .step hLive2 hf10 ?_; rw [← hs3_raw]
        refine .step hLive3 hf12 ?_; rw [← hs4_raw]
        refine .step hLive4 hf19 ?_; rw [← hs5_raw]
        refine .step hLive5 hf22 ?_; rw [← hs6_raw]
        refine .step hLive6 hf39 ?_; rw [← hs7_raw]
        refine .step hLive7 hf44 ?_; rw [← hs8_raw]
        exact .nil s8
      have hcl : closes 0 tr = true := by
        simp [tr, closes, i0, i7, i10, i12, i19, i22, i39, i44, isReturn, isCall]
      let obs := observe e.cpu (tr.map Prod.snd)
      have hobs_eq : obs =
          [(s0, i0 a.preset), (s1, i7), (s2, i10), (s3, i12 a.preset), (s4, i19),
           (s5, i22), (s6, i39), (s7, i44)] := by
        simp only [obs, tr, List.map, observe]
        rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw]
      have hacc5 : accessOf i22 s5 = [] := by simp [accessOf, dataAccesses, i22]
      have hacc6 : accessOf i39 s6 = [] := by simp [accessOf, dataAccesses, i39, operandAccess]
      have hret_f := ret_accesses_filtered e s7 i44 rfl hbound_le hbound_lt hRsp7
      have hreads_eq : (project e s8 tr).reads =
          ((List.range 8).map (fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
            ((List.range 8).map (fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
              (List.range 8).map (fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j))).filter
            (pubFilter e) := by
        change dataBytes e false obs = _
        rw [hobs_eq]
        simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6]
        have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by simp
        have hf3' : ([⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] := by simp
        have hf4' : ([⟨false, addr a.processed_builders_sweep_count, 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr a.processed_builders_sweep_count, 8⟩] := by simp
        rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, List.filter_append, hf0', hf3', hf4']
        simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, List.filter_append]
        rw [hret_f.1, List.append_nil]; simp only [DataAccess.addresses]; rfl
      have hwrites_eq : (project e s8 tr).writes = [] := by
        change dataBytes e true obs = []
        rw [hobs_eq]
        simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6]
        have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        have hf3' : ([⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        have hf4' : ([⟨false, addr a.processed_builders_sweep_count, 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, List.filter_append, hf0', hf3', hf4']
        simp only [List.filter_nil, List.nil_append]
        exact hret_f.2
      have hcalls_eq : (project e s8 tr).calls = [] := by
        change calls e obs = []
        rw [hobs_eq]
        exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hstack1 : s1.regs.get .rsp = s0.regs.get .rsp := by
        rw [hs1]; exact regs_set_ne s0.regs .rcx .rsp (by decide) cntVal
      have hstack2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hstack1]
      have hstack6 : s6.regs.get .rsp = s0.regs.get .rsp := by rw [hs6, hRsp5]
      have hMem8 : s8.mem = s0.mem := by rw [hs8, Cpu.setReg_mem, hMem7]
      have hRax8 : s8.regs.get .rax = 4#64 := by
        rw [hs8, Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hRax7]
      have hDf8 : s8.flags.df = false := by
        rw [hs8, Cpu.setReg_flags, hDf7_raw, hs6, hDf5_raw, hs4, hs3, hs2, hs1]; exact hadm.direction
      refine ⟨s8, tr, hrun, hcl, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hexp := expectedNextWithdrawalBuilderIndex_overflow hPos hOv
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          refine ⟨?_, ?_⟩
          · simp [Status.INVALID_OVERFLOW, project, hRax8]
          · intro i _; change s8.mem.read _ = m _; rw [hMem8, hadm.memory]
        · intro p hp; rw [hwrites_eq] at hp; cases hp
        · intro p hp
          rw [hreads_eq, List.mem_filter] at hp
          rcases hp with ⟨hp, _⟩
          simp only [List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl (Or.inl (within_builders_count a hSfit j hj))
          · exact Or.inl (Or.inl (within_next_idx a hSfit j hj))
          · exact Or.inl (Or.inr (within_sweep_count a hCfit j hj))
        · intro p _ _ _; change s8.mem.read p = m p; rw [hMem8, hadm.memory]
        · intro _ _ _; change s8.mem.read _ = m _; rw [hMem8, hadm.memory]
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
        · change stackUse e obs ≤ 8
          rw [hobs_eq]
          exact stackUse_le_of_all e _ 8 (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hsp0
            · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hstack1]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hstack2]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hRsp3]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hRsp4]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 8; rw [hRsp5]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 8; rw [hstack6]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 8; rw [hRsp7]; exact hsp0)
        · change tr.length ≤ stepBound m a; simp [tr, stepBound]
        · rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs8, hMem7, hRsp7]
        · rw [hs8, Cpu.setReg, regs_set_same, hRsp7]; simp [Value.writeView]; rfl
        · intro g hg
          have hne_rsp : g ≠ .rsp := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs8, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm, hReg7 g hne_rax, hs6,
            hReg5 g hne_rax, hs4, regs_set_ne _ .rax g hne_rax.symm, hs3, hs2, hs1,
            regs_set_ne s0.regs .rcx g hne_rcx.symm]
        · exact hDf8
      · simp [hZero, hreads_eq]
      · simp [hZero, hOv, hwrites_eq]
      · simp [hZero, hOv, tr]
    · -- Branch 2b: no overflow -> jb not taken -> div -> store -> xor eax -> ret
      have hNoOv : nextBuilderIndex m a + sweepCount m a < 2 ^ 64 := Nat.lt_of_not_le hOv
      have hcf5_false : s5.flags.cf = false := by rw [hcf5, decide_eq_false hOv]
      -- Step 5: jcc .b 0x0f#64 (not taken -> offset 24)
      have hf22 : e.fetch s5 = some i22 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s5 22 i22
          hLoad5 hRip5 rfl (by simp [i22, hsz])
      obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i22 s5 := ⟨_, rfl⟩
      have hs6 : s6 = { s5 with rip := e.base + BitVec.ofNat 64 24 } := by
        rw [hs6_raw]; dsimp only [i22]
        rw [step_jcc .b 0x0f#64 hLive5 (fun hc => by
          have : Cc.b.eval s5.flags = false := by simp [Cc.eval, hcf5_false]
          rw [this] at hc; cases hc)]
        have hcc : Cc.b.eval s5.flags = false := by simp [Cc.eval, hcf5_false]
        have hRip6 : s5.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 24 := by
          rw [hRip5, BitVec.add_assoc, ← BitVec.ofNat_add]
        simp [hcc, hRip6]
      have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
      have hLoad6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by rw [hs6]; exact hLoad5
      -- Step 6: xor %edx, %edx at 24
      have hf24 : e.fetch s6 = some i24 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s6 24 i24
          hLoad6 (by rw [hs6]) rfl (by simp [i24, hsz])
      obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i24 s6 := ⟨_, rfl⟩
      obtain ⟨hLive7, hMem7_raw, hRip7_raw, hDf7_raw, hRdx7, hReg7⟩ :=
        step_xor_d_self s6 .rdx i24 rfl hLive6
      rw [← hs7_raw] at hLive7 hMem7_raw hRip7_raw hDf7_raw hRdx7 hReg7
      have hRip7 : s7.rip = e.base + BitVec.ofNat 64 26 := by
        rw [hRip7_raw, hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hMem7 : s7.mem = s0.mem := by rw [hMem7_raw, hs6, hMem5]
      have hLoad7 : bytesLoaded (presetBytes a.preset) e.base s7.mem := by rw [hMem7]; exact hload0
      have hRax7 : s7.regs.get .rax = curIdxVal + sweepVal := by
        rw [hReg7 .rax (by decide), hs6, hRax5]
      have hRcx7 : s7.regs.get .rcx = cntVal := by
        rw [hReg7 .rcx (by decide), hs6, hRcx5]
      have hRdi7 : s7.regs.get .rdi = addr a.state := by
        rw [hReg7 .rdi (by decide), hs6, hRdi5]
      have hRsp7 : s7.regs.get .rsp = s0.regs.get .rsp := by
        rw [hReg7 .rsp (by decide), hs6, hRsp5]
      -- Step 7: div %rcx at 26
      have hf26 : e.fetch s7 = some i26 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s7 26 i26
          hLoad7 hRip7 rfl (by simp [i26, hsz])
      obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step i26 s7 := ⟨_, rfl⟩
      have hRcx7_ne : s7.regs.get .rcx ≠ 0#64 := by
        rw [hRcx7]
        intro h0
        have ht := congrArg BitVec.toNat h0
        have hltCnt : cntNat < 2 ^ 64 := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _
        simp only [cntVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt] at ht
        exact hZero ht
      obtain ⟨hLive8, hMem8_raw, hRip8_raw, hDf8_raw, hRdx8_raw, hReg8⟩ :=
        step_div_rcx s7 hLive7 hRdx7 hRcx7_ne
      rw [← hs8_raw] at hLive8 hMem8_raw hRip8_raw hDf8_raw hRdx8_raw hReg8
      have hRip8 : s8.rip = e.base + BitVec.ofNat 64 29 := by
        rw [hRip8_raw, hRip7, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hMem8 : s8.mem = s0.mem := by rw [hMem8_raw, hMem7]
      have hLoad8 : bytesLoaded (presetBytes a.preset) e.base s8.mem := by rw [hMem8]; exact hload0
      have hSumToNat : (curIdxVal + sweepVal).toNat = nextBuilderIndex m a + sweepCount m a := by
        rw [BitVec.toNat_add, hcur_toNat, hsweep_toNat, Nat.mod_eq_of_lt hNoOv]
      have hCntToNat : cntVal.toNat = buildersCount m a := by
        dsimp only [cntVal, cntNat, buildersCount]
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _)]
      let newIdxNat := (nextBuilderIndex m a + sweepCount m a) % buildersCount m a
      let newIdxVal : Val := BitVec.ofNat 64 newIdxNat
      have hRdx8 : s8.regs.get .rdx = newIdxVal := by
        rw [hRdx8_raw, hRax7, hRcx7, hSumToNat, hCntToNat]
      have hRdi8 : s8.regs.get .rdi = addr a.state := by
        rw [hReg8 .rdi (by decide) (by decide), hRdi7]
      have hRsp8 : s8.regs.get .rsp = s0.regs.get .rsp := by
        rw [hReg8 .rsp (by decide) (by decide), hRsp7]
      -- Step 8: mov %rdx, nextWithdrawalBuilderIndexOffset(%rdi) at 29
      have hf29 : e.fetch s8 = some (i29 a.preset) := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s8 29
          (i29 a.preset) hLoad8 hRip8 rfl (by simp [i29, hsz])
      obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step (i29 a.preset) s8 := ⟨_, rfl⟩
      have hEa29 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalBuilderIndexOffset a.preset) }
          s8 (s8.rip + BitVec.ofNat 64 7) = addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) := by
        simp only [Ea.addr, Ea.offset]
        rw [hRdi8, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
        exact addr_add_nat a.state (nextWithdrawalBuilderIndexOffset a.preset)
          (by have := fits_next_idx a hSfit; unfold Fits at this; omega)
      have hs9 : s9 = { s8 with
          mem := s8.mem.writeSize .q (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal
          rip := e.base + BitVec.ofNat 64 36 } := by
        rw [hs9_raw]; dsimp only [i29]
        rw [step_mov_mem_reg .q _ .rdx hLive8 rfl]
        have hRip9 : s8.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 36 := by
          rw [hRip8, BitVec.add_assoc]; rfl
        rw [hEa29, getReg_q, hRdx8, hRip9, hMem8]
      have hLive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hLive8
      have hMem9 : s9.mem = s0.mem.writeSize .q
          (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal := by
        rw [hs9, hMem8]
      have hLoad9 : bytesLoaded (presetBytes a.preset) e.base s9.mem := by
        rw [hMem9]
        refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
        have hnw : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8
            (e.base + BitVec.ofNat 64 k.val) := by
          intro hw
          exact hadm.dataApart (e.base + BitVec.ofNat 64 k.val)
            (by
              change Within a.state (beaconStateMinBytes a.preset) _
              unfold Within at hw ⊢
              unfold beaconStateMinBytes
              omega)
            (by change (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
                have hk45 : k.val < 45 := hsz ▸ k.isLt
                rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hts]
                exact k.isLt)
        rw [writeSize_q_unchanged s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
          (fits_next_idx a hSfit) _ hnw]
        exact (hload0.2 k).2
      -- Step 9: xor %eax, %eax at 36
      have hf36 : e.fetch s9 = some i36 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s9 36 i36
          hLoad9 (by rw [hs9]) rfl (by simp [i36, hsz])
      obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i36 s9 := ⟨_, rfl⟩
      obtain ⟨hLive10, hMem10_raw, hRip10_raw, hDf10_raw, hRax10, hReg10⟩ :=
        step_xor_d_self s9 .rax i36 rfl hLive9
      rw [← hs10_raw] at hLive10 hMem10_raw hRip10_raw hDf10_raw hRax10 hReg10
      have hRip10 : s10.rip = e.base + BitVec.ofNat 64 38 := by
        rw [hRip10_raw, hs9, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hMem10 : s10.mem = s9.mem := by rw [hMem10_raw]
      have hLoad10 : bytesLoaded (presetBytes a.preset) e.base s10.mem := by rw [hMem10]; exact hLoad9
      have hRsp10 : s10.regs.get .rsp = s0.regs.get .rsp := by
        rw [hReg10 .rsp (by decide), hs9, hRsp8]
      -- Step 10: ret at 38
      have hf38 : e.fetch s10 = some i38 := by
        rw [hfetch]
        exact fetchAt_of_loaded (presetBytes a.preset) (instrAt a.preset) e.base s10 38 i38
          hLoad10 hRip10 rfl (by simp [i38, hsz])
      obtain ⟨s11, hs11_raw⟩ : ∃ s11, s11 = X86.step i38 s10 := ⟨_, rfl⟩
      have hCanRet : canonical (s10.mem.readSize .q (s10.regs.get .rsp)) = true := by
        rw [hMem10, hMem9, hRsp10]
        have hmem_eq : ∀ j < 8,
            (s0.mem.writeSize .q (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal).read
              (s0.regs.get .rsp + BitVec.ofNat 64 j) =
            s0.mem.read (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
          intro j hj
          have hnwj : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8
              (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro hw
            refine (hadm.stackApart (s0.regs.get .rsp + BitVec.ofNat 64 j) ?_).2.2 ?_
            · unfold Lantern.Proofs.X86_64.Contract.stack stackLow
              rw [hbound8]
              change (s0.regs.get .rsp + BitVec.ofNat 64 j - (s0.regs.get .rsp + 8#64 - 8#64)).toNat < 8
              rw [show s0.regs.get .rsp + 8#64 - 8#64 = s0.regs.get .rsp from by bv_omega,
                BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              exact hj
            · change Within a.state (beaconStateMinBytes a.preset) _
              unfold Within at hw ⊢; unfold beaconStateMinBytes; omega
          exact writeSize_q_unchanged s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
            (fits_next_idx a hSfit) _ hnwj
        have hr : (s0.mem.writeSize .q (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal).readSize
            .q (s0.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) :=
          readSize_eq_of_agree _ _ (s0.regs.get .rsp) (fun j hj => hmem_eq j hj)
        rw [hr]
        exact hadm.returnCanonical
      have hs11 : s11 = { s10.setReg .q .rsp (s10.regs.get .rsp + 8) with
          rip := s10.mem.readSize .q (s10.regs.get .rsp) } := by
        rw [hs11_raw]; dsimp only [i38]; exact step_ret_taken hLive10 hCanRet
      let tr : List (Val × Instr) :=
        [(s0.rip, i0 a.preset), (s1.rip, i7), (s2.rip, i10), (s3.rip, i12 a.preset), (s4.rip, i19),
         (s5.rip, i22), (s6.rip, i24), (s7.rip, i26), (s8.rip, i29 a.preset), (s9.rip, i36),
         (s10.rip, i38)]
      have hrun : Run e.fetch e.cpu tr s11 := by
        refine .step hLive0 hf0 ?_; rw [← hs1_raw]
        refine .step hLive1 hf7 ?_; rw [← hs2_raw]
        refine .step hLive2 hf10 ?_; rw [← hs3_raw]
        refine .step hLive3 hf12 ?_; rw [← hs4_raw]
        refine .step hLive4 hf19 ?_; rw [← hs5_raw]
        refine .step hLive5 hf22 ?_; rw [← hs6_raw]
        refine .step hLive6 hf24 ?_; rw [← hs7_raw]
        refine .step hLive7 hf26 ?_; rw [← hs8_raw]
        refine .step hLive8 hf29 ?_; rw [← hs9_raw]
        refine .step hLive9 hf36 ?_; rw [← hs10_raw]
        refine .step hLive10 hf38 ?_; rw [← hs11_raw]
        exact .nil s11
      have hcl : closes 0 tr = true := by
        simp [tr, closes, i0, i7, i10, i12, i19, i22, i24, i26, i29, i36, i38, isReturn, isCall]
      let obs := observe e.cpu (tr.map Prod.snd)
      have hobs_eq : obs =
          [(s0, i0 a.preset), (s1, i7), (s2, i10), (s3, i12 a.preset), (s4, i19),
           (s5, i22), (s6, i24), (s7, i26), (s8, i29 a.preset), (s9, i36), (s10, i38)] := by
        simp only [obs, tr, List.map, observe]
        rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw,
          ← hs7_raw, ← hs8_raw, ← hs9_raw, ← hs10_raw]
      have hacc5 : accessOf i22 s5 = [] := by simp [accessOf, dataAccesses, i22]
      have hacc6 : accessOf i24 s6 = [] := by simp [accessOf, dataAccesses, i24, operandAccess]
      have hacc7 : accessOf i26 s7 = [] := by simp [accessOf, dataAccesses, i26, operandAccess]
      have hacc8 : accessOf (i29 a.preset) s8 =
          [⟨true, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] := by
        simp only [accessOf, dataAccesses, i29, operandAccess, hEa29, List.nil_append]; rfl
      have hacc9 : accessOf i36 s9 = [] := by simp [accessOf, dataAccesses, i36, operandAccess]
      have hret_f := ret_accesses_filtered e s10 i38 rfl hbound_le hbound_lt hRsp10
      have hreads_eq : (project e s11 tr).reads =
          ((List.range 8).map (fun j => addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j) ++
            ((List.range 8).map (fun j => addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j) ++
              (List.range 8).map (fun j => addr a.processed_builders_sweep_count + BitVec.ofNat 64 j))).filter
            (pubFilter e) := by
        change dataBytes e false obs = _
        rw [hobs_eq]
        simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9]
        have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] := by simp
        have hf3' : ([⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] := by simp
        have hf4' : ([⟨false, addr a.processed_builders_sweep_count, 8⟩] : List DataAccess).filter
            (·.write == false) = [⟨false, addr a.processed_builders_sweep_count, 8⟩] := by simp
        have hf8' : ([⟨true, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == false) = [] := by simp
        rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, hf0', hf3', hf4', hf8']
        simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, List.filter_append]
        rw [hret_f.1, List.append_nil]; simp only [DataAccess.addresses]; rfl
      have hwrites_eq : (project e s11 tr).writes =
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j).filter
            (pubFilter e) := by
        change dataBytes e true obs = _
        rw [hobs_eq]
        simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8, hacc9]
        have hf0' : ([⟨false, addr (a.state + buildersCountOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        have hf3' : ([⟨false, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        have hf4' : ([⟨false, addr a.processed_builders_sweep_count, 8⟩] : List DataAccess).filter
            (·.write == true) = [] := by simp
        have hf8' : ([⟨true, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] : List DataAccess).filter
            (·.write == true) = [⟨true, addr (a.state + nextWithdrawalBuilderIndexOffset a.preset), 8⟩] := by simp
        rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, List.filter_append, List.filter_append,
          List.filter_append, List.filter_append, hf0', hf3', hf4', hf8']
        simp only [List.filter_nil, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.nil_append, List.filter_append]
        rw [hret_f.2, List.append_nil]
        rfl
      have hcalls_eq : (project e s11 tr).calls = [] := by
        change calls e obs = []
        rw [hobs_eq]
        exact calls_eq_nil_of_no_call e _ (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      have hstack1 : s1.regs.get .rsp = s0.regs.get .rsp := by
        rw [hs1]; exact regs_set_ne s0.regs .rcx .rsp (by decide) cntVal
      have hstack2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hstack1]
      have hstack6 : s6.regs.get .rsp = s0.regs.get .rsp := by rw [hs6, hRsp5]
      have hstack9 : s9.regs.get .rsp = s0.regs.get .rsp := by rw [hs9, hRsp8]
      have hMem11 : s11.mem = s9.mem := by rw [hs11, Cpu.setReg_mem, hMem10]
      have hRax11 : s11.regs.get .rax = 0#64 := by
        rw [hs11, Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hRax10]
      have hDf11 : s11.flags.df = false := by
        rw [hs11, Cpu.setReg_flags, hDf10_raw, hs9, hDf8_raw, hDf7_raw, hs6, hDf5_raw,
          hs4, hs3, hs2, hs1]
        exact hadm.direction
      refine ⟨s11, tr, hrun, hcl, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hexp := expectedNextWithdrawalBuilderIndex_pos hPos hNoOv
          dsimp only [spec, UpdateNextWithdrawalBuilderIndex.spec, result]
          rw [hexp]
          have hNewLt : newIdxNat < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ hPos) (Nat.le_of_lt (Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _))
          refine ⟨?_, ?_, ?_⟩
          · simp [Status.OK, project, hRax11]
          · change HoldsU64 (fun p => s11.mem.read p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxNat
            rw [hMem11, hMem9]
            refine ⟨hNewLt, ?_⟩
            have hle := readLE_write8 s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
              (fits_next_idx a hSfit)
            change readLE (fun p => (s0.mem.writeN (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset))
              newIdxVal 8).read p) (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 = newIdxNat
            simpa [newIdxVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNewLt] using hle
          · intro i hi hni
            change s11.mem.read (addr (a.state + i)) = m (addr (a.state + i))
            rw [hMem11, hMem9]
            have hnw : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8
                (addr (a.state + i)) := by
              intro hw
              unfold Within at hw
              have hlti : a.state + i < 2 ^ 64 := by unfold Fits at hSfit; omega
              rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlti] at hw
              exact hni ⟨by omega, by omega⟩
            rw [writeSize_q_unchanged s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
              (fits_next_idx a hSfit) _ hnw, hadm.memory]
        · intro p hp
          rw [hwrites_eq, List.mem_filter] at hp
          rcases hp with ⟨hp, _⟩
          simp only [List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩
          exact Or.inl (within_next_idx a hSfit j hj)
        · intro p hp
          rw [hreads_eq, List.mem_filter] at hp
          rcases hp with ⟨hp, _⟩
          simp only [List.mem_append, List.mem_map, List.mem_range] at hp
          rcases hp with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
          · exact Or.inl (Or.inl (within_builders_count a hSfit j hj))
          · exact Or.inl (Or.inl (within_next_idx a hSfit j hj))
          · exact Or.inl (Or.inr (within_sweep_count a hCfit j hj))
        · intro p hnw _ _
          change s11.mem.read p = m p
          rw [hMem11, hMem9]
          have hnw' : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8 p := by
            intro hw
            apply hnw
            change Within a.state (beaconStateMinBytes a.preset) p
            unfold Within at hw ⊢; unfold beaconStateMinBytes; omega
          rw [writeSize_q_unchanged s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
            (fits_next_idx a hSfit) p hnw', hadm.memory]
        · intro hst _; exact absurd (by simp [project, hRax11] : (project e s11 tr).status = 0) hst
        · intro _; rfl
        · intro c hc; rw [hcalls_eq] at hc; cases hc
        · change stackUse e obs ≤ 8
          rw [hobs_eq]
          exact stackUse_le_of_all e _ 8 (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hsp0
            · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hstack1]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hstack2]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hRsp3]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hRsp4]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 8; rw [hRsp5]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 8; rw [hstack6]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 8; rw [hRsp7]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s8.regs.get .rsp).toNat ≤ 8; rw [hRsp8]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s9.regs.get .rsp).toNat ≤ 8; rw [hstack9]; exact hsp0
            · change (s0.regs.get .rsp + 8 - s10.regs.get .rsp).toNat ≤ 8; rw [hRsp10]; exact hsp0)
        · change tr.length ≤ stepBound m a; simp [tr, stepBound]
        · rfl
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hs11, hMem10, hMem9, hRsp10]
          have hmem_eq : ∀ j < 8,
              (s0.mem.writeSize .q (addr (a.state + nextWithdrawalBuilderIndexOffset a.preset)) newIdxVal).read
                (s0.regs.get .rsp + BitVec.ofNat 64 j) =
              s0.mem.read (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
            intro j hj
            have hnwj : ¬Within (a.state + nextWithdrawalBuilderIndexOffset a.preset) 8
                (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
              intro hw
              refine (hadm.stackApart (s0.regs.get .rsp + BitVec.ofNat 64 j) ?_).2.2 ?_
              · unfold Lantern.Proofs.X86_64.Contract.stack stackLow
                rw [hbound8]
                change (s0.regs.get .rsp + BitVec.ofNat 64 j - (s0.regs.get .rsp + 8#64 - 8#64)).toNat < 8
                rw [show s0.regs.get .rsp + 8#64 - 8#64 = s0.regs.get .rsp from by bv_omega,
                  BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                exact hj
              · change Within a.state (beaconStateMinBytes a.preset) _
                unfold Within at hw ⊢; unfold beaconStateMinBytes; omega
            exact writeSize_q_unchanged s0.mem (a.state + nextWithdrawalBuilderIndexOffset a.preset) newIdxVal
              (fits_next_idx a hSfit) _ hnwj
          exact readSize_eq_of_agree _ _ (s0.regs.get .rsp) (fun j hj => hmem_eq j hj)
        · rw [hs11, Cpu.setReg, regs_set_same, hRsp10]; simp [Value.writeView]; rfl
        · intro g hg
          have hne_rsp : g ≠ .rsp := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rax : g ≠ .rax := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rdx : g ≠ .rdx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hne_rcx : g ≠ .rcx := by
            simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rw [hs11, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm, hReg10 g hne_rax, hs9,
            hReg8 g hne_rax hne_rdx, hReg7 g hne_rdx, hs6, hReg5 g hne_rax, hs4,
            regs_set_ne _ .rax g hne_rax.symm, hs3, hs2, hs1, regs_set_ne s0.regs .rcx g hne_rcx.symm]
        · exact hDf11
      · simp [hZero, hreads_eq]
      · simp [hZero, hOv, hwrites_eq]
      · simp [hZero, hOv, tr]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hvm hadm hbound
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨_, hadm1, hb1⟩, hvm1⟩
    ⟨⟨_, hadm2, hb2⟩, hvm2⟩ hpub hnonsec ⟨t1, hr1, hc1, hp1⟩ ⟨t2, hr2, hc2, hp2⟩
  obtain ⟨f1', tr1', hrun1, hcl1, hguar1, _, hrds1, hwrs1, hstp1⟩ :=
    eval_fn e₁ m₁ a hent1 hvm1 hadm1 hb1
  obtain ⟨f2', tr2', hrun2, hcl2, hguar2, _, hrds2, hwrs2, hstp2⟩ :=
    eval_fn e₂ m₂ a hent2 hvm2 hadm2 hb2
  obtain ⟨rfl, rfl⟩ := closes_unique hrun1 hcl1 hr1 hc1
  obtain ⟨rfl, rfl⟩ := closes_unique hrun2 hcl2 hr2 hc2
  have hcls₁ : (project e₁ f1' tr1').calls = [] := by
    cases h : (project e₁ f1' tr1').calls with
    | nil => rfl
    | cons c cs => have := hguar1.calls c (by simp [h]); simp [spec, UpdateNextWithdrawalBuilderIndex.spec] at this
  have hcls₂ : (project e₂ f2' tr2').calls = [] := by
    cases h : (project e₂ f2' tr2').calls with
    | nil => rfl
    | cons c cs => have := hguar2.calls c (by simp [h]); simp [spec, UpdateNextWithdrawalBuilderIndex.spec] at this
  have heff₁ : (project e₁ f1' tr1').effects = [] := by
    simpa [spec, UpdateNextWithdrawalBuilderIndex.spec] using hguar1.effects
  have heff₂ : (project e₂ f2' tr2').effects = [] := by
    simpa [spec, UpdateNextWithdrawalBuilderIndex.spec] using hguar2.effects
  have hproj₁ : r₁ = project e₁ f1' tr1' := hp1
  have hproj₂ : r₂ = project e₂ f2' tr2' := hp2
  have hcnt_eq : buildersCount m₁ a = buildersCount m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hw := within_builders_count a hent1.2.1 j hj
    have hadd : addr (a.state + buildersCountOffset a.preset) + BitVec.ofNat 64 j =
        addr (a.state + buildersCountOffset a.preset + j) :=
      addr_add_nat _ j (by have := fits_builders_count a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hnext_eq : nextBuilderIndex m₁ a = nextBuilderIndex m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hw := within_next_idx a hent1.2.1 j hj
    have hadd : addr (a.state + nextWithdrawalBuilderIndexOffset a.preset) + BitVec.ofNat 64 j =
        addr (a.state + nextWithdrawalBuilderIndexOffset a.preset + j) :=
      addr_add_nat _ j (by have := fits_next_idx a hent1.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inl hw) (by dsimp [spec]; exact not_false)
  have hsweep_eq : sweepCount m₁ a = sweepCount m₂ a := by
    refine u64At_eq_of_agree m₁ m₂ _ (fun j hj => ?_)
    have hfitC : Fits a.processed_builders_sweep_count 8 := hent1.2.2.2.1
    have hw := within_sweep_count a hfitC j hj
    have hadd : addr a.processed_builders_sweep_count + BitVec.ofNat 64 j =
        addr (a.processed_builders_sweep_count + j) :=
      addr_add_nat _ j (by unfold Fits at hfitC; omega)
    rw [hadd] at hw
    exact hnonsec _ (Or.inr hw) (by dsimp [spec]; exact not_false)
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds1, hrds2, hcnt_eq, hpf]
  · rw [hwrs1, hwrs2, hcnt_eq, hnext_eq, hsweep_eq, hpf]
  · change tr1'.length = tr2'.length
    rw [hstp1, hstp2, hcnt_eq, hnext_eq, hsweep_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes1
  let regs : Regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi
    (addr a.processed_builders_sweep_count)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.state (beaconStateMinBytes a.preset) p ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes1.size }
  let e : Env :=
    { base := base
      textSize := bytes1.size
      fetch := fetchAt bytes1 (instrAt .minimal) base
      loaded := bytesLoaded bytes1 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes1 base mem :=
    mkCodeMem_bytesLoaded base bytes1 (by decide) (by decide)
  have hv : ⟨none, .minimal, some .gloas, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .gloas, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalBuilderIndexOffset; decide,
      by decide, by unfold Fits a; decide,
      Or.inl (by unfold a beaconStateMinBytes nextWithdrawalBuilderIndexOffset; decide)⟩
  · refine
      { valid := trivial
        loaded := hload
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by intro x hx; simp [argsList, a] at hx; rcases hx with rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi2 : i < 2 := hi
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
            simp [e, cpu, regs, argsList, a, sysvArgRegs, Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by decide
        stackFits := by decide
        returnCanonical := by
          have hr : mem.readSize .q rsp = 0#64 := by decide
          change canonical (mem.readSize .q rsp) = true
          rw [hr]; decide
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, rsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 45
            bv_omega
          · change ¬(Within 0x100000 (beaconStateMinBytes .minimal) p ∨ Within 0x400000 8 p)
            unfold Within beaconStateMinBytes nextWithdrawalBuilderIndexOffset; bv_omega
          · change ¬Within 0x100000 (beaconStateMinBytes .minimal) p
            unfold Within beaconStateMinBytes nextWithdrawalBuilderIndexOffset; bv_omega
        dataApart := fun p hp => by
          change Within 0x100000 (beaconStateMinBytes .minimal) p at hp
          change ¬(p - 0x10000#64).toNat < 45
          unfold Within beaconStateMinBytes nextWithdrawalBuilderIndexOffset at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_update_next_withdrawal_builder_index
