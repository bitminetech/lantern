import LanternReference.IncreaseBalance
import LanternModels.X86_64.lantern_increase_balanceImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_increase_balance` (`fork` object, 23 bytes,
presets `mainnet` and `minimal`, all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_increase_balance

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_increase_balance
open Lantern.Reference
open Lantern.Reference.IncreaseBalance
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.IncreaseBalance.spec
abbrev argsList := Lantern.Reference.IncreaseBalance.argsList

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 7

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, _, _⟩ => bytes1
  | _ => bytes0

def presetBytes : Preset → ByteArray
  | .mainnet => bytes0
  | .minimal => bytes1

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantBytes v = presetBytes p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

private theorem presetBytes_size (p : Preset) :
    (presetBytes p).size = 23 := by
  cases p <;> decide

private def i0 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi }), 3⟩
private def i1 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdx }), 3⟩
private def i2 (p : Preset) : Instr :=
  ⟨.mov .q (.reg .r8) (.mem { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset p) }), 7⟩
private def i3 : Instr := ⟨.bin .add .q (.reg .r8) (.reg .rdi), 3⟩
private def i4 : Instr :=
  ⟨.bin .add .q (.mem { base := some .r8, index := some .rcx, scale := .s8 }) (.reg .rax), 4⟩
private def i5 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i6 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) : Nat → Option Instr
  | 0  => some i0
  | 3  => some i1
  | 6  => some (i2 p)
  | 13 => some i3
  | 16 => some i4
  | 20 => some i5
  | 22 => some i6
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

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j)).filter
    (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
    (pubFilter e)

private theorem step_add_mem_reg_q {s : Cpu} {len : Nat} (ea : Ea) (r : GPR)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.bin .add .q (.mem ea) (.reg r), len⟩ s =
      let nr := s.rip + BitVec.ofNat 64 len
      let a := s.readOperand .q nr (.mem ea)
      let b := s.readOperand .q nr (.reg r)
      let res := Flags.addResult .q a b
      let s1 := s.setFlags (Flags.add .q a b s.flags)
      (s1.writeOperand .q nr (.mem ea) res).setRip nr := by
  simp [X86.step, Cpu.stopped, h, wellFormed2, Operand.isMem, Op.lockIllegal, Op.anyLocked,
    Op.lockable, hl]

private theorem mem_writeSize_q_preserves_loaded {bs : ByteArray} {base : Val} {mem : Mem}
    (hsz : bs.size = 23) (hfit : Fits a 8) (hload : bytesLoaded bs base mem)
    (hapart : ∀ p, Within a 8 p → ¬(p - base).toNat < bs.size) :
    bytesLoaded bs base (mem.writeSize .q (addr a) v) := by
  refine ⟨hload.1, fun k => ⟨(hload.2 k).1, ?_⟩⟩
  have hk_lt : k.val < 23 := hsz ▸ k.isLt
  have hnw : ¬Within a 8 (base + BitVec.ofNat 64 k.val) := by
    intro hw
    have hlt : ((base + BitVec.ofNat 64 k.val) - base).toNat < bs.size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
      exact k.isLt
    exact hapart _ hw hlt
  rw [writeSize_q_unchanged mem a v hfit _ hnw]
  exact (hload.2 k).2

private theorem readLE_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat) :
    ∀ w off, (∀ j < w, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) w = readLE m₂ (b + off) w
  | 0, _, _ => rfl
  | w + 1, off, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    have ih := readLE_eq_of_agree m₁ m₂ b w (off + 1) fun j hj => by
      have h1 := h (j + 1) (by omega)
      rwa [show b + off + (j + 1) = b + (off + 1) + j by omega] at h1
    simp only [readLE, byteAt, h0]
    rw [show b + off + 1 = b + (off + 1) by omega, ih]

private theorem u64At_eq_of_agree {m₁ m₂ : Lantern.Reference.Memory} {b : Nat}
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b :=
  readLE_eq_of_agree m₁ m₂ b 8 0 (by simpa using h)

private theorem within_of_le_add {a n b k : Nat} (hle : a ≤ b) (hadd : b + k ≤ a + n)
    (hfit : Fits a n) {j : Nat} (hj : j < k) :
    Within a n (addr (b + j)) := by
  have hlt : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem balancesOffset_fits (p : Preset) :
    balancesOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem readN_writeSize_q_outside (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    ∀ n (p : Val), (∀ j < n, ¬Within a 8 (p + BitVec.ofNat 64 j)) →
      (mem.writeSize .q (addr a) v).readN p n = mem.readN p n
  | 0, _, _ => rfl
  | n + 1, p, h => by
    have h0 : ¬Within a 8 p := by simpa using h 0 (by omega)
    have hr := writeSize_q_unchanged mem a v hfit p h0
    have ih := readN_writeSize_q_outside mem a v hfit n (p + 1) fun j hj => by
      have h1 := h (j + 1) (by omega)
      have hadd : p + 1 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (j + 1) := by bv_omega
      rw [hadd]
      exact h1
    simp only [Mem.readN, hr, ih]

private theorem u64At_writeSize_q_self (mem : Mem) (a : Nat) (v : Nat)
    (hv : v < 2 ^ 64) (hfit : Fits a 8) :
    u64At (mem.writeSize .q (addr a) (BitVec.ofNat 64 v)).read a = v := by
  have h := readLE_write8 mem a (BitVec.ofNat 64 v) hfit
  simpa [u64At, Mem.writeSize, Size.bytes, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] using h

private theorem target_fits {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a) :
    Fits (targetBalanceAddr m a) 8 := by
  rcases hent with ⟨_, _, _, _, hfit_bal, _, _, hidx, _⟩
  unfold Fits targetBalanceAddr balanceAddr at *
  omega

private theorem target_apart_fixed {m : Lantern.Reference.Memory} {a : Args} (hent : spec.entry m a)
    {p : Lantern.Reference.Address} (hw : Within (targetBalanceAddr m a) 8 p) :
    ¬Within a.state (beaconStateMinBytes a.preset) p := by
  rcases hent with ⟨_, _, _, hle, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

private theorem target_apart_other_balance {m : Lantern.Reference.Memory} {a : Args}
    (hent : spec.entry m a) {i : Nat} (_hi : i < balancesCount m a) (hne : i ≠ u64At m a.index)
    {p : Lantern.Reference.Address} (hw : Within (balanceAddr m a i) 8 p) :
    ¬Within (targetBalanceAddr m a) 8 p := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvm : VariantMatch e a.preset) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads = expectedReads e m a ∧
      (project e f trace).writes = expectedWrites e m a ∧
      (project e f trace).calls = [] ∧
      (project e f trace).steps = 7 := by
  obtain ⟨v, hv, hvp, hts, hfetch, hload_pred, hentryOff, _hvalid⟩ := hvm
  have hbs_eq : variantBytes v = presetBytes a.preset := variantBytes_eq hv hvp
  have hbs_sz : (presetBytes a.preset).size = 23 := presetBytes_size a.preset
  rw [hbs_eq] at hts hfetch hload_pred
  rw [hvp] at hfetch
  have hload0 : bytesLoaded (presetBytes a.preset) e.base e.cpu.mem := by
    rw [← hload_pred]; exact hadm.loaded
  have hmem0 : ∀ p, e.cpu.mem.read p = m p := hadm.memory
  have hpc0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentryOff]
  have harg0 : e.cpu.regs.get .rdi = addr a.state :=
    hadm.argValues 0 (by simp [argsList, IncreaseBalance.argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.index :=
    hadm.argValues 1 (by simp [argsList, IncreaseBalance.argsList])
  have harg2 : e.cpu.regs.get .rdx = addr a.delta :=
    hadm.argValues 2 (by simp [argsList, IncreaseBalance.argsList])
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hidx_fit : Fits a.index 8 := hent.2.2.2.2.2.2.1
  have hdlt_fit : Fits a.delta 8 := hent.2.2.2.2.2.2.2.2.2.1
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := target_fits hent
  have hnoOv : u64At m (targetBalanceAddr m a) + u64At m a.delta < 2 ^ 64 :=
    hent.2.2.2.2.2.2.2.2.2.2.2.2
  have hrsp0 : e.cpu.regs.get .rsp = e.cpu.regs.get .rsp := rfl

  -- Step 0: mov (%rsi), %rcx
  have hfet0 : e.fetch e.cpu = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base e.cpu 0 i0 hload0 hpc0 rfl (by rw [hbs_sz]; decide)
  obtain ⟨s1, hs1_def⟩ : ∃ s1 : Cpu, s1 = X86.step i0 e.cpu := ⟨_, rfl⟩
  have hs1_eq := step_mov_reg_mem (s := e.cpu) (len := 3) .q .rcx { base := some .rsi } hadm.live rfl
  change X86.step i0 e.cpu = _ at hs1_eq
  rw [← hs1_def] at hs1_eq
  have hs1_live : s1.ms = none := by rw [hs1_eq]; exact hadm.live
  have hs1_mem : s1.mem = e.cpu.mem := by rw [hs1_eq]
  have hs1_rip : s1.rip = e.base + BitVec.ofNat 64 3 := by
    rw [hs1_eq]; dsimp only; rw [hpc0, BitVec.add_assoc]; rfl
  have hs1_rcx : s1.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs1_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q]
    simp [Ea.addr, Ea.offset, harg1]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.index hmem0 hidx_fit
  have hs1_rdi : s1.regs.get .rdi = addr a.state := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdi (by decide), harg0]
  have hs1_rdx : s1.regs.get .rdx = addr a.delta := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rdx (by decide), harg2]
  have hs1_rsp : s1.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs1_eq]; dsimp only; rw [regs_set_ne _ .rcx .rsp (by decide)]

  -- Step 1: mov (%rdx), %rax
  have hfet1 : e.fetch s1 = some i1 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s1 3 i1 (by rw [hs1_mem]; exact hload0) hs1_rip rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨s2, hs2_def⟩ : ∃ s2 : Cpu, s2 = X86.step i1 s1 := ⟨_, rfl⟩
  have hs2_eq := step_mov_reg_mem (s := s1) (len := 3) .q .rax { base := some .rdx } hs1_live rfl
  change X86.step i1 s1 = _ at hs2_eq
  rw [← hs2_def] at hs2_eq
  have hs2_live : s2.ms = none := by rw [hs2_eq]; exact hs1_live
  have hs2_mem : s2.mem = e.cpu.mem := by rw [hs2_eq]; exact hs1_mem
  have hs2_rip : s2.rip = e.base + BitVec.ofNat 64 6 := by
    rw [hs2_eq]; dsimp only; rw [hs1_rip, BitVec.add_assoc]; rfl
  have hs2_rax : s2.regs.get .rax = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs2_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q, hs1_mem]
    simp [Ea.addr, Ea.offset, hs1_rdx]
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m a.delta hmem0 hdlt_fit
  have hs2_rcx : s2.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rax .rcx (by decide), hs1_rcx]
  have hs2_rdi : s2.regs.get .rdi = addr a.state := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rax .rdi (by decide), hs1_rdi]
  have hs2_rsp : s2.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs2_eq]; dsimp only; rw [regs_set_ne _ .rax .rsp (by decide), hs1_rsp]

  -- Step 2: mov balancesOffset(%rdi), %r8
  have hfet2 : e.fetch s2 = some (i2 a.preset) := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s2 6 (i2 a.preset) (by rw [hs2_mem]; exact hload0) hs2_rip rfl
      (by rw [hbs_sz]; simp [i2])
  obtain ⟨s3, hs3_def⟩ : ∃ s3 : Cpu, s3 = X86.step (i2 a.preset) s2 := ⟨_, rfl⟩
  have hs3_ea : ({ base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) } : Ea).addr
      s2 (s2.rip + BitVec.ofNat 64 7) = addr (a.state + balancesOffset a.preset) := by
    simp [Ea.addr, Ea.offset, hs2_rdi, addr, BitVec.ofNat_add]
  have hs3_eq := step_mov_reg_mem (s := s2) (len := 7) .q .r8
    { base := some .rdi, disp := BitVec.ofNat 64 (balancesOffset a.preset) } hs2_live rfl
  change X86.step (i2 a.preset) s2 = _ at hs3_eq
  rw [← hs3_def] at hs3_eq
  have hs3_live : s3.ms = none := by rw [hs3_eq]; exact hs2_live
  have hs3_mem : s3.mem = e.cpu.mem := by rw [hs3_eq]; exact hs2_mem
  have hs3_rip : s3.rip = e.base + BitVec.ofNat 64 13 := by
    rw [hs3_eq]; dsimp only; rw [hs2_rip, BitVec.add_assoc]; rfl
  have hs3_r8 : s3.regs.get .r8 = BitVec.ofNat 64 (balancesPartOffset m a) := by
    rw [hs3_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q, hs2_mem, hs3_ea]
    have hbo_fit : Fits (a.state + balancesOffset a.preset) 8 := by
      have hbf := balancesOffset_fits a.preset
      unfold Fits at hst_fit ⊢; omega
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.state + balancesOffset a.preset) hmem0 hbo_fit
  have hs3_rax : s3.regs.get .rax = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rax (by decide), hs2_rax]
  have hs3_rcx : s3.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rcx (by decide), hs2_rcx]
  have hs3_rdi : s3.regs.get .rdi = addr a.state := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rdi (by decide), hs2_rdi]
  have hs3_rsp : s3.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs3_eq]; dsimp only; rw [regs_set_ne _ .r8 .rsp (by decide), hs2_rsp]

  -- Step 3: add %rdi, %r8
  have hfet3 : e.fetch s3 = some i3 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s3 13 i3 (by rw [hs3_mem]; exact hload0) hs3_rip rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨s4, hs4_def⟩ : ∃ s4 : Cpu, s4 = X86.step i3 s3 := ⟨_, rfl⟩
  have hs4_eq := step_add_reg_reg (s := s3) (len := 3) .q .r8 .rdi hs3_live
  change X86.step i3 s3 = _ at hs4_eq
  rw [← hs4_def] at hs4_eq
  have hs4_live : s4.ms = none := by rw [hs4_eq]; exact hs3_live
  have hs4_mem : s4.mem = e.cpu.mem := by rw [hs4_eq]; exact hs3_mem
  have hs4_rip : s4.rip = e.base + BitVec.ofNat 64 16 := by
    rw [hs4_eq]; dsimp only; rw [hs3_rip, BitVec.add_assoc]; rfl
  have hs4_r8 : s4.regs.get .r8 = addr (a.state + balancesPartOffset m a) := by
    rw [hs4_eq]; dsimp only
    rw [regs_set_same, Value.writeView_q, Flags.addResult, trunc_q, getReg_q, getReg_q,
      hs3_r8, hs3_rdi, BitVec.add_comm]
    simp [addr, BitVec.ofNat_add]
  have hs4_rax : s4.regs.get .rax = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .r8 .rax (by decide), hs3_rax]
  have hs4_rcx : s4.regs.get .rcx = BitVec.ofNat 64 (u64At m a.index) := by
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .r8 .rcx (by decide), hs3_rcx]
  have hs4_rsp : s4.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs4_eq]; dsimp only; rw [regs_set_ne _ .r8 .rsp (by decide), hs3_rsp]

  -- Step 4: add %rax, (%r8,%rcx,8)
  have hfet4 : e.fetch s4 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s4 16 i4 (by rw [hs4_mem]; exact hload0) hs4_rip rfl
      (by rw [hbs_sz]; decide)
  obtain ⟨s5, hs5_def⟩ : ∃ s5 : Cpu, s5 = X86.step i4 s4 := ⟨_, rfl⟩
  have hs4_ea : ({ base := some .r8, index := some .rcx, scale := .s8 } : Ea).addr s4 (s4.rip + BitVec.ofNat 64 4) =
      addr (targetBalanceAddr m a) := by
    simp [Ea.addr, Ea.offset, hs4_r8, hs4_rcx, Scale.toVal,
      targetBalanceAddr, balanceAddr, addr]
    simp only [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
  have hs5_eq := step_add_mem_reg_q (s := s4) (len := 4)
    { base := some .r8, index := some .rcx, scale := .s8 } .rax hs4_live rfl
  change X86.step i4 s4 = _ at hs5_eq
  rw [← hs5_def] at hs5_eq
  have hs5_mem_eq : s5.mem = e.cpu.mem.writeSize .q (addr (targetBalanceAddr m a))
      (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) := by
    rw [hs5_eq]; dsimp only
    simp only [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.readOperand, Cpu.readMem,
      hs4_ea, hs4_mem, hs4_rax, getReg_q, Flags.addResult, trunc_q]
    have hread : e.cpu.mem.readSize .q (addr (targetBalanceAddr m a)) =
        BitVec.ofNat 64 (u64At m (targetBalanceAddr m a)) :=
      readSize_q_eq_ofNat_u64At e.cpu.mem m (targetBalanceAddr m a) hmem0 hbal_fit
    rw [hread]
    simp [Cpu.setFlags, hs4_mem, Ea.addr, Ea.offset, hs4_r8, hs4_rcx, Scale.toVal,
      targetBalanceAddr, balanceAddr, addr, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]
  have hs5_live : s5.ms = none := by
    rw [hs5_eq]; dsimp only; exact hs4_live
  have hs5_rip : s5.rip = e.base + BitVec.ofNat 64 20 := by
    rw [hs5_eq]; dsimp only
    simp only [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, hs4_rip, BitVec.add_assoc]
    rfl
  have hs5_rsp : s5.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs5_eq]; dsimp only
    simp only [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, hs4_rsp]
  have hs5_regs_callee : ∀ r ∈ sysvCalleeSaved, s5.regs.get r = e.cpu.regs.get r := by
    intro r hr
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hne_rcx : r ≠ .rcx := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_rax : r ≠ .rax := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hne_r8  : r ≠ .r8  := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs5_eq]; dsimp only
    simp only [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags]
    rw [hs4_eq]; dsimp only; rw [Value.writeView_q, regs_set_ne _ .r8 r hne_r8.symm]
    rw [hs3_eq]; dsimp only; rw [Value.writeView_q, regs_set_ne _ .r8 r hne_r8.symm]
    rw [hs2_eq]; dsimp only; rw [Value.writeView_q, regs_set_ne _ .rax r hne_rax.symm]
    rw [hs1_eq]; dsimp only; rw [Value.writeView_q, regs_set_ne _ .rcx r hne_rcx.symm]

  have hload5 : bytesLoaded (presetBytes a.preset) e.base s5.mem := by
    rw [hs5_mem_eq]
    exact mem_writeSize_q_preserves_loaded hbs_sz hbal_fit hload0 fun p hp => by
      rw [← hts]
      exact hadm.dataApart p hp

  -- Step 5: xor %eax, %eax
  have hfet5 : e.fetch s5 = some i5 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s5 20 i5 hload5 hs5_rip rfl (by rw [hbs_sz]; decide)
  obtain ⟨s6, hs6_def⟩ : ∃ s6 : Cpu, s6 = X86.step i5 s5 := ⟨_, rfl⟩
  have hs6_eq := step_xor_reg_reg (s := s5) (len := 2) .d .rax .rax hs5_live
  change X86.step i5 s5 = _ at hs6_eq
  rw [← hs6_def] at hs6_eq
  have hs6_live : s6.ms = none := by rw [hs6_eq]; exact hs5_live
  have hs6_mem : s6.mem = s5.mem := by rw [hs6_eq]
  have hs6_rip : s6.rip = e.base + BitVec.ofNat 64 22 := by
    rw [hs6_eq]; dsimp only; rw [hs5_rip, BitVec.add_assoc]; rfl
  have hs6_rax : s6.regs.get .rax = 0#64 := by
    rw [hs6_eq]; dsimp only
    rw [regs_set_same, BitVec.xor_self, Value.trunc]
    simp [Value.writeView, Value.trunc]
  have hs6_rsp : s6.regs.get .rsp = e.cpu.regs.get .rsp := by
    rw [hs6_eq]; dsimp only
    rw [regs_set_ne _ .rax .rsp (by decide), hs5_rsp]
  have hs6_regs_callee : ∀ r ∈ sysvCalleeSaved, s6.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hr' := hr
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hne : r ≠ .rax := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs6_eq]; dsimp only
    rw [regs_set_ne _ .rax r hne.symm]
    exact hs5_regs_callee r hr

  -- Step 6: ret
  have hload6 : bytesLoaded (presetBytes a.preset) e.base s6.mem := by
    rw [hs6_mem]; exact hload5
  have hfet6 : e.fetch s6 = some i6 := by
    rw [hfetch]
    exact fetchAt_of_loaded _ _ e.base s6 22 i6 hload6 hs6_rip rfl (by rw [hbs_sz]; decide)
  have hb_eq : e.bound = 8 := by rw [hbound]; rfl
  have hretApart : ∀ j < 8, ¬Within (targetBalanceAddr m a) 8 (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    intro j hj hw
    have hstk : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
      unfold stack stackLow
      rw [hb_eq]
      have : (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) - (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 8) =
          BitVec.ofNat 64 j := by
        bv_omega
      rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hadm.stackApart _ hstk).2.2 hw
  have hretCan : canonical (s6.mem.readSize .q (s6.regs.get .rsp)) = true := by
    rw [hs6_mem, hs5_mem_eq, hs6_rsp]
    change canonical ((e.cpu.mem.writeSize .q (addr (targetBalanceAddr m a)) _).readN (e.cpu.regs.get .rsp) 8) = true
    rw [readN_writeSize_q_outside e.cpu.mem (targetBalanceAddr m a) _ hbal_fit 8 _ hretApart]
    exact hadm.returnCanonical
  obtain ⟨f, hf_def⟩ : ∃ f : Cpu, f = X86.step i6 s6 := ⟨_, rfl⟩
  have hf_eq : f =
      { (s6.setReg .q .rsp (s6.regs.get .rsp + 8)) with
        rip := s6.mem.readSize .q (s6.regs.get .rsp) } := by
    rw [hf_def]; exact step_ret_taken hs6_live hretCan
  have hf_mem : f.mem = s5.mem := by rw [hf_eq, Cpu.setReg, hs6_mem]
  have hf_rax : f.regs.get .rax = 0#64 := by
    rw [hf_eq]; simp [Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hs6_rax]
  have hf_rsp : f.regs.get .rsp = e.cpu.regs.get .rsp + 8 := by
    rw [hf_eq]; simp [Cpu.setReg, hs6_rsp]
  have hf_rip : f.rip = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [hf_eq, hs6_mem, hs5_mem_eq, hs6_rsp]
    change (e.cpu.mem.writeSize .q (addr (targetBalanceAddr m a)) _).readN (e.cpu.regs.get .rsp) 8 = _
    rw [readN_writeSize_q_outside e.cpu.mem (targetBalanceAddr m a) _ hbal_fit 8 _ hretApart]
    rfl
  have hf_callee : ∀ r ∈ sysvCalleeSaved, f.regs.get r = e.cpu.regs.get r := by
    intro r hr
    have hr' := hr
    simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr'
    have hne : r ≠ .rsp := by rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf_eq]; simp only [Cpu.setReg]; rw [Value.writeView_q, regs_set_ne _ .rsp r hne.symm, hs6_regs_callee r hr]
  have hf_df : f.flags.df = false := by
    have h1 : s1.flags.df = false := by rw [hs1_eq]; exact hadm.direction
    have h2 : s2.flags.df = false := by rw [hs2_eq]; exact h1
    have h3 : s3.flags.df = false := by rw [hs3_eq]; exact h2
    have h4 : s4.flags.df = false := by rw [hs4_eq]; simp [Flags.add, Flags.fromResult, h3]
    have h5 : s5.flags.df = false := by rw [hs5_eq]; simp [Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.setFlags, Flags.add, Flags.fromResult, h4]
    have h6 : s6.flags.df = false := by rw [hs6_eq]; simp [Flags.logic, Flags.fromResult, h5]
    rw [hf_eq]; exact h6

  let trace : List (Val × Instr) :=
    [(e.cpu.rip, i0), (s1.rip, i1), (s2.rip, i2 a.preset), (s3.rip, i3),
     (s4.rip, i4), (s5.rip, i5), (s6.rip, i6)]
  have hrun : Run e.fetch e.cpu trace f := by
    refine .step hadm.live hfet0 ?_
    rw [← hs1_def]; refine .step hs1_live hfet1 ?_
    rw [← hs2_def]; refine .step hs2_live hfet2 ?_
    rw [← hs3_def]; refine .step hs3_live hfet3 ?_
    rw [← hs4_def]; refine .step hs4_live hfet4 ?_
    rw [← hs5_def]; refine .step hs5_live hfet5 ?_
    rw [← hs6_def]; refine .step hs6_live hfet6 ?_
    rw [← hf_def]; exact .nil f
  have hcl : closes 0 trace = true := by
    simp [trace, closes, i0, i1, i2, i3, i4, i5, i6, isReturn, isCall]
  let obs := observe e.cpu (trace.map Prod.snd)
  have hobs : obs =
      [(e.cpu, i0), (s1, i1), (s2, i2 a.preset), (s3, i3), (s4, i4), (s5, i5), (s6, i6)] := by
    simp only [obs, trace, List.map, observe]
    rw [← hs1_def, ← hs2_def, ← hs3_def, ← hs4_def, ← hs5_def, ← hs6_def]

  have hcalls_nil : calls e obs = [] := by
    rw [hobs]
    exact calls_eq_nil_of_no_call e _ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)

  have hacc0 : accessOf i0 e.cpu = [⟨false, addr a.index, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i0, Ea.addr, Ea.offset, harg1, Size.bytes]
  have hacc1 : accessOf i1 s1 = [⟨false, addr a.delta, 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i1, Ea.addr, Ea.offset, hs1_rdx, Size.bytes]
  have hacc2 : accessOf (i2 a.preset) s2 = [⟨false, addr (a.state + balancesOffset a.preset), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i2, Ea.offset, hs2_rdi, addr, BitVec.ofNat_add, Size.bytes]
  have hacc3 : accessOf i3 s3 = [] := by
    simp [accessOf, dataAccesses, operandAccess, i3]
  have hacc4 : accessOf i4 s4 =
      [⟨false, addr (targetBalanceAddr m a), 8⟩, ⟨true, addr (targetBalanceAddr m a), 8⟩] := by
    simp [accessOf, dataAccesses, operandAccess, i4, Ea.offset, hs4_r8, hs4_rcx, Scale.toVal,
      targetBalanceAddr, balanceAddr, addr, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm,
      Size.bytes]
  have hacc5 : accessOf i5 s5 = [] := by
    simp [accessOf, dataAccesses, operandAccess, i5, operandAccess]
  have hret_f := ret_accesses_filtered e s6 i6 rfl (by rw [hb_eq]; decide)
    (by rw [hb_eq]; decide) hs6_rsp

  have hwrites_eq : (project e f trace).writes = expectedWrites e m a := by
    change dataBytes e true obs = expectedWrites e m a
    rw [hobs]
    simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc0, hacc1, hacc2, hacc3, hacc4, hacc5]
    have h4w : ([⟨false, addr (targetBalanceAddr m a), 8⟩,
        ⟨true, addr (targetBalanceAddr m a), 8⟩] : List DataAccess).filter (·.write == true) =
        [⟨true, addr (targetBalanceAddr m a), 8⟩] := by simp
    have hf_false : ∀ x : Lantern.Reference.Address,
        ([⟨false, x, 8⟩] : List DataAccess).filter (·.write == true) = [] := fun _ => by simp
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.filter_append, List.filter_append, hf_false, hf_false, hf_false, h4w,
      List.filter_nil, List.nil_append, List.nil_append, List.nil_append, List.nil_append]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append]
    rw [hret_f.2, List.append_nil]
    simp only [DataAccess.addresses, List.filter_nil, List.append_nil, expectedWrites]
    rfl

  have hreads_eq : (project e f trace).reads = expectedReads e m a := by
    change dataBytes e false obs = expectedReads e m a
    rw [hobs]
    simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      hacc0, hacc1, hacc2, hacc3, hacc4, hacc5]
    have h4r : ([⟨false, addr (targetBalanceAddr m a), 8⟩,
        ⟨true, addr (targetBalanceAddr m a), 8⟩] : List DataAccess).filter (·.write == false) =
        [⟨false, addr (targetBalanceAddr m a), 8⟩] := by simp
    have hf_true : ∀ x : Lantern.Reference.Address,
        ([⟨false, x, 8⟩] : List DataAccess).filter (·.write == false) = [⟨false, x, 8⟩] :=
      fun _ => by simp
    rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append,
      List.filter_append, List.filter_append, hf_true, hf_true, hf_true, h4r,
      List.filter_nil, List.nil_append]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append]
    rw [hret_f.1, List.append_nil]
    simp only [DataAccess.addresses, List.filter_nil, List.append_nil, expectedReads, List.filter_append, List.append_assoc]
    rfl

  refine ⟨f, trace, hrun, hcl, ?_, ⟨hf_rip, hf_rsp, hf_callee, hf_df⟩, hreads_eq, hwrites_eq, hcalls_nil, rfl⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := ?_
      calls := ?_
      stack := ?_
      steps := ?_
      effects := rfl }
  · -- result
    refine ⟨by change (f.regs.get .rax).toNat = Status.OK; rw [hf_rax]; rfl, ?_, ?_⟩
    · obtain ⟨s', hexp, hsz', hval⟩ := expectedState_ok hent.2.2.2.2.2.2.2.1 hnoOv
      refine ⟨s', hexp, hsz', fun i hi => ?_⟩
      have hbc : i < balancesCount m a := hsz' ▸ hi
      have hfit_i : Fits (balanceAddr m a i) 8 := by
        have := hent.2.2.2.2.1
        unfold Fits balanceAddr at *; omega
      rw [hval i hi]
      by_cases heq : i = u64At m a.index
      · subst heq
        simp only [↓reduceIte]
        refine ⟨hnoOv, ?_⟩
        change u64At f.mem.read (balanceAddr m a (u64At m a.index)) =
          u64At m (targetBalanceAddr m a) + u64At m a.delta
        rw [hf_mem, hs5_mem_eq]
        exact u64At_writeSize_q_self e.cpu.mem (targetBalanceAddr m a) _ hnoOv hbal_fit
      · simp only [heq, ↓reduceIte]
        have hlt_bal : u64At m (balanceAddr m a i) < 2 ^ 64 := IncreaseBalance.u64At_lt m _
        refine ⟨hlt_bal, ?_⟩
        apply u64At_eq_of_agree
        intro j hj
        have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (balanceAddr m a i + j)) := by
          apply target_apart_other_balance hent hbc heq
          have hlt2 : balanceAddr m a i + j < 2 ^ 64 := by unfold Fits at hfit_i; omega
          unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
        change f.mem.read (addr (balanceAddr m a i + j)) = m (addr (balanceAddr m a i + j))
        rw [hf_mem, hs5_mem_eq, writeSize_q_unchanged e.cpu.mem (targetBalanceAddr m a) _ hbal_fit _ hnw,
          hmem0]
    · intro i hi
      have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (a.state + i)) := by
        intro hw
        apply target_apart_fixed hent hw
        have hlt2 : a.state + i < 2 ^ 64 := by unfold Fits at hst_fit; omega
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
      change f.mem.read (addr (a.state + i)) = m (addr (a.state + i))
      rw [hf_mem, hs5_mem_eq, writeSize_q_unchanged e.cpu.mem (targetBalanceAddr m a) _ hbal_fit _ hnw,
        hmem0]
  · -- writes
    intro p hp
    rw [hwrites_eq] at hp
    simp only [expectedWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    left
    exact within_of_add hbal_fit hj
  · -- reads
    intro p hp
    rw [hreads_eq] at hp
    simp only [expectedReads, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
    · left; right; right; left
      exact within_of_add hidx_fit hj
    · left; right; right; right
      exact within_of_add hdlt_fit hj
    · left; left
      have hle := balancesOffset_fits a.preset
      have hadd : addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j =
          addr (a.state + balancesOffset a.preset + j) := by
        simp [addr, BitVec.ofNat_add, BitVec.add_assoc]
      rw [hadd]
      exact within_of_le_add (by omega) (by omega) hst_fit hj
    · right; left
      exact within_of_add hbal_fit hj
  · -- unchanged
    intro p hnw _ _
    change f.mem.read p = m p
    rw [hf_mem, hs5_mem_eq, writeSize_q_unchanged e.cpu.mem (targetBalanceAddr m a) _ hbal_fit p hnw,
      hmem0]
  · -- rollback
    intro hne; exfalso; apply hne
    change (f.regs.get .rax).toNat = 0
    rw [hf_rax]; rfl
  · -- noFailedEffects
    intro hne; exfalso; apply hne
    change (f.regs.get .rax).toNat = 0
    rw [hf_rax]; rfl
  · -- calls
    intro c hc
    change c ∈ calls e obs at hc
    rw [hcalls_nil] at hc
    exact absurd hc (List.not_mem_nil)
  · -- stack
    change stackUse e obs ≤ 8
    rw [hobs]
    have hsp0 : (e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp).toNat ≤ 8 := by
      have : e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = 8#64 := by bv_omega
      rw [this]; decide
    exact stackUse_le_of_all e _ 8 (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hs1_rsp]; exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hs2_rsp]; exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hs3_rsp]; exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hs4_rsp]; exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 8; rw [hs5_rsp]; exact hsp0
      · change (e.cpu.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 8; rw [hs6_rsp]; exact hsp0)
  · -- steps
    change trace.length ≤ stepBound m a
    simp [trace, stepBound]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvm⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ :=
    eval_fn e m a hent hfix hadm hbound hvm
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1, hb1⟩, hvm1⟩ ⟨⟨hfix2, hadm2, hb2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁, hrun₁, hcl₁, _, _, hrds₁, hwrs₁, hcls₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hvm1
  obtain ⟨f₂', tr₂, hrun₂, hcl₂, _, _, hrds₂, hwrs₂, hcls₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hvm2
  rcases hex1 with ⟨t₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨t₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁ hcl₁ hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂ hcl₂ hr₂ hc₂
  have hidx_eq : u64At m₁ a.index = u64At m₂ a.index := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_of_add hent1.2.2.2.2.2.2.1 hj
    rw [addr_add_nat a.index j (by have := hent1.2.2.2.2.2.2.1; unfold Fits at this; omega)] at hw
    exact hnonsec _ (Or.inr (Or.inr (Or.inl hw))) (by dsimp [spec]; exact not_false)
  have hbo_eq : balancesPartOffset m₁ a = balancesPartOffset m₂ a := by
    apply u64At_eq_of_agree
    intro j hj
    have hle := balancesOffset_fits a.preset
    exact hnonsec _ (Or.inl (within_of_le_add (by omega) (by omega) hent1.2.1 hj))
      (by dsimp [spec]; exact not_false)
  have htgt_eq : targetBalanceAddr m₁ a = targetBalanceAddr m₂ a := by
    simp only [targetBalanceAddr, balanceAddr, hidx_eq, hbo_eq]
  have hpf := pubFilter_eq hpub
  rw [hproj₁, hproj₂, hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂, hstp₁, hstp₂]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [expectedReads, htgt_eq, hpf]
  · simp only [expectedWrites, htgt_eq, hpf]

private theorem mkCodeMem_read_outside (base : Val) (bs : ByteArray)
    (hfit : base.toNat + bs.size ≤ 2 ^ 64) {p : Val}
    (hout : ¬(p - base).toNat < bs.size) :
    (mkCodeMem base bs).read p = 0#8 := by
  have hnone : ((List.finRange bs.size).map fun i =>
      (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bs[i.val].toNat)).find?
      (fun x => x.1 == p) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp only [List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, rfl⟩
    simp only [beq_iff_eq]
    intro heq
    apply hout
    rw [← heq, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    exact i.isLt
  simp only [Mem.read, mkCodeMem]
  rw [hnone]
  rfl

private theorem readLE_zero_of_all (m : Lantern.Reference.Memory) :
    ∀ w a, (∀ j < w, m (addr (a + j)) = 0#8) → readLE m a w = 0
  | 0, _, _ => rfl
  | w + 1, a, h => by
    have h0 := h 0 (by omega)
    have ih := readLE_zero_of_all m w (a + 1) fun j hj => by
      rw [show a + 1 + j = a + (j + 1) by omega]; exact h (j + 1) (by omega)
    simp only [readLE, byteAt, Nat.add_zero] at *
    rw [h0, ih]
    rfl

private def nvArgs : Args := ⟨.minimal, 0x100000, 0x200000, 0x200010⟩
private def nvBase : Val := 0x10000#64
private def nvRsp : Val := 0x20008#64
private def nvMem0 : Mem := mkCodeMem nvBase bytes1
private def nvMem1 : Mem := nvMem0.writeSize .q (addr (0x100000 + balancesOffset .minimal)) 0x2000#64
private def nvMem : Mem := nvMem1.writeSize .q (addr (0x100000 + balancesOffset .minimal + 8)) 1#64

private theorem nvFitOff : Fits (0x100000 + balancesOffset .minimal) 8 := by
  unfold Fits balancesOffset; decide

private theorem nvFitCnt : Fits (0x100000 + balancesOffset .minimal + 8) 8 := by
  unfold Fits balancesOffset; decide

private theorem nvLoad : bytesLoaded bytes1 nvBase nvMem := by
  have h0 : bytesLoaded bytes1 nvBase nvMem0 :=
    mkCodeMem_bytesLoaded nvBase bytes1 (by decide) (by decide)
  have h1 : bytesLoaded bytes1 nvBase nvMem1 := by
    apply mem_writeSize_q_preserves_loaded (by decide) nvFitOff h0
    intro p hp; unfold Within balancesOffset at hp
    change ¬(p - 0x10000#64).toNat < 23; bv_omega
  apply mem_writeSize_q_preserves_loaded (by decide) nvFitCnt h1
  intro p hp; unfold Within balancesOffset at hp
  change ¬(p - 0x10000#64).toNat < 23; bv_omega

private theorem nvBo : balancesPartOffset nvMem.read nvArgs = 0x2000 := by
  unfold balancesPartOffset nvArgs
  dsimp only
  have h1 : u64At nvMem1.read (0x100000 + balancesOffset .minimal) = 0x2000 :=
    u64At_writeSize_q_self nvMem0 (0x100000 + balancesOffset .minimal) 0x2000 (by decide) nvFitOff
  rw [← h1]
  apply u64At_eq_of_agree
  intro j hj
  change (nvMem1.writeSize .q (addr (0x100000 + balancesOffset .minimal + 8)) 1#64).read
    (addr (0x100000 + balancesOffset .minimal + j)) = nvMem1.read _
  apply writeSize_q_unchanged nvMem1 (0x100000 + balancesOffset .minimal + 8) 1#64 nvFitCnt
  unfold Within balancesOffset; bv_omega

private theorem nvBc : balancesCount nvMem.read nvArgs = 1 := by
  unfold balancesCount nvArgs
  dsimp only
  exact u64At_writeSize_q_self nvMem1 (0x100000 + balancesOffset .minimal + 8) 1 (by decide) nvFitCnt

private theorem nvZeroAt (x : Nat)
    (h1 : ∀ j < 8, ¬Within (0x100000 + balancesOffset .minimal) 8 (addr (x + j)))
    (h2 : ∀ j < 8, ¬Within (0x100000 + balancesOffset .minimal + 8) 8 (addr (x + j)))
    (h3 : ∀ j < 8, ¬(addr (x + j) - nvBase).toNat < bytes1.size) :
    u64At nvMem.read x = 0 := by
  apply readLE_zero_of_all nvMem.read
  intro j hj
  change (nvMem1.writeSize .q (addr (0x100000 + balancesOffset .minimal + 8)) 1#64).read (addr (x + j)) = 0#8
  rw [writeSize_q_unchanged nvMem1 _ _ nvFitCnt _ (h2 j hj)]
  change (nvMem0.writeSize .q (addr (0x100000 + balancesOffset .minimal)) 0x2000#64).read (addr (x + j)) = 0#8
  rw [writeSize_q_unchanged nvMem0 _ _ nvFitOff _ (h1 j hj)]
  exact mkCodeMem_read_outside nvBase bytes1 (by decide) (h3 j hj)

private theorem nvIdx : u64At nvMem.read nvArgs.index = 0 :=
  nvZeroAt 0x200000
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by change ¬(addr (0x200000 + j) - 0x10000#64).toNat < 23; bv_omega)

private theorem nvDlt : u64At nvMem.read nvArgs.delta = 0 :=
  nvZeroAt 0x200010
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by change ¬(addr (0x200010 + j) - 0x10000#64).toNat < 23; bv_omega)

private theorem nvTgt : targetBalanceAddr nvMem.read nvArgs = 0x102000 := by
  unfold targetBalanceAddr balanceAddr
  rw [nvBo, nvIdx]; rfl

private theorem nvBal0 : u64At nvMem.read (targetBalanceAddr nvMem.read nvArgs) = 0 := by
  rw [nvTgt]
  exact nvZeroAt 0x102000
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by unfold Within balancesOffset; bv_omega)
    (fun j hj => by change ¬(addr (0x102000 + j) - 0x10000#64).toNat < 23; bv_omega)

private theorem nvReturnCanonical : canonical (nvMem.readSize .q nvRsp) = true := by
  have hmem_rsp : ∀ j < 8, nvMem.read (nvRsp + BitVec.ofNat 64 j) = 0#8 := by
    intro j hj
    have hnw2 : ¬Within (0x100000 + balancesOffset .minimal + 8) 8 (nvRsp + BitVec.ofNat 64 j) := by
      unfold Within balancesOffset nvRsp
      change ¬(0x100000 + 0x1138 + 8 ≤ (0x20008#64 + BitVec.ofNat 64 j).toNat ∧ _); bv_omega
    have hnw1 : ¬Within (0x100000 + balancesOffset .minimal) 8 (nvRsp + BitVec.ofNat 64 j) := by
      unfold Within balancesOffset nvRsp
      change ¬(0x100000 + 0x1138 ≤ (0x20008#64 + BitVec.ofNat 64 j).toNat ∧ _); bv_omega
    change (nvMem1.writeSize .q (addr (0x100000 + balancesOffset .minimal + 8)) 1#64).read
      (nvRsp + BitVec.ofNat 64 j) = 0#8
    rw [writeSize_q_unchanged nvMem1 _ _ nvFitCnt _ hnw2]
    change (nvMem0.writeSize .q (addr (0x100000 + balancesOffset .minimal)) 0x2000#64).read
      (nvRsp + BitVec.ofNat 64 j) = 0#8
    rw [writeSize_q_unchanged nvMem0 _ _ nvFitOff _ hnw1]
    apply mkCodeMem_read_outside nvBase bytes1 (by decide)
    change ¬((0x20008#64 + BitVec.ofNat 64 j) - 0x10000#64).toNat < 23; bv_omega
  have hle : readLE nvMem.read 0x20008 8 = 0 := by
    apply readLE_zero_of_all nvMem.read
    intro j hj
    rw [show addr (0x20008 + j) = nvRsp + BitVec.ofNat 64 j from
      (addr_add_nat 0x20008 j (by omega)).symm]
    exact hmem_rsp j hj
  have hr0 := readSize_q_u64At nvMem nvMem.read 0x20008 (fun _ => rfl) (by unfold Fits; decide)
  have hr1 : nvMem.readSize .q nvRsp = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change (nvMem.readSize .q (addr 0x20008)).toNat = 0
    rw [hr0, show u64At nvMem.read 0x20008 = readLE nvMem.read 0x20008 8 from rfl, hle]
  rw [hr1]; decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let regs : Regs :=
    (((({} : Regs).set .rsp nvRsp).set .rdi (addr nvArgs.state)).set .rsi (addr nvArgs.index)).set
      .rdx (addr nvArgs.delta)
  let cpu : Cpu := { regs := regs, rip := nvBase, flags := {}, mem := nvMem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within (targetBalanceAddr nvMem.read nvArgs) 8 p ∨
        (p - (nvRsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - nvBase).toNat < bytes1.size }
  let e : Env :=
    { base := nvBase
      textSize := bytes1.size
      fetch := fetchAt bytes1 (instrAt .minimal) nvBase
      loaded := bytesLoaded bytes1 nvBase
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hv : ⟨none, .minimal, some .phase0, 1⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .phase0, 1⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, nvMem.read, nvArgs, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, himg⟩⟩⟩
  · refine ⟨by decide, by unfold Fits nvArgs beaconStateMinBytes; decide,
      by rw [nvBo], by rw [nvBo]; unfold beaconStateMinBytes; decide,
      by rw [nvBo, nvBc]; unfold Fits nvArgs; decide,
      by decide, by unfold Fits nvArgs; decide, by rw [nvIdx, nvBc]; decide,
      by decide, by unfold Fits nvArgs; decide,
      Or.inl (by rw [nvBo, nvBc]; unfold nvArgs; decide),
      Or.inl (by rw [nvBo, nvBc]; unfold nvArgs; decide),
      by rw [nvBal0, nvDlt]; decide⟩
  · refine
      { valid := trivial
        loaded := nvLoad
        live := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argFit := by
          intro x hx
          simp [argsList, IncreaseBalance.argsList, nvArgs] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        argValues := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, cpu, regs, argsList, IncreaseBalance.argsList, nvArgs, sysvArgRegs,
              Regs.get_set_same, Regs.get_set_ne]
        direction := rfl
        aligned := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; decide
        stackFits := by
          have h : e.cpu.regs.get .rsp = nvRsp := by
            simp [e, cpu, regs, Regs.get_set_same, Regs.get_set_ne]
          rw [h]; change 8 ≤ nvRsp.toNat + 8 ∧ nvRsp.toNat + 8 ≤ 2 ^ 64; decide
        returnCanonical := nvReturnCanonical
        stackApart := fun p hp => by
          have hp' : (p - 0x20008#64).toNat < 8 := by
            simpa [Lantern.Proofs.X86_64.Contract.stack, Lantern.Proofs.X86_64.Contract.stackLow,
              e, cpu, regs, nvRsp] using hp
          refine ⟨?_, ?_, ?_⟩
          · change ¬(p - 0x10000#64).toNat < 23
            bv_omega
          · intro hread
            rcases hread with h1 | h2 | h3 | h4
            · change Within 0x100000 (beaconStateMinBytes .minimal) p at h1
              unfold Within beaconStateMinBytes at h1; bv_omega
            · change Within (0x100000 + balancesPartOffset nvMem.read nvArgs)
                (8 * balancesCount nvMem.read nvArgs) p at h2
              rw [nvBo, nvBc] at h2
              unfold Within at h2; bv_omega
            · change Within 0x200000 8 p at h3; unfold Within at h3; bv_omega
            · change Within 0x200010 8 p at h4; unfold Within at h4; bv_omega
          · change ¬Within (targetBalanceAddr nvMem.read nvArgs) 8 p
            rw [nvTgt]; unfold Within; bv_omega
        dataApart := fun p hp => by
          change Within (targetBalanceAddr nvMem.read nvArgs) 8 p at hp
          rw [nvTgt] at hp
          change ¬(p - 0x10000#64).toNat < 23
          unfold Within at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_increase_balance
