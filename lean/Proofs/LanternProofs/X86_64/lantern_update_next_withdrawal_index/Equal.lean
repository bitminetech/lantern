import LanternReference.UpdateNextWithdrawalIndex
import LanternModels.X86_64.lantern_update_next_withdrawal_indexImage
import LanternProofs.X86_64.Contract
import LanternProofs.X86_64.Helpers
import X86.Theorems
import X86.Effects

/-!
x86-64 (`x86-64-v1`, System V AMD64 psABI 1.0) formal verification (`equal`, `publicTrace`,
`nonVacuity`) for `lantern_update_next_withdrawal_index` (`fork` object, 34 bytes,
presets `mainnet` and `minimal`, forks `capella`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.X86_64.lantern_update_next_withdrawal_index

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_update_next_withdrawal_index
open Lantern.Reference
open Lantern.Reference.UpdateNextWithdrawalIndex
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

abbrev spec := Lantern.Reference.UpdateNextWithdrawalIndex.spec

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 10

def variantBytes : Variant → ByteArray
  | ⟨none, .mainnet, some .gloas, _⟩ => bytes1
  | ⟨none, .mainnet, _, _⟩ => bytes0
  | ⟨none, .minimal, some .gloas, _⟩ => bytes3
  | ⟨none, .minimal, _, _⟩ => bytes2
  | _ => bytes0

def forkPresetBytes (p : Preset) (fk : Fork) : ByteArray :=
  match p, fk with
  | .mainnet, .gloas => bytes1
  | .mainnet, _ => bytes0
  | .minimal, .gloas => bytes3
  | .minimal, _ => bytes2

private theorem forkPresetBytes_size (p : Preset) (fk : Fork) :
    (forkPresetBytes p fk).size = 34 := by
  cases p <;> cases fk <;> decide

private theorem variantBytes_eq {v : Variant} (hv : v ∈ variants) {p : Preset} {fk : Fork}
    (hp : v.preset = p) (hfk : v.fork = some fk) :
    variantBytes v = forkPresetBytes p fk := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; cases hfk; rfl

private def i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 0x10#64 }), 4⟩
private def i4 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def i7 : Instr := ⟨.jcc .e 0x16#64, 2⟩
private def i9 : Instr := ⟨.un .dec .q (.reg .rax), 3⟩
private def i12 : Instr := ⟨.imulr .q .rax (.reg .rax) (some 0x30#64), 4⟩
private def i16 : Instr :=
  ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, index := some .rax, disp := 0x18#64 }), 5⟩
private def i21 : Instr := ⟨.un .inc .q (.reg .rax), 3⟩
private def i24 (p : Preset) (fk : Fork) : Instr :=
  ⟨.mov .q (.mem { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalIndexOffset p fk) })
    (.reg .rax), 7⟩
private def i31 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
private def i33 : Instr := ⟨.ret, 1⟩

def instrAt (p : Preset) (fk : Fork) : Nat → Option Instr
  | 0  => some i0
  | 4  => some i4
  | 7  => some i7
  | 9  => some i9
  | 12 => some i12
  | 16 => some i16
  | 21 => some i21
  | 24 => some (i24 p fk)
  | 31 => some i31
  | 33 => some i33
  | _  => none

def HasImage (e : Env) (v : Variant) : Prop :=
  let bs := variantBytes v
  e.textSize = bs.size ∧
  e.fetch = fetchAt bs (instrAt v.preset (v.fork.getD .capella)) e.base ∧
  e.loaded = bytesLoaded bs e.base ∧
  e.entryOffset = 0 ∧
  e.valid = True

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) (fk : Fork) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ v.fork = some fk ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.X86_64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset a.fork }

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

private theorem imulPair_q_small (k : Nat) (hk : k < 16) :
    (Value.imulPair .q (BitVec.ofNat 64 k) 0x30#64).1 = BitVec.ofNat 64 (k * 48) := by
  rcases (by omega :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
    k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem offset_fits (p : Preset) (fk : Fork) :
    nextWithdrawalIndexOffset p fk + 8 ≤ beaconStateMinBytes p fk := by
  unfold beaconStateMinBytes; omega

private theorem fits_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) :
    Fits (a.withdrawals + 16) 8 := by
  unfold Fits at hfit ⊢; unfold withdrawalsBytes at hfit; omega

private theorem fits_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) :
    Fits (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) 8 := by
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem fits_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork)) :
    Fits (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 := by
  unfold Fits at hfit ⊢
  have := offset_fits a.preset a.fork
  omega

private theorem within_state_slot (a : Args) (hfit : Fits a.state (beaconStateMinBytes a.preset a.fork))
    (j : Nat) (hj : j < 8) :
    Within a.state (beaconStateMinBytes a.preset a.fork)
      (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j) := by
  have hfit' := fits_state_slot a hfit
  have hadd : addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) + BitVec.ofNat 64 j =
      addr (a.state + nextWithdrawalIndexOffset a.preset a.fork + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.state + nextWithdrawalIndexOffset a.preset a.fork + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have := offset_fits a.preset a.fork
  omega

private theorem within_count (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals)) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 16) + BitVec.ofNat 64 j) := by
  have hfit' := fits_count a m hfit
  have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 16 + j < 2 ^ 64 := by unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  unfold withdrawalsBytes; omega

private theorem within_last_index (a : Args) (m : Lantern.Reference.Memory)
    (hfit : Fits a.withdrawals (withdrawalsBytes m a.withdrawals))
    (hpos : 0 < listCount m a.withdrawals) (j : Nat) (hj : j < 8) :
    Within a.withdrawals (withdrawalsBytes m a.withdrawals)
      (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
        BitVec.ofNat 64 j) := by
  have hfit' := fits_last_index a m hfit hpos
  have hadd : addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
      BitVec.ofNat 64 j =
      addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + j) :=
    addr_add_nat _ j (by unfold Fits at hfit'; omega)
  rw [hadd]
  have hlt : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride + j < 2 ^ 64 := by
    unfold Fits at hfit'; omega
  simp only [Within, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  simp only [Fits, withdrawalsBytes, withdrawalStride] at hfit hfit' ⊢
  have hmul : (listCount m a.withdrawals - 1) * 48 + 48 = listCount m a.withdrawals * 48 := by
    have h1 : (listCount m a.withdrawals - 1) + 1 = listCount m a.withdrawals := by omega
    calc (listCount m a.withdrawals - 1) * 48 + 48
        = ((listCount m a.withdrawals - 1) + 1) * 48 := by rw [Nat.add_mul, Nat.one_mul]
      _ = listCount m a.withdrawals * 48 := by rw [h1]
  omega

private theorem maxWithdrawals_le_16 (p : Preset) : maxWithdrawalsPerPayload p ≤ 16 := by
  cases p <;> decide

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

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.readable m a) (spec.writable m a) e m)
    (hbound : e.bound = spec.stackBound .x86_64 m a)
    (hvMatch : VariantMatch e a.preset a.fork) :
    ∃ f trace, Run e.fetch e.cpu trace f ∧ closes 0 trace = true ∧
      spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) ∧
      Returned e f ∧
      (project e f trace).reads =
        (if listCount m a.withdrawals = 0 then
          ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e)
         else
          (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
           ((List.range 8).map fun j =>
             addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
               BitVec.ofNat 64 j)).filter (pubFilter e)) ∧
      (project e f trace).writes =
        (if listCount m a.withdrawals = 0 then []
         else
          ((List.range 8).map fun j =>
            addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
              BitVec.ofNat 64 j).filter (pubFilter e)) ∧
      (project e f trace).calls = [] ∧
      (project e f trace).effects = [] ∧
      (project e f trace).steps = (if listCount m a.withdrawals = 0 then 5 else 10) := by
  obtain ⟨_, _hSal, hSfit, _hWal, hWmax, hWfit, _hApart, hNoOv⟩ := hent
  obtain ⟨v, hv, hpv, hfkv, htext, hfetch, hload, hentry, _hval⟩ := hvMatch
  have hbs : variantBytes v = forkPresetBytes a.preset a.fork := variantBytes_eq hv hpv hfkv
  have hinstr : instrAt v.preset (v.fork.getD .capella) = instrAt a.preset a.fork := by
    rw [hpv, hfkv]; rfl
  rw [hbs] at htext hfetch hload
  rw [hinstr] at hfetch
  have hsz : (forkPresetBytes a.preset a.fork).size = 34 := forkPresetBytes_size a.preset a.fork
  have hload0 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base e.cpu.mem := by
    rw [← hload]; exact hadm.loaded
  have hrip0 : e.cpu.rip = e.base + BitVec.ofNat 64 0 := by rw [hadm.pc, hentry]
  have harg0 : e.cpu.regs.get .rdi = addr a.state := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 0 (by simp [argsList])
  have harg1 : e.cpu.regs.get .rsi = addr a.withdrawals := by
    simpa [argsList, sysvArgRegs, addr] using hadm.argValues 1 (by simp [argsList])
  have hBndEq : e.bound = 8 := by rw [hbound]; rfl
  let s0 := e.cpu
  have hLive0 : Live s0 := hadm.live
  have hf0 : e.fetch s0 = some i0 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s0 0 i0 hload0 hrip0 rfl (by rw [hsz]; decide)
  let cntVal := BitVec.ofNat 64 (listCount m a.withdrawals)
  have hcnt_read : s0.mem.readSize .q (addr (a.withdrawals + 16)) = cntVal :=
    readSize_q_eq_ofNat_u64At s0.mem m (a.withdrawals + 16) hadm.memory (fits_count a m hWfit)
  -- Step 0: mov 0x10(%rsi), %rax
  obtain ⟨s1, hs1_raw⟩ : ∃ s1, s1 = X86.step i0 s0 := ⟨_, rfl⟩
  have hEa0 : Ea.addr { base := some .rsi, disp := 0x10#64 } s0 (s0.rip + BitVec.ofNat 64 4) =
      addr (a.withdrawals + 16) := by
    simp only [Ea.addr, Ea.offset]
    dsimp only [s0]
    rw [harg1, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
    exact addr_add_nat a.withdrawals 16 (by have := fits_count a m hWfit; unfold Fits at this; omega)
  have hs1 : s1 = { s0 with
      regs := s0.regs.set .rax cntVal
      rip := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1_raw]; dsimp only [i0]
    rw [step_mov_reg_mem .q .rax _ hLive0 rfl]
    have hRip1 : s0.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 4 := by
      rw [hrip0, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hEa0, hcnt_read, hRip1]
    simp [Value.writeView]
  have hLive1 : Live s1 := by change s1.ms = none; rw [hs1]; exact hLive0
  have hLoad1 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s1.mem := by
    rw [hs1]; exact hload0
  -- Step 1: test %rax, %rax
  have hf4 : e.fetch s1 = some i4 := by
    rw [hfetch]
    exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
      e.base s1 4 i4 hLoad1 (by rw [hs1]) rfl (by rw [hsz]; decide)
  obtain ⟨s2, hs2_raw⟩ : ∃ s2, s2 = X86.step i4 s1 := ⟨_, rfl⟩
  have hRax1 : s1.regs.get .rax = cntVal := by
    rw [hs1]; exact regs_set_same s0.regs .rax cntVal
  have hs2 : s2 = { s1 with
      flags := Flags.logic .q cntVal (s1.oracle.bits s1.oracle.cursor) s1.flags
      oracle := { s1.oracle with cursor := s1.oracle.cursor + 1 }
      rip := e.base + BitVec.ofNat 64 7 } := by
    rw [hs2_raw]; dsimp only [i4]
    rw [step_test_reg_reg .q .rax .rax hLive1]
    have hRip2 : s1.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 7 := by
      rw [hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
    simp [Cpu.getReg, Value.trunc_q, hRax1, BitVec.and_self, hRip2]
  have hLive2 : Live s2 := by change s2.ms = none; rw [hs2]; exact hLive1
  have hLoad2 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s2.mem := by
    rw [hs2]; exact hLoad1
  have hzf2 : s2.flags.zf = decide (listCount m a.withdrawals = 0) := by
    rw [hs2]
    change Value.isZero .q cntVal = decide (listCount m a.withdrawals = 0)
    have hltCnt : listCount m a.withdrawals < 2 ^ 64 := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _
    simp only [Value.isZero, Value.trunc_q, cntVal]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt] using ht
    · intro h; rw [h]; rfl
  have hacc0 : accessOf i0 s0 = [⟨false, addr (a.withdrawals + 16), 8⟩] := by
    simp only [accessOf, dataAccesses, i0, operandAccess, hEa0, List.append_nil]; rfl
  have hacc1 : accessOf i4 s1 = [] := by
    simp [accessOf, dataAccesses, i4, operandAccess]
  -- Branch on listCount m a.withdrawals = 0
  by_cases hZero : listCount m a.withdrawals = 0
  · -- Branch 1: count = 0 -> jz taken to offset 31
    have hzf2_true : s2.flags.zf = true := by rw [hzf2, hZero]; rfl
    have hf7 : e.fetch s2 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s2 7 i7 hLoad2 (by rw [hs2, hs1]) rfl (by rw [hsz]; decide)
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hCan31 : canonical (s2.rip + BitVec.ofNat 64 2 + 0x16#64) = true := by
      rw [hs2, hs1, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bytesLoaded_canonical_at hload0 31 (by rw [hsz]; decide)
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 31 } := by
      rw [hs3_raw]; dsimp only [i7]
      rw [step_jcc .e 0x16#64 hLive2 (fun _ => hCan31)]
      have hcc : Cc.e.eval s2.flags = true := by simp [Cc.eval, hzf2_true]
      have hRip3 : s2.rip + BitVec.ofNat 64 2 + 0x16#64 = e.base + BitVec.ofNat 64 31 := by
        rw [hs2, hs1, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      simp [hcc, hRip3]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hLoad3 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by
      rw [hs3]; exact hLoad2
    -- Step 3: xor %eax, %eax at 31
    have hf31 : e.fetch s3 = some i31 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s3 31 i31 hLoad3 (by rw [hs3]) rfl (by rw [hsz]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i31 s3 := ⟨_, rfl⟩
    have hs4 : s4 = { s3 with
        regs := s3.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s3.oracle.bits s3.oracle.cursor) s3.flags
        oracle := { s3.oracle with cursor := s3.oracle.cursor + 1 }
        rip := e.base + BitVec.ofNat 64 33 } := by
      rw [hs4_raw]; dsimp only [i31]
      rw [step_xor_reg_reg .d .rax .rax hLive3]
      have hRip4 : s3.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 33 := by
        rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [Cpu.getReg, Value.trunc, BitVec.xor_self, Value.writeView, hRip4]
    have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
    have hLoad4 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
      rw [hs4]; exact hLoad3
    have hMem4 : s4.mem = s0.mem := by rw [hs4, hs3, hs2, hs1]
    have hRsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs4, regs_set_ne _ .rax .rsp (by decide), hs3, hs2, hs1,
        regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
    -- Step 4: ret at 33
    have hf33 : e.fetch s4 = some i33 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s4 33 i33 hLoad4 (by rw [hs4]) rfl (by rw [hsz]; decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i33 s4 := ⟨_, rfl⟩
    have hs5 : s5 = { s4.setReg .q .rsp (s4.regs.get .rsp + 8) with
        rip := s4.mem.readSize .q (s4.regs.get .rsp) } := by
      rw [hs5_raw]; dsimp only [i33]
      exact step_ret_taken hLive4 (by
        change canonical (s4.mem.readSize .q (s4.regs.get .rsp)) = true
        rw [hMem4, hRsp4]
        exact hadm.returnCanonical)
    let tr : List (Val × Instr) :=
      [(s0.rip, i0), (s1.rip, i4), (s2.rip, i7), (s3.rip, i31), (s4.rip, i33)]
    have hrun : Run e.fetch e.cpu tr s5 := by
      refine .step hLive0 hf0 ?_
      rw [← hs1_raw]; refine .step hLive1 hf4 ?_
      rw [← hs2_raw]; refine .step hLive2 hf7 ?_
      rw [← hs3_raw]; refine .step hLive3 hf31 ?_
      rw [← hs4_raw]; refine .step hLive4 hf33 ?_
      rw [← hs5_raw]; exact .nil s5
    have hcl : closes 0 tr = true := by
      simp [tr, closes, i0, i4, i7, i31, i33, isReturn, isCall]
    let obs := observe e.cpu (tr.map Prod.snd)
    have hobs_eq : obs = [(s0, i0), (s1, i4), (s2, i7), (s3, i31), (s4, i33)] := by
      simp only [obs, tr, List.map, observe]
      rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw]
    have hacc2 : accessOf i7 s2 = [] := by simp [accessOf, dataAccesses, i7]
    have hacc3 : accessOf i31 s3 = [] := by simp [accessOf, dataAccesses, i31, operandAccess]
    have hret_f := ret_accesses_filtered e s4 i33 rfl (by rw [hBndEq]; decide)
      (by rw [hBndEq]; decide) hRsp4
    have hreads_eq : (project e s5 tr).reads =
        ((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e false obs = _
      rw [hobs_eq]
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc1, hacc2, hacc3]
      have hf0' : ([⟨false, addr (a.withdrawals + 16), 8⟩] : List DataAccess).filter (·.write == false) =
          [⟨false, addr (a.withdrawals + 16), 8⟩] := by simp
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
      have hf0' : ([⟨false, addr (a.withdrawals + 16), 8⟩] : List DataAccess).filter (·.write == true) = [] := by simp
      rw [List.filter_append, List.filter_append, List.filter_append, List.filter_append, hf0']
      simp only [List.filter_nil, List.nil_append]
      exact hret_f.2
    have hcalls_eq : (project e s5 tr).calls = [] := by
      change calls e obs = []
      rw [hobs_eq]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs1, regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
    have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hrsp1]
    have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hrsp2]
    have hMem5 : s5.mem = s0.mem := by rw [hs5, Cpu.setReg_mem, hMem4]
    have hsp0 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8 := by bv_omega
    have hRax5 : s5.regs.get .rax = 0#64 := by
      rw [hs5, Cpu.setReg, regs_set_ne _ .rsp .rax (by decide), hs4, regs_set_same]
    refine ⟨s5, tr, hrun, hcl, ?_, ?_, ?_, ?_, hcalls_eq, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [project, hRax5]; rfl, ?_, ?_⟩
        · refine ⟨u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork),
            expectedNextWithdrawalIndex_zero hZero,
            Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m _, ?_⟩
          change u64At s5.mem.read (a.state + nextWithdrawalIndexOffset a.preset a.fork) =
            u64At m (a.state + nextWithdrawalIndexOffset a.preset a.fork)
          rw [hMem5]
          exact u64At_eq_of_agree s0.mem.read m _ (fun j _ => hadm.memory _)
        · intro i _ _
          change s5.mem.read (addr (a.state + i)) = m (addr (a.state + i))
          rw [hMem5, hadm.memory]
      · intro p hp; rw [hwrites_eq] at hp; cases hp
      · intro p hp
        rw [hreads_eq] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_count a m hWfit j hj)
      · intro p _ _ _
        change s5.mem.read p = m p
        rw [hMem5, hadm.memory]
      · intro hst _; exact absurd (by simp [hRax5] : (s5.regs.get .rax).toNat = 0) hst
      · intro _; rfl
      · intro c hc; rw [hcalls_eq] at hc; cases hc
      · change stackUse e obs ≤ 8
        rw [hobs_eq]
        exact stackUse_le_of_all e _ 8 (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl
          · exact hsp0
          · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hrsp1]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hrsp2]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hrsp3]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hRsp4]; exact hsp0)
      · change tr.length ≤ stepBound m a; simp [tr, stepBound]
      · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs5, hMem4, hRsp4]
      · rw [hs5, Cpu.setReg, regs_set_same, hRsp4]; simp [Value.writeView]; rfl
      · intro g hg
        have hne : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs5, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm, hs4,
          regs_set_ne _ .rax g hne.symm, hs3, hs2, hs1, regs_set_ne s0.regs .rax g hne.symm cntVal]
      · rw [hs5, Cpu.setReg, hs4]
        change (Flags.logic .d 0#64 (s3.oracle.bits s3.oracle.cursor) s3.flags).df = false
        rw [hs3, hs2, hs1]; exact hadm.direction
    · simp [hZero, hreads_eq]
    · simp [hZero, hwrites_eq]
    · simp [hZero, project, tr]
  · -- Branch 2: 0 < listCount m a.withdrawals -> jz not taken, full update
    have hPos : 0 < listCount m a.withdrawals := Nat.pos_of_ne_zero hZero
    have hzf2_false : s2.flags.zf = false := by rw [hzf2]; exact decide_eq_false hZero
    -- Step 2: jcc .e 0x16#64 (not taken -> offset 9)
    have hf7 : e.fetch s2 = some i7 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s2 7 i7 hLoad2 (by rw [hs2, hs1]) rfl (by rw [hsz]; decide)
    obtain ⟨s3, hs3_raw⟩ : ∃ s3, s3 = X86.step i7 s2 := ⟨_, rfl⟩
    have hs3 : s3 = { s2 with rip := e.base + BitVec.ofNat 64 9 } := by
      rw [hs3_raw]; dsimp only [i7]
      rw [step_jcc .e 0x16#64 hLive2 (fun hc => by
        have : Cc.e.eval s2.flags = false := by simp [Cc.eval, hzf2_false]
        rw [this] at hc; cases hc)]
      have hcc : Cc.e.eval s2.flags = false := by simp [Cc.eval, hzf2_false]
      have hRip3 : s2.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 9 := by
        rw [hs2, hs1, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [hcc, hRip3]
    have hLive3 : Live s3 := by change s3.ms = none; rw [hs3]; exact hLive2
    have hLoad3 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s3.mem := by
      rw [hs3]; exact hLoad2
    -- Step 3: dec %rax at 9
    have hf9 : e.fetch s3 = some i9 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s3 9 i9 hLoad3 (by rw [hs3]) rfl (by rw [hsz]; decide)
    obtain ⟨s4, hs4_raw⟩ : ∃ s4, s4 = X86.step i9 s3 := ⟨_, rfl⟩
    have hRax3 : s3.regs.get .rax = cntVal := by rw [hs3, hs2, hRax1]
    have hdec_val : Flags.subResult .q cntVal 1#64 = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      simp only [Flags.subResult, Value.trunc_q, cntVal]
      have hltCnt : listCount m a.withdrawals < 2 ^ 64 :=
        Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m (a.withdrawals + 16)
      have hcnt1 : listCount m a.withdrawals - 1 < 2 ^ 64 := by omega
      have hA : (BitVec.ofNat 64 (listCount m a.withdrawals)).toNat = listCount m a.withdrawals := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltCnt]
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofNat 64 (listCount m a.withdrawals) - 1#64).toNat = _
      rw [BitVec.toNat_sub, hA, show (1#64 : BitVec 64).toNat = 1 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcnt1]
      omega
    have hs4 : s4 = { s3 with
        regs := s3.regs.set .rax (BitVec.ofNat 64 (listCount m a.withdrawals - 1))
        flags := Flags.dec .q cntVal s3.flags
        rip := e.base + BitVec.ofNat 64 12 } := by
      rw [hs4_raw]; dsimp only [i9]
      rw [step_dec_reg .q .rax hLive3]
      have hRip4 : s3.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 12 := by
        rw [hs3, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [Cpu.getReg, Value.trunc_q, hRax3, Value.writeView, hRip4]; rw [hdec_val]
    have hLive4 : Live s4 := by change s4.ms = none; rw [hs4]; exact hLive3
    have hLoad4 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s4.mem := by
      rw [hs4]; exact hLoad3
    -- Step 4: imul $0x30, %rax, %rax at 12
    have hf12 : e.fetch s4 = some i12 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s4 12 i12 hLoad4 (by rw [hs4]) rfl (by rw [hsz]; decide)
    obtain ⟨s5, hs5_raw⟩ : ∃ s5, s5 = X86.step i12 s4 := ⟨_, rfl⟩
    have hRax4 : s4.regs.get .rax = BitVec.ofNat 64 (listCount m a.withdrawals - 1) := by
      rw [hs4]; exact regs_set_same _ .rax _
    have hlt16 : listCount m a.withdrawals - 1 < 16 := by
      have := maxWithdrawals_le_16 a.preset; omega
    have hs5 : s5 = { s4 with
        regs := s4.regs.set .rax (BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride))
        flags := Flags.mulFlags (Value.imulOverflow .q (BitVec.ofNat 64 (listCount m a.withdrawals - 1)) 0x30#64)
          (s4.oracle.bits s4.oracle.cursor) (s4.oracle.bits (s4.oracle.cursor + 1))
          (s4.oracle.bits (s4.oracle.cursor + 2)) (s4.oracle.bits (s4.oracle.cursor + 3)) s4.flags
        oracle := { s4.oracle with cursor := s4.oracle.cursor + 4 }
        rip := e.base + BitVec.ofNat 64 16 } := by
      rw [hs5_raw]; dsimp only [i12]
      rw [step_imulr .q .rax (.reg .rax) (some 0x30#64) hLive4 rfl rfl]
      have hRip5 : s4.rip + BitVec.ofNat 64 4 = e.base + BitVec.ofNat 64 16 := by
        rw [hs4, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp only [Cpu.readOperand, Cpu.getReg, Value.trunc_q, hRax4,
        Bool.false_eq_true, ↓reduceIte, imulPair_q_small _ hlt16,
        Value.writeView, hRip5, withdrawalStride]
    have hLive5 : Live s5 := by change s5.ms = none; rw [hs5]; exact hLive4
    have hLoad5 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s5.mem := by
      rw [hs5]; exact hLoad4
    -- Step 5: mov 0x18(%rsi, %rax, 1), %rax at 16
    have hf16 : e.fetch s5 = some i16 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s5 16 i16 hLoad5 (by rw [hs5]) rfl (by rw [hsz]; decide)
    obtain ⟨s6, hs6_raw⟩ : ∃ s6, s6 = X86.step i16 s5 := ⟨_, rfl⟩
    have hRsi5 : s5.regs.get .rsi = addr a.withdrawals := by
      rw [hs5, regs_set_ne _ .rax .rsi (by decide), hs4, regs_set_ne _ .rax .rsi (by decide),
        hs3, hs2, hs1, regs_set_ne s0.regs .rax .rsi (by decide)]
      exact harg1
    have hRax5 : s5.regs.get .rax =
        BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride) := by
      rw [hs5]; exact regs_set_same _ .rax _
    have hEa16 : Ea.addr { base := some .rsi, index := some .rax, disp := 0x18#64 } s5
        (s5.rip + BitVec.ofNat 64 5) =
        addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) := by
      simp only [Ea.addr, Ea.offset]
      rw [hRsi5, hRax5]
      change addr a.withdrawals + BitVec.ofNat 64 ((listCount m a.withdrawals - 1) * withdrawalStride) *
        Scale.toVal .s1 + 0x18#64 = _
      rw [show Scale.toVal .s1 = 1#64 from rfl, BitVec.mul_one]
      have hfitL := fits_last_index a m hWfit hPos
      unfold Fits at hfitL
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
      have ha64 : a.withdrawals < 2 ^ 64 := by omega
      have hb64 : (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64 := by omega
      have hsum : a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt ha64, Nat.mod_eq_of_lt hb64,
        Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride < 2 ^ 64),
        Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : a.withdrawals + (listCount m a.withdrawals - 1) * withdrawalStride + 24 < 2 ^ 64),
        Nat.mod_eq_of_lt hsum]
      omega
    have hMem5' : s5.mem = s0.mem := by rw [hs5, hs4, hs3, hs2, hs1]
    let lastIdxNat := u64At m (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)
    let lastIdx := BitVec.ofNat 64 lastIdxNat
    have hlast_read : s5.mem.readSize .q
        (addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)) = lastIdx := by
      rw [hMem5']
      exact readSize_q_eq_ofNat_u64At s0.mem m _ hadm.memory (fits_last_index a m hWfit hPos)
    have hs6 : s6 = { s5 with
        regs := s5.regs.set .rax lastIdx
        rip := e.base + BitVec.ofNat 64 21 } := by
      rw [hs6_raw]; dsimp only [i16]
      rw [step_mov_reg_mem .q .rax _ hLive5 rfl]
      have hRip6 : s5.rip + BitVec.ofNat 64 5 = e.base + BitVec.ofNat 64 21 := by
        rw [hs5, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa16, hlast_read, hRip6]
      simp [Value.writeView]
    have hLive6 : Live s6 := by change s6.ms = none; rw [hs6]; exact hLive5
    have hLoad6 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s6.mem := by
      rw [hs6]; exact hLoad5
    -- Step 6: inc %rax at 21
    have hf21 : e.fetch s6 = some i21 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s6 21 i21 hLoad6 (by rw [hs6]) rfl (by rw [hsz]; decide)
    obtain ⟨s7, hs7_raw⟩ : ∃ s7, s7 = X86.step i21 s6 := ⟨_, rfl⟩
    have hRax6 : s6.regs.get .rax = lastIdx := by rw [hs6]; exact regs_set_same _ .rax _
    have hNoOvPos : lastIdxNat + 1 < 2 ^ 64 := hNoOv hPos
    have hinc_val : Flags.addResult .q lastIdx 1#64 = BitVec.ofNat 64 (lastIdxNat + 1) := by
      simp only [Flags.addResult, Value.trunc_q, lastIdx]
      have hltLast := Lantern.Proofs.X86_64.Helpers.Mem.u64At_lt m
        (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hltLast, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
        Nat.mod_eq_of_lt hNoOvPos]
    let nextIdx := BitVec.ofNat 64 (lastIdxNat + 1)
    have hs7 : s7 = { s6 with
        regs := s6.regs.set .rax nextIdx
        flags := Flags.inc .q lastIdx s6.flags
        rip := e.base + BitVec.ofNat 64 24 } := by
      rw [hs7_raw]; dsimp only [i21]
      rw [step_inc_reg .q .rax hLive6]
      have hRip7 : s6.rip + BitVec.ofNat 64 3 = e.base + BitVec.ofNat 64 24 := by
        rw [hs6, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [Cpu.getReg, Value.trunc_q, hRax6, Value.writeView, hRip7, nextIdx]; rw [hinc_val]
    have hLive7 : Live s7 := by change s7.ms = none; rw [hs7]; exact hLive6
    have hLoad7 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s7.mem := by
      rw [hs7]; exact hLoad6
    -- Step 7: mov %rax, off(%rdi) at 24
    have hf24 : e.fetch s7 = some (i24 a.preset a.fork) := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s7 24 (i24 a.preset a.fork) hLoad7 (by rw [hs7]) rfl (by rw [hsz]; dsimp [i24]; decide)
    obtain ⟨s8, hs8_raw⟩ : ∃ s8, s8 = X86.step (i24 a.preset a.fork) s7 := ⟨_, rfl⟩
    have hRdi7 : s7.regs.get .rdi = addr a.state := by
      rw [hs7, regs_set_ne _ .rax .rdi (by decide), hs6, regs_set_ne _ .rax .rdi (by decide),
        hs5, regs_set_ne _ .rax .rdi (by decide), hs4, regs_set_ne _ .rax .rdi (by decide),
        hs3, hs2, hs1, regs_set_ne s0.regs .rax .rdi (by decide)]
      exact harg0
    have hRax7 : s7.regs.get .rax = nextIdx := by rw [hs7]; exact regs_set_same _ .rax _
    have hEa24 : Ea.addr { base := some .rdi, disp := BitVec.ofNat 64 (nextWithdrawalIndexOffset a.preset a.fork) }
        s7 (s7.rip + BitVec.ofNat 64 7) =
        addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) := by
      simp only [Ea.addr, Ea.offset]
      rw [hRdi7, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
      exact addr_add_nat a.state (nextWithdrawalIndexOffset a.preset a.fork)
        (by have := fits_state_slot a hSfit; unfold Fits at this; omega)
    have hMem7 : s7.mem = s0.mem := by rw [hs7, hs6, hMem5']
    have hs8 : s8 = { s7 with
        mem := s0.mem.writeSize .q (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx
        rip := e.base + BitVec.ofNat 64 31 } := by
      rw [hs8_raw]; dsimp only [i24]
      rw [step_mov_mem_reg .q _ .rax hLive7 rfl]
      have hRip8 : s7.rip + BitVec.ofNat 64 7 = e.base + BitVec.ofNat 64 31 := by
        rw [hs7, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hEa24, hRip8, getReg_q, hRax7, hMem7]
    have hLive8 : Live s8 := by change s8.ms = none; rw [hs8]; exact hLive7
    have hLoad8 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s8.mem := by
      refine ⟨hload0.1, fun k => ⟨(hload0.2 k).1, ?_⟩⟩
      rw [hs8]
      have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8
          (e.base + BitVec.ofNat 64 k.val) := by
        intro hw
        apply hadm.dataApart (e.base + BitVec.ofNat 64 k.val)
        · show Within a.state (beaconStateMinBytes a.preset a.fork) (e.base + BitVec.ofNat 64 k.val)
          unfold Within at hw ⊢
          have := offset_fits a.preset a.fork
          omega
        · show (e.base + BitVec.ofNat 64 k.val - e.base).toNat < e.textSize
          have hk34 : k.val < 34 := by rw [← hsz]; exact k.isLt
          rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), htext]
          exact k.isLt
      rw [writeSize_q_unchanged s0.mem _ nextIdx (fits_state_slot a hSfit) _ hnotW]
      exact (hload0.2 k).2
    -- Step 8: xor %eax, %eax at 31
    have hf31 : e.fetch s8 = some i31 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s8 31 i31 hLoad8 (by rw [hs8]) rfl (by rw [hsz]; decide)
    obtain ⟨s9, hs9_raw⟩ : ∃ s9, s9 = X86.step i31 s8 := ⟨_, rfl⟩
    have hs9 : s9 = { s8 with
        regs := s8.regs.set .rax 0#64
        flags := Flags.logic .d 0#64 (s8.oracle.bits s8.oracle.cursor) s8.flags
        oracle := { s8.oracle with cursor := s8.oracle.cursor + 1 }
        rip := e.base + BitVec.ofNat 64 33 } := by
      rw [hs9_raw]; dsimp only [i31]
      rw [step_xor_reg_reg .d .rax .rax hLive8]
      have hRip9 : s8.rip + BitVec.ofNat 64 2 = e.base + BitVec.ofNat 64 33 := by
        rw [hs8, BitVec.add_assoc, ← BitVec.ofNat_add]
      simp [Cpu.getReg, Value.trunc, BitVec.xor_self, Value.writeView, hRip9]
    have hLive9 : Live s9 := by change s9.ms = none; rw [hs9]; exact hLive8
    have hLoad9 : bytesLoaded (forkPresetBytes a.preset a.fork) e.base s9.mem := by
      rw [hs9]; exact hLoad8
    have hRsp9 : s9.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs9, regs_set_ne _ .rax .rsp (by decide), hs8, hs7,
        regs_set_ne _ .rax .rsp (by decide), hs6, regs_set_ne _ .rax .rsp (by decide),
        hs5, regs_set_ne _ .rax .rsp (by decide), hs4, regs_set_ne _ .rax .rsp (by decide),
        hs3, hs2, hs1, regs_set_ne s0.regs .rax .rsp (by decide)]
    have hMem9 : s9.mem = s0.mem.writeSize .q (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx := by
      rw [hs9, hs8]
    have hRetSlot : s9.mem.readSize .q (s9.regs.get .rsp) = s0.mem.readSize .q (s0.regs.get .rsp) := by
      rw [hMem9, hRsp9]
      apply readSize_eq_of_agree
      intro j hj
      have hStk : Lantern.Proofs.X86_64.Contract.stack e (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
        show (s0.regs.get .rsp + BitVec.ofNat 64 j - (s0.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound)).toNat < e.bound
        rw [hBndEq]
        have hsub : (s0.regs.get .rsp + BitVec.ofNat 64 j - (s0.regs.get .rsp + 8 - BitVec.ofNat 64 8)) =
            BitVec.ofNat 64 j := by apply BitVec.eq_of_toNat_eq; bv_omega
        rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact hj
      have hNotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8
          (s0.regs.get .rsp + BitVec.ofNat 64 j) := by
        intro hw
        apply (hadm.stackApart _ hStk).2.2
        show Within a.state (beaconStateMinBytes a.preset a.fork) (s0.regs.get .rsp + BitVec.ofNat 64 j)
        unfold Within at hw ⊢
        have := offset_fits a.preset a.fork
        omega
      exact writeSize_q_unchanged s0.mem _ nextIdx (fits_state_slot a hSfit) _ hNotW
    -- Step 9: ret at 33
    have hf33 : e.fetch s9 = some i33 := by
      rw [hfetch]
      exact fetchAt_of_loaded (forkPresetBytes a.preset a.fork) (instrAt a.preset a.fork)
        e.base s9 33 i33 hLoad9 (by rw [hs9]) rfl (by rw [hsz]; decide)
    obtain ⟨s10, hs10_raw⟩ : ∃ s10, s10 = X86.step i33 s9 := ⟨_, rfl⟩
    have hs10 : s10 = { s9.setReg .q .rsp (s9.regs.get .rsp + 8) with
        rip := s9.mem.readSize .q (s9.regs.get .rsp) } := by
      rw [hs10_raw]; dsimp only [i33]
      exact step_ret_taken hLive9 (by
        change canonical (s9.mem.readSize .q (s9.regs.get .rsp)) = true
        rw [hRetSlot]; exact hadm.returnCanonical)
    let tr : List (Val × Instr) :=
      [(s0.rip, i0), (s1.rip, i4), (s2.rip, i7), (s3.rip, i9), (s4.rip, i12),
       (s5.rip, i16), (s6.rip, i21), (s7.rip, i24 a.preset a.fork), (s8.rip, i31), (s9.rip, i33)]
    have hrun : Run e.fetch e.cpu tr s10 := by
      refine .step hLive0 hf0 ?_
      rw [← hs1_raw]; refine .step hLive1 hf4 ?_
      rw [← hs2_raw]; refine .step hLive2 hf7 ?_
      rw [← hs3_raw]; refine .step hLive3 hf9 ?_
      rw [← hs4_raw]; refine .step hLive4 hf12 ?_
      rw [← hs5_raw]; refine .step hLive5 hf16 ?_
      rw [← hs6_raw]; refine .step hLive6 hf21 ?_
      rw [← hs7_raw]; refine .step hLive7 hf24 ?_
      rw [← hs8_raw]; refine .step hLive8 hf31 ?_
      rw [← hs9_raw]; refine .step hLive9 hf33 ?_
      rw [← hs10_raw]; exact .nil s10
    have hcl : closes 0 tr = true := by
      simp [tr, closes, i0, i4, i7, i9, i12, i16, i21, i24, i31, i33, isReturn, isCall]
    let obs := observe e.cpu (tr.map Prod.snd)
    have hobs_eq : obs = [(s0, i0), (s1, i4), (s2, i7), (s3, i9), (s4, i12),
        (s5, i16), (s6, i21), (s7, i24 a.preset a.fork), (s8, i31), (s9, i33)] := by
      simp only [obs, tr, List.map, observe]
      rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw,
        ← hs6_raw, ← hs7_raw, ← hs8_raw, ← hs9_raw]
    have hacc2 : accessOf i7 s2 = [] := by simp [accessOf, dataAccesses, i7]
    have hacc3 : accessOf i9 s3 = [] := by simp [accessOf, dataAccesses, i9, operandAccess]
    have hacc4 : accessOf i12 s4 = [] := by simp [accessOf, dataAccesses, i12, operandAccess]
    have hacc5 : accessOf i16 s5 =
        [⟨false, addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride), 8⟩] := by
      simp only [accessOf, dataAccesses, i16, operandAccess, hEa16, List.append_nil]; rfl
    have hacc6 : accessOf i21 s6 = [] := by simp [accessOf, dataAccesses, i21, operandAccess]
    have hacc7 : accessOf (i24 a.preset a.fork) s7 =
        [⟨true, addr (a.state + nextWithdrawalIndexOffset a.preset a.fork), 8⟩] := by
      simp only [accessOf, dataAccesses, i24, operandAccess, List.nil_append]; rw [hEa24]; rfl
    have hacc8 : accessOf i31 s8 = [] := by simp [accessOf, dataAccesses, i31, operandAccess]
    have hret_f := ret_accesses_filtered e s9 i33 rfl (by rw [hBndEq]; decide)
      (by rw [hBndEq]; decide) hRsp9
    have hreads_eq : (project e s10 tr).reads =
        (((List.range 8).map fun j => addr (a.withdrawals + 16) + BitVec.ofNat 64 j) ++
         ((List.range 8).map fun j =>
           addr (a.withdrawals + 24 + (listCount m a.withdrawals - 1) * withdrawalStride) +
             BitVec.ofNat 64 j)).filter (pubFilter e) := by
      change dataBytes e false obs = _
      rw [hobs_eq]
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
        beq_self_eq_true, ite_true]
      rw [hret_f.1, List.append_nil, ← List.filter_append]
      rfl
    have hwrites_eq : (project e s10 tr).writes =
        ((List.range 8).map fun j =>
          addr (a.state + nextWithdrawalIndexOffset a.preset a.fork) +
            BitVec.ofNat 64 j).filter (pubFilter e) := by
      change dataBytes e true obs = _
      rw [hobs_eq]
      simp only [dataBytes, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        hacc0, hacc1, hacc2, hacc3, hacc4, hacc5, hacc6, hacc7, hacc8]
      simp only [List.filter_append, List.filter_cons, List.filter_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
        beq_self_eq_true, ite_true]
      rw [hret_f.2, List.append_nil]
      rfl
    have hcalls_eq : (project e s10 tr).calls = [] := by
      change calls e obs = []
      rw [hobs_eq]
      exact calls_eq_nil_of_no_call e _ (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    have hrsp1 : s1.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs1, regs_set_ne s0.regs .rax .rsp (by decide) cntVal]
    have hrsp2 : s2.regs.get .rsp = s0.regs.get .rsp := by rw [hs2, hrsp1]
    have hrsp3 : s3.regs.get .rsp = s0.regs.get .rsp := by rw [hs3, hrsp2]
    have hrsp4 : s4.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs4, regs_set_ne _ .rax .rsp (by decide), hrsp3]
    have hrsp5 : s5.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs5, regs_set_ne _ .rax .rsp (by decide), hrsp4]
    have hrsp6 : s6.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs6, regs_set_ne _ .rax .rsp (by decide), hrsp5]
    have hrsp7 : s7.regs.get .rsp = s0.regs.get .rsp := by
      rw [hs7, regs_set_ne _ .rax .rsp (by decide), hrsp6]
    have hrsp8 : s8.regs.get .rsp = s0.regs.get .rsp := by rw [hs8, hrsp7]
    have hMem10 : s10.mem =
        s0.mem.writeSize .q (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx := by
      rw [hs10, Cpu.setReg_mem, hMem9]
    have hsp0 : (s0.regs.get .rsp + 8 - s0.regs.get .rsp).toNat ≤ 8 := by bv_omega
    have hRax10 : s10.regs.get .rax = 0#64 := by
      simp [hs10, Cpu.setReg, hs9, regs_set_ne _ .rsp .rax (by decide)]
    refine ⟨s10, tr, hrun, hcl, ?_, ?_, ?_, ?_, hcalls_eq, rfl, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [project, hRax10]; rfl, ?_, ?_⟩
        · refine ⟨lastIdxNat + 1, expectedNextWithdrawalIndex_pos hPos hNoOvPos, hNoOvPos, ?_⟩
          change u64At s10.mem.read (a.state + nextWithdrawalIndexOffset a.preset a.fork) = lastIdxNat + 1
          unfold u64At
          rw [hMem10]
          change readLE (s0.mem.writeN (addr (a.state + nextWithdrawalIndexOffset a.preset a.fork)) nextIdx 8).read
            (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 = lastIdxNat + 1
          rw [readLE_write8 _ _ _ (fits_state_slot a hSfit)]
          simp only [nextIdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hNoOvPos]
        · intro i hi hnot
          change s10.mem.read (addr (a.state + i)) = m (addr (a.state + i))
          rw [hMem10]
          have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 (addr (a.state + i)) := by
            intro hw
            unfold Within at hw
            have hfitS := fits_state_slot a hSfit; unfold Fits at hfitS
            have hS64 : a.state + i < 2 ^ 64 := by unfold Fits at hSfit; omega
            simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS64] at hw
            omega
          rw [writeSize_q_unchanged s0.mem _ nextIdx (fits_state_slot a hSfit) _ hnotW, hadm.memory]
      · intro p hp
        rw [hwrites_eq] at hp
        simp only [List.mem_filter, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩
        exact Or.inl (within_state_slot a hSfit j hj)
      · intro p hp
        rw [hreads_eq] at hp
        simp only [List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
        rcases hp.1 with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact Or.inl (within_count a m hWfit j hj)
        · exact Or.inl (within_last_index a m hWfit hPos j hj)
      · intro p hnw _ _
        change s10.mem.read p = m p
        rw [hMem10]
        have hnotW : ¬Within (a.state + nextWithdrawalIndexOffset a.preset a.fork) 8 p := by
          intro hw; apply hnw
          show Within a.state (beaconStateMinBytes a.preset a.fork) p
          unfold Within at hw ⊢
          have := offset_fits a.preset a.fork
          omega
        rw [writeSize_q_unchanged s0.mem _ nextIdx (fits_state_slot a hSfit) _ hnotW, hadm.memory]
      · intro hst _; exact absurd (by simp [hRax10] : (s10.regs.get .rax).toNat = 0) hst
      · intro _; rfl
      · intro c hc; rw [hcalls_eq] at hc; cases hc
      · change stackUse e obs ≤ 8
        rw [hobs_eq]
        exact stackUse_le_of_all e _ 8 (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsp0
          · change (s0.regs.get .rsp + 8 - s1.regs.get .rsp).toNat ≤ 8; rw [hrsp1]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ 8; rw [hrsp2]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s3.regs.get .rsp).toNat ≤ 8; rw [hrsp3]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s4.regs.get .rsp).toNat ≤ 8; rw [hrsp4]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s5.regs.get .rsp).toNat ≤ 8; rw [hrsp5]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s6.regs.get .rsp).toNat ≤ 8; rw [hrsp6]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s7.regs.get .rsp).toNat ≤ 8; rw [hrsp7]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s8.regs.get .rsp).toNat ≤ 8; rw [hrsp8]; exact hsp0
          · change (s0.regs.get .rsp + 8 - s9.regs.get .rsp).toNat ≤ 8; rw [hRsp9]; exact hsp0)
      · change tr.length ≤ stepBound m a; simp [tr, stepBound]
      · rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hs10, hRetSlot]
      · rw [hs10, Cpu.setReg, regs_set_same, hRsp9]; simp [Value.writeView]; rfl
      · intro g hg
        have hne : g ≠ .rax := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hne_rsp : g ≠ .rsp := by
          simp only [sysvCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [hs10, Cpu.setReg, regs_set_ne _ .rsp g hne_rsp.symm, hs9,
          regs_set_ne _ .rax g hne.symm, hs8, hs7, regs_set_ne _ .rax g hne.symm,
          hs6, regs_set_ne _ .rax g hne.symm, hs5, regs_set_ne _ .rax g hne.symm,
          hs4, regs_set_ne _ .rax g hne.symm, hs3, hs2, hs1,
          regs_set_ne s0.regs .rax g hne.symm cntVal]
      · rw [hs10, Cpu.setReg, hs9]
        change (Flags.logic .d 0#64 (s8.oracle.bits s8.oracle.cursor) s8.flags).df = false
        rw [hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]; exact hadm.direction
    · simp [hZero, hreads_eq]
    · simp [hZero, hwrites_eq]
    · simp [hZero, project, tr]

theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm, hbound⟩, hvMatch⟩
  obtain ⟨f, trace, hrun, hcl, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hbound hvMatch
  refine ⟨⟨f, project e f trace, trace, hrun, hcl, rfl⟩, ?_⟩
  intro f' run' ⟨tr', hr', hc', hproj⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun hcl hr' hc'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2 ⟨⟨hfix1, hadm1, hb1⟩, hv1⟩
    ⟨⟨hfix2, hadm2, hb2⟩, hv2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', tr₁', hrun₁', hcl₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hb1 hv1
  obtain ⟨f₂', tr₂', hrun₂', hcl₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hb2 hv2
  rcases hex1 with ⟨tr₁, hr₁, hc₁, hproj₁⟩
  rcases hex2 with ⟨tr₂, hr₂, hc₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₁' hcl₁' hr₁ hc₁
  obtain ⟨rfl, rfl⟩ := closes_unique hrun₂' hcl₂' hr₂ hc₂
  have hcnt_eq : listCount m₁ a.withdrawals = listCount m₂ a.withdrawals := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_count a m₁ hent1.2.2.2.2.2.1 j hj
    have hadd : addr (a.withdrawals + 16) + BitVec.ofNat 64 j = addr (a.withdrawals + 16 + j) :=
      addr_add_nat _ j (by have := fits_count a m₁ hent1.2.2.2.2.2.1; unfold Fits at this; omega)
    rw [hadd] at hw
    exact hnonsec _ hw (by dsimp [spec]; exact not_false)
  rw [hproj₁, hproj₂]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, hcls₁.trans hcls₂.symm, heff₁.trans heff₂.symm, ?_⟩
  · rw [hrds₁, hrds₂, hcnt_eq, hpf]
  · rw [hwrs₁, hwrs₂, hcnt_eq, hpf]
  · rw [hstp₁, hstp₂, hcnt_eq]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, .capella, 0x100000, 0x400000⟩
  let base : Val := 0x10000#64
  let rsp : Val := 0x20008#64
  let mem : Mem := mkCodeMem base bytes2
  let regs : Regs := ((({} : Regs).set .rsp rsp).set .rdi (addr a.state)).set .rsi (addr a.withdrawals)
  let cpu : Cpu := { regs := regs, rip := base, flags := {}, mem := mem, ms := none }
  let auth : Authority :=
    { readable := fun _ => True
      writable := fun p => Within a.state (beaconStateMinBytes a.preset a.fork) p ∨
        (p - (rsp + 8 - BitVec.ofNat 64 8)).toNat < 8
      executable := fun p => (p - base).toNat < bytes2.size }
  let e : Env :=
    { base := base
      textSize := bytes2.size
      fetch := fetchAt bytes2 (instrAt .minimal .capella) base
      loaded := bytesLoaded bytes2 base
      valid := True
      calleeName := fun _ => ""
      cpu := cpu
      authority := auth
      bound := 8
      entryOffset := 0 }
  have hload : bytesLoaded bytes2 base mem :=
    mkCodeMem_bytesLoaded base bytes2 (by decide) (by decide)
  have hcnt0 : listCount mem.read a.withdrawals = 0 := by decide
  have hv : ⟨none, .minimal, some .capella, 2⟩ ∈ variants := by decide
  have himg : HasImage e ⟨none, .minimal, some .capella, 2⟩ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨e, mem.read, a, ?_, ⟨⟨⟨_, hv, himg⟩, ?_, rfl⟩, ⟨_, hv, rfl, rfl, himg⟩⟩⟩
  · refine ⟨rfl, by decide, by unfold Fits a beaconStateMinBytes nextWithdrawalIndexOffset; decide,
      by decide, by rw [hcnt0]; decide,
      by unfold Fits withdrawalsBytes a; rw [hcnt0]; decide,
      Or.inl (by unfold a beaconStateMinBytes nextWithdrawalIndexOffset; decide),
      fun h => by rw [hcnt0] at h; omega⟩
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
          · change ¬(p - 0x10000#64).toNat < 34
            bv_omega
          · change ¬Within 0x400000 (withdrawalsBytes mem.read a.withdrawals) p
            rw [show withdrawalsBytes mem.read a.withdrawals = 24 from by
              unfold withdrawalsBytes; rw [hcnt0]; decide]
            unfold Within; bv_omega
          · change ¬Within 0x100000 (beaconStateMinBytes .minimal .capella) p
            unfold Within beaconStateMinBytes nextWithdrawalIndexOffset; bv_omega
        dataApart := fun p hp => by
          change Within 0x100000 (beaconStateMinBytes .minimal .capella) p at hp
          change ¬(p - 0x10000#64).toNat < 34
          unfold Within beaconStateMinBytes nextWithdrawalIndexOffset at hp
          bv_omega
        codePerm := fun _ hc => ⟨trivial, hc⟩
        stackPerm := fun _ hs => ⟨trivial, Or.inr hs⟩
        readPerm := fun _ _ => trivial
        writePerm := fun _ hw => ⟨trivial, Or.inl hw⟩ }

end Lantern.X86_64.lantern_update_next_withdrawal_index
