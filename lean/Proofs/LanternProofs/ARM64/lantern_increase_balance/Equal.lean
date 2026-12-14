import LanternReference.IncreaseBalance
import LanternModels.ARM64.lantern_increase_balanceImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers

/-!
ARM64 (`Armv8.0-A`, AAPCS64) formal verification (`equal`, `publicTrace`, `nonVacuity`) for
`lantern_increase_balance` (`fork` object, 15/11 words, presets `mainnet` and `minimal`,
all 8 forks `phase0`..`gloas`, all 3 OSes `linux`/`windows`/`macos`).
-/
namespace Lantern.ARM64.lantern_increase_balance

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_increase_balance
open Lantern.Reference
open Lantern.Reference.IncreaseBalance
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.IncreaseBalance.spec
abbrev argsList := Lantern.Reference.IncreaseBalance.argsList

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 15
  | .minimal => 11

def variantWords : Variant → Array (BitVec 32)
  | ⟨none, .mainnet, _, _⟩ => words0
  | ⟨none, .minimal, _, _⟩ => words1
  | _ => words0

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def tailStart : Preset → Nat
  | .mainnet => 8
  | .minimal => 4

private theorem variantWords_eq {v : Variant} (hv : v ∈ variants) {p : Preset}
    (hp : v.preset = p) : variantWords v = presetWords p := by
  simp only [variants, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · subst hp; rfl

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 7 := by
  cases p <;> decide

private def i0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)
private def i1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 2#5) 0#64)

private def im2 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x138#16 0
private def im3 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def im5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x140#16 0
private def im6 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im7 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

private def in2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x1138#64)
private def in3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 0#5) 0x1140#64)

private def it0 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 0#5) (.gpr 5#5) .LSL 0
private def it1 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 5#5) (.gpr 3#5) .LSL 3
private def it2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 6#5) (.Offset (.gpr 5#5) 0#64)
private def it3 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 6#5) (.gpr 6#5) (.gpr 4#5) .LSL 0
private def it4 : Arm64.Instr := .str .X64 (.gpr 6#5) (.Offset (.gpr 5#5) 0#64)
private def it5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def it6 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0 (p : Preset) :
    Arm64.decode ((presetWords p)[0]'(by rw [presetWords_size]; cases p <;> decide)) = some i0 := by
  cases p <;> decide

private theorem dec_1 (p : Preset) :
    Arm64.decode ((presetWords p)[1]'(by rw [presetWords_size]; cases p <;> decide)) = some i1 := by
  cases p <;> decide

private theorem dec_m2 : Arm64.decode (words0[2]'(by decide)) = some im2 := by decide
private theorem dec_m3 : Arm64.decode (words0[3]'(by decide)) = some im3 := by decide
private theorem dec_m4 : Arm64.decode (words0[4]'(by decide)) = some im4 := by decide
private theorem dec_m5 : Arm64.decode (words0[5]'(by decide)) = some im5 := by decide
private theorem dec_m6 : Arm64.decode (words0[6]'(by decide)) = some im6 := by decide
private theorem dec_m7 : Arm64.decode (words0[7]'(by decide)) = some im7 := by decide

private theorem dec_n2 : Arm64.decode (words1[2]'(by decide)) = some in2 := by decide
private theorem dec_n3 : Arm64.decode (words1[3]'(by decide)) = some in3 := by decide

private theorem dec_t0 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 0]'(by rw [presetWords_size]; omega)) = some it0 := by
  cases p <;> decide
private theorem dec_t1 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 1]'(by rw [presetWords_size]; omega)) = some it1 := by
  cases p <;> decide
private theorem dec_t2 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 2]'(by rw [presetWords_size]; omega)) = some it2 := by
  cases p <;> decide
private theorem dec_t3 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 3]'(by rw [presetWords_size]; omega)) = some it3 := by
  cases p <;> decide
private theorem dec_t4 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 4]'(by rw [presetWords_size]; omega)) = some it4 := by
  cases p <;> decide
private theorem dec_t5 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 5]'(by rw [presetWords_size]; omega)) = some it5 := by
  cases p <;> decide
private theorem dec_t6 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 6]'(by rw [presetWords_size]; omega)) = some it6 := by
  cases p <;> decide

def callTarget (_i : Arm64.Instr) (_s : Arm64.State) : Option (BitVec 64) := none

def mkEv (i : Arm64.Instr) (s : Arm64.State) : Event :=
  ⟨s.pc, s.sp, dataAccesses i s, callTarget i s⟩

def HasImage (e : Env) (v : Variant) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (variantWords v).toList ∧
  e.textBytes = 4 * (variantWords v).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def PresetImage (e : Env) (p : Preset) : Prop :=
  e.prog = Arm64.Program.ofWords e.base (presetWords p).toList ∧
  e.textBytes = 4 * (presetWords p).size ∧
  e.mkEvent = mkEv ∧
  e.entryOffset = 0

def fixEnv (e : Env) : Prop :=
  ∃ v ∈ variants, HasImage e v

def VariantMatch (e : Env) (p : Preset) : Prop :=
  ∃ v ∈ variants, v.preset = p ∧ HasImage e v

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ VariantMatch e a.preset }

private def pubFilter (e : Env) (p : Lantern.Reference.Address) : Bool :=
  !(decide (Lantern.Proofs.ARM64.Contract.stack e p)) &&
    !(decide (Lantern.Proofs.ARM64.Contract.image e p))

private theorem pubFilter_eq {e₁ e₂ : Env} (hpub : SamePublic e₁ e₂) :
    pubFilter e₁ = pubFilter e₂ := by
  rcases hpub with ⟨hbase, htb, _, hsb, _, hsp, _⟩
  funext p
  simp [pubFilter, Lantern.Proofs.ARM64.Contract.stack, Lantern.Proofs.ARM64.Contract.image,
    Within, hbase, htb, hsb, hsp]

private def expectedReads (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  (((List.range 8).map fun j => addr a.index + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset + 8) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j)).filter
    (pubFilter e)

private def expectedWrites (e : Env) (m : Lantern.Reference.Memory) (a : Args) :
    List Lantern.Reference.Address :=
  ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
    (pubFilter e)

private theorem regFile_read_write_same (rf : RegFile) (i : BitVec 5) (v : BitVec 64) :
    (rf.write i v).read i = v := by
  simp [RegFile.read, RegFile.write]

private theorem regFile_read_write_ne (rf : RegFile) {i j : BitVec 5} (v : BitVec 64) (h : i ≠ j) :
    (rf.write j v).read i = rf.read i := by
  simp [RegFile.read, RegFile.write, h]

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Lantern.Reference.IncreaseBalance.u64At_lt m a)]

private theorem u64At_eq_of_agree (m₁ m₂ : Lantern.Reference.Memory) (b : Nat)
    (h : ∀ j < 8, m₁ (addr (b + j)) = m₂ (addr (b + j))) :
    u64At m₁ b = u64At m₂ b := by
  have hle : ∀ n ≤ 8, ∀ off, (∀ j < n, m₁ (addr (b + off + j)) = m₂ (addr (b + off + j))) →
      readLE m₁ (b + off) n = readLE m₂ (b + off) n := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ n ih =>
      intro hn off hsub
      have h0 := hsub 0 (by omega)
      simp only [Nat.add_zero] at h0
      have hrest := ih (by omega) (off + 1) (fun j hj => by
        have hsub' := hsub (j + 1) (by omega)
        rwa [show b + (off + 1) + j = b + off + (j + 1) from by omega])
      simp only [readLE, byteAt, h0]
      rw [show b + off + 1 = b + (off + 1) from by omega, hrest]
  exact hle 8 (Nat.le_refl 8) 0 (by simpa using h)

private theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  have hlt : a + j < 2 ^ 64 := by unfold Fits at hfit; omega
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem within_of_le_add {a n b k : Nat} (hle : a ≤ b) (hadd : b + k ≤ a + n)
    (hfit : Fits a n) {j : Nat} (hj : j < k) :
    Within a n (addr b + BitVec.ofNat 64 j) := by
  have hlt : b + j < 2 ^ 64 := by unfold Fits at hfit; omega
  rw [addr_add_nat b j hlt]
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

private theorem balancesOffset_fits (p : Preset) :
    balancesOffset p + 16 ≤ beaconStateMinBytes p := by
  cases p <;> decide

private theorem pc_step_eq (base : BitVec 64) (a b : Nat) (h : b = a + 4) :
    base + BitVec.ofNat 64 a + 4#64 = base + BitVec.ofNat 64 b := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem evalAddSub_W64_ADD (x y : BitVec 64) :
    evalAddSub .W64 .ADD x y none = ((AddWithCarry64 x y false).1, none) := rfl

private theorem dataBytes_append (e : Env) (w : Bool) (xs ys : List Event) :
    dataBytes e w (xs ++ ys) = dataBytes e w xs ++ dataBytes e w ys := by
  simp [dataBytes, List.flatMap_append, List.filter_append]

private theorem calls_append (e : Env) (xs ys : List Event) :
    calls e (xs ++ ys) = calls e xs ++ calls e ys := by
  simp [calls, List.filterMap_append]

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
    (hent : spec.entry m a) {i : Nat} (hne : i ≠ u64At m a.index)
    {p : Lantern.Reference.Address} (hw : Within (balanceAddr m a i) 8 p) :
    ¬Within (targetBalanceAddr m a) 8 p := by
  rcases hent with ⟨_, _, _, _, _, _, _, hidx, _⟩
  unfold Within targetBalanceAddr balanceAddr at *
  omega

private theorem eval_tail (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hProg : e.prog = Arm64.Program.ofWords e.base (presetWords a.preset).toList)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem)
    (hMkEv : e.mkEvent = mkEv)
    (sMid : Arm64.State)
    (hRun : sMid.status = .Running)
    (hMem : sMid.mem = e.state.mem)
    (hSp : sMid.sp = e.state.sp)
    (hPc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hX0 : sMid.readReg64 (.gpr 0#5) = addr a.state)
    (hX3 : sMid.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index))
    (hX4 : sMid.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta))
    (hX5 : sMid.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (balancesPartOffset m a))
    (hPres : ∀ k, 18 ≤ k → k ≤ 30 →
      sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ f evs, DWalk e.prog e.mkEvent 0 sMid f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = e.state.mem.write64 (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) ∧
      dataBytes e false evs =
        ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
          (pubFilter e) ∧
      dataBytes e true evs =
        ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j).filter
          (pubFilter e) ∧
      calls e evs = [] ∧
      evs.length = 7 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) := by
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := target_fits hent
  have hnoOv : u64At m (targetBalanceAddr m a) + u64At m a.delta < 2 ^ 64 :=
    hent.2.2.2.2.2.2.2.2.2.2.2.2
  have hCanR_bal : e.state.mem.canRead (addr (targetBalanceAddr m a)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (targetBalanceAddr m a)) fun j hj => by
      have hw : spec.writable m a (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) :=
        within_of_add hbal_fit hj
      exact (hadm.writePerm _ hw).1
  have hCanW_bal : e.state.mem.canWrite (addr (targetBalanceAddr m a)) 8 = true :=
    canWrite8_of_canWrite1 e.state.mem (addr (targetBalanceAddr m a)) fun j hj => by
      have hw : spec.writable m a (addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) :=
        within_of_add hbal_fit hj
      exact (hadm.writePerm _ hw).2
  have fetchTail : ∀ (k : Nat) (_hk : k < 7) (mem : Arm64.Memory)
      (hL : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded mem)
      (inst : Arm64.Instr),
      Arm64.decode ((presetWords a.preset)[tailStart a.preset + k]'(by rw [presetWords_size]; omega)) = some inst →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + k))) = some inst := by
    intro k hk mem hL inst hdec
    rw [hProg, fetch_word_at e.base (presetWords a.preset) mem hL
      ⟨tailStart a.preset + k, by rw [presetWords_size]; omega⟩]
    exact hdec

  -- t0: add x5, x0, x5
  have hft0 : e.prog.fetchMem sMid.mem sMid.pc = some it0 := by
    rw [hMem, hPc]
    exact fetchTail 0 (by omega) e.state.mem hLoaded it0 (dec_t0 a.preset)
  obtain ⟨st1, hst1⟩ : ∃ st1, st1 = e.prog.evalInst it0 sMid := ⟨_, rfl⟩
  have hevt0 : e.mkEvent it0 sMid = ⟨sMid.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, it0, dataAccesses, callTarget, hSp]
  have hBnd_bo : a.state + balancesPartOffset m a < 2 ^ 64 := by
    have h1 := hent.2.2.2.2.1
    have h2 := hent.2.2.2.2.2.2.2.1
    unfold Fits at h1; omega
  have hSum0 : addr a.state + BitVec.ofNat 64 (balancesPartOffset m a) =
      addr (a.state + balancesPartOffset m a) :=
    addr_add_nat a.state (balancesPartOffset m a) hBnd_bo
  have st1_eq : st1 = { sMid with
      regs := sMid.regs.write 5#5 (addr (a.state + balancesPartOffset m a))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) } := by
    rw [hst1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it0, execAddSubShift, Arm64.State.readReg, hX0, hX5, Arm64.shiftVal, Arm64.shift64,
      show 0 % 64 = 0 from rfl, BitVec.shiftLeft_zero,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hSum0, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (5#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, hPc]
    rw [pc_step_eq e.base (4 * tailStart a.preset) (4 * (tailStart a.preset + 1)) (by omega)]
  have hst1_run : st1.status = .Running := by rw [st1_eq]; exact hRun
  have hst1_mem : st1.mem = e.state.mem := by rw [st1_eq]; exact hMem
  have hst1_sp : st1.sp = e.state.sp := by rw [st1_eq]; exact hSp
  have hst1_x5 : st1.readReg64 (.gpr 5#5) = addr (a.state + balancesPartOffset m a) := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 5#5 _
  have hst1_x3 : st1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5)]
    exact hX3
  have hst1_x4 : st1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]
    exact hX4

  -- t1: add x5, x5, x3, lsl #3
  have hft1 : e.prog.fetchMem st1.mem st1.pc = some it1 := by
    rw [hst1_mem, show st1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [st1_eq]]
    exact fetchTail 1 (by omega) e.state.mem hLoaded it1 (dec_t1 a.preset)
  obtain ⟨st2, hst2⟩ : ∃ st2, st2 = e.prog.evalInst it1 st1 := ⟨_, rfl⟩
  have hevt1 : e.mkEvent it1 st1 = ⟨st1.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, it1, dataAccesses, callTarget, hst1_sp]
  have hShift3 : (BitVec.ofNat 64 (u64At m a.index)) <<< 3 = BitVec.ofNat 64 (8 * u64At m a.index) := by
    apply BitVec.eq_of_toNat_eq
    have hidx_lt := IncreaseBalance.u64At_lt m a.index
    have hmul_lt : 8 * u64At m a.index < 2 ^ 64 := by
      unfold Fits at hbal_fit; unfold targetBalanceAddr balanceAddr at hbal_fit; omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt,
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 by decide, Nat.mul_comm (u64At m a.index) 8,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
  have hSum1 : addr (a.state + balancesPartOffset m a) + BitVec.ofNat 64 (8 * u64At m a.index) =
      addr (targetBalanceAddr m a) := by
    have h := addr_add_nat (a.state + balancesPartOffset m a) (8 * u64At m a.index)
      (by unfold Fits at hbal_fit; unfold targetBalanceAddr balanceAddr at hbal_fit; omega)
    simpa [targetBalanceAddr, balanceAddr, Nat.mul_comm] using h
  have st2_eq : st2 = { st1 with
      regs := st1.regs.write 5#5 (addr (targetBalanceAddr m a))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) } := by
    rw [hst2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it1, execAddSubShift, Arm64.State.readReg, hst1_x5, hst1_x3, Arm64.shiftVal, Arm64.shift64,
      show 3 % 64 = 3 from rfl, hShift3,
      evalAddSub_W64_ADD, addWithCarry64_false_res, hSum1, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (5#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show st1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [st1_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 1)) (4 * (tailStart a.preset + 2)) (by omega)]
  have hst2_run : st2.status = .Running := by rw [st2_eq]; exact hst1_run
  have hst2_mem : st2.mem = e.state.mem := by rw [st2_eq]; exact hst1_mem
  have hst2_sp : st2.sp = e.state.sp := by rw [st2_eq]; exact hst1_sp
  have hst2_x5 : st2.readReg64 (.gpr 5#5) = addr (targetBalanceAddr m a) := by
    rw [st2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 5#5 _
  have hst2_x4 : st2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [st2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5)]
    exact hst1_x4

  -- t2: ldr x6, [x5]
  have hft2 : e.prog.fetchMem st2.mem st2.pc = some it2 := by
    rw [hst2_mem, show st2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [st2_eq]]
    exact fetchTail 2 (by omega) e.state.mem hLoaded it2 (dec_t2 a.preset)
  obtain ⟨st3, hst3⟩ : ∃ st3, st3 = e.prog.evalInst it2 st2 := ⟨_, rfl⟩
  have hEa2 : evalAddrMode st2 (.Offset (.gpr 5#5) 0#64) = (addr (targetBalanceAddr m a), none) := by
    simp [evalAddrMode, hst2_x5]
  have hevt2 : e.mkEvent it2 st2 =
      ⟨st2.pc, e.state.sp, [⟨false, addr (targetBalanceAddr m a), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, it2, dataAccesses, hEa2, callTarget, hst2_sp]
  have hRead2 : e.state.mem.read64 (addr (targetBalanceAddr m a)) =
      BitVec.ofNat 64 (u64At m (targetBalanceAddr m a)) :=
    read64_eq_ofNat_u64At e.state.mem m hadm.memory _
  have st3_eq : st3 = { st2 with
      regs := st2.regs.write 6#5 (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a)))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) } := by
    rw [hst3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa2, MemWidth.bytes, hst2_mem, hCanR_bal, Bool.not_true, Bool.false_eq_true, ite_false,
      show (6#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hRead2,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show st2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [st2_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 2)) (4 * (tailStart a.preset + 3)) (by omega)]
  have hst3_run : st3.status = .Running := by rw [st3_eq]; exact hst2_run
  have hst3_mem : st3.mem = e.state.mem := by rw [st3_eq]; exact hst2_mem
  have hst3_sp : st3.sp = e.state.sp := by rw [st3_eq]; exact hst2_sp
  have hst3_x6 : st3.readReg64 (.gpr 6#5) = BitVec.ofNat 64 (u64At m (targetBalanceAddr m a)) := by
    rw [st3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 6#5 _
  have hst3_x5 : st3.readReg64 (.gpr 5#5) = addr (targetBalanceAddr m a) := by
    rw [st3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5)]
    exact hst2_x5
  have hst3_x4 : st3.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [st3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5)]
    exact hst2_x4

  -- t3: add x6, x6, x4
  have hft3 : e.prog.fetchMem st3.mem st3.pc = some it3 := by
    rw [hst3_mem, show st3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [st3_eq]]
    exact fetchTail 3 (by omega) e.state.mem hLoaded it3 (dec_t3 a.preset)
  obtain ⟨st4, hst4⟩ : ∃ st4, st4 = e.prog.evalInst it3 st3 := ⟨_, rfl⟩
  have hevt3 : e.mkEvent it3 st3 = ⟨st3.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, it3, dataAccesses, callTarget, hst3_sp]
  have st4_eq : st4 = { st3 with
      regs := st3.regs.write 6#5 (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) } := by
    rw [hst4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it3, execAddSubShift, Arm64.State.readReg, hst3_x6, hst3_x4, Arm64.shiftVal, Arm64.shift64,
      show 0 % 64 = 0 from rfl, BitVec.shiftLeft_zero,
      evalAddSub_W64_ADD, addWithCarry64_false_res, BitVec.ofNat_add,
      Arm64.State.writeReg, Arm64.State.writeReg64,
      show (6#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show st3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [st3_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 3)) (4 * (tailStart a.preset + 4)) (by omega)]
  have hst4_run : st4.status = .Running := by rw [st4_eq]; exact hst3_run
  have hst4_mem : st4.mem = e.state.mem := by rw [st4_eq]; exact hst3_mem
  have hst4_sp : st4.sp = e.state.sp := by rw [st4_eq]; exact hst3_sp
  have hst4_x6 : st4.readReg64 (.gpr 6#5) =
      BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta) := by
    rw [st4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (6#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 6#5 _
  have hst4_x5 : st4.readReg64 (.gpr 5#5) = addr (targetBalanceAddr m a) := by
    rw [st4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5)]
    exact hst3_x5

  -- t4: str x6, [x5]
  have hft4 : e.prog.fetchMem st4.mem st4.pc = some it4 := by
    rw [hst4_mem, show st4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [st4_eq]]
    exact fetchTail 4 (by omega) e.state.mem hLoaded it4 (dec_t4 a.preset)
  obtain ⟨st5, hst5⟩ : ∃ st5, st5 = e.prog.evalInst it4 st4 := ⟨_, rfl⟩
  have hEa4 : evalAddrMode st4 (.Offset (.gpr 5#5) 0#64) = (addr (targetBalanceAddr m a), none) := by
    simp [evalAddrMode, hst4_x5]
  have hevt4 : e.mkEvent it4 st4 =
      ⟨st4.pc, e.state.sp, [⟨true, addr (targetBalanceAddr m a), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, it4, dataAccesses, hEa4, callTarget, hst4_sp]
  let memW := e.state.mem.write64 (addr (targetBalanceAddr m a))
    (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta))
  have st5_eq : st5 = { st4 with
      mem := memW
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) } := by
    rw [hst5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it4, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa4, MemWidth.bytes, hst4_mem, hCanW_bal, Bool.not_true, Bool.false_eq_true, ite_false,
      hst4_x6, Arm64.Memory.writeSized, Arm64.State.setMem, Arm64.State.advancePC,
      show st4.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) by rw [st4_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 4)) (4 * (tailStart a.preset + 5)) (by omega)]
  have hst5_run : st5.status = .Running := by rw [st5_eq]; exact hst4_run
  have hst5_mem : st5.mem = memW := by rw [st5_eq]
  have hst5_sp : st5.sp = e.state.sp := by rw [st5_eq]; exact hst4_sp
  have hLoaded5 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded st5.mem := by
    rw [hst5_mem]
    unfold Arm64.Program.CodeLoaded at hLoaded ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hLoaded
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hpi : image e ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) := by
      show Within e.base.toNat e.textBytes (e.base + BitVec.ofNat 64 i)
      have hlen : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).code.length =
          4 * (presetWords a.preset).size :=
        ofWords_code_length e.base (presetWords a.preset).toList
      have hi' : i < 4 * (presetWords a.preset).size := by rw [hlen] at hi; exact hi
      have hpl := hadm.placed
      rw [hText] at hpl ⊢
      simpa [addr, BitVec.ofNat_toNat] using within_of_add hpl hi'
    have hnw : ¬Within (targetBalanceAddr m a) 8
        ((Arm64.Program.ofWords e.base (presetWords a.preset).toList).base + BitVec.ofNat 64 i) :=
      fun hw => hadm.dataApart _ hw hpi
    refine ⟨?_, ?_, ?_⟩
    · change memW.read8 _ = _
      rw [read8_write64_outside e.state.mem (targetBalanceAddr m a) hbal_fit _ _ hnw]
      exact (hbytes i hi).1
    · change memW.perm _ = _
      rw [perm_write64]; exact (hbytes i hi).2.1
    · change memW.isLazyFree _ = false
      rw [isLazyFree_write64_false]; exact (hbytes i hi).2.2

  -- t5: mov x0, #0
  have hft5 : e.prog.fetchMem st5.mem st5.pc = some it5 := by
    rw [show st5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [st5_eq]]
    exact fetchTail 5 (by omega) st5.mem hLoaded5 it5 (dec_t5 a.preset)
  obtain ⟨st6, hst6⟩ : ∃ st6, st6 = e.prog.evalInst it5 st5 := ⟨_, rfl⟩
  have hevt5 : e.mkEvent it5 st5 = ⟨st5.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, it5, dataAccesses, callTarget, hst5_sp]
  have st6_eq : st6 = { st5 with
      regs := st5.regs.write 0#5 0#64
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) } := by
    rw [hst6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it5, execMoveWide, show (BitVec.zeroExtend 64 0#16 <<< 0) = 0#64 from rfl,
      Arm64.State.writeReg, Arm64.State.writeReg64,
      show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show st5.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) by rw [st5_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 5)) (4 * (tailStart a.preset + 6)) (by omega)]
  have hst6_run : st6.status = .Running := by rw [st6_eq]; exact hst5_run
  have hst6_mem : st6.mem = memW := by rw [st6_eq]; exact hst5_mem
  have hst6_sp : st6.sp = e.state.sp := by rw [st6_eq]; exact hst5_sp
  have hLoaded6 : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded st6.mem := by
    rw [hst6_mem, ← hst5_mem]; exact hLoaded5

  -- t6: ret
  have hft6 : e.prog.fetchMem st6.mem st6.pc = some it6 := by
    rw [show st6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) by rw [st6_eq]]
    exact fetchTail 6 (by omega) st6.mem hLoaded6 it6 (dec_t6 a.preset)
  obtain ⟨f, hf⟩ : ∃ f, f = e.prog.evalInst it6 st6 := ⟨_, rfl⟩
  have hevt6 : e.mkEvent it6 st6 = ⟨st6.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, it6, dataAccesses, callTarget, hst6_sp]
  have hf_eq : f = { st6 with pc := st6.readReg64 (.gpr 30#5) } := by
    rw [hf]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    rfl
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hst6_run
  have hf_mem : f.mem = memW := by rw [hf_eq]; exact hst6_mem
  have hf_sp : f.sp = e.state.sp := by rw [hf_eq]; exact hst6_sp
  have hf_x0 : f.readReg64 (.gpr 0#5) = 0#64 := by
    rw [hf_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [st6_eq]; exact regFile_read_write_same _ 0#5 _
  have hf_pres_mid : ∀ k, 18 ≤ k → k ≤ 30 →
      f.readReg64 (argReg k) = sMid.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
      intro heq; have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [hf_eq]
    dsimp only [argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, hne31, ite_false]
    rw [st6_eq, regFile_read_write_ne _ _ hne0,
        st5_eq, st4_eq, regFile_read_write_ne _ _ hne6,
        st3_eq, regFile_read_write_ne _ _ hne6,
        st2_eq, regFile_read_write_ne _ _ hne5,
        st1_eq, regFile_read_write_ne _ _ hne5]
  have hf_pc : f.pc = ret e := by
    have h30 := (hf_pres_mid 30 (by decide) (by decide)).trans (hPres 30 (by decide) (by decide))
    dsimp only [ret, argReg] at h30 ⊢
    rw [hf_eq] at h30 ⊢
    exact h30
  have hf_callee : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) :=
    fun k hk1 hk2 => (hf_pres_mid k (by omega) (by omega)).trans (hPres k (by omega) (by omega))
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) :=
    (hf_pres_mid 18 (by decide) (by decide)).trans (hPres 18 (by decide) (by decide))
  have hWalk : DWalk e.prog e.mkEvent 0 sMid f
      [e.mkEvent it0 sMid, e.mkEvent it1 st1, e.mkEvent it2 st2,
       e.mkEvent it3 st3, e.mkEvent it4 st4, e.mkEvent it5 st5, e.mkEvent it6 st6] := by
    refine dwalk_flat_step hRun hft0 rfl rfl ?_
    rw [← hst1]
    refine dwalk_flat_step hst1_run hft1 rfl rfl ?_
    rw [← hst2]
    refine dwalk_flat_step hst2_run hft2 rfl rfl ?_
    rw [← hst3]
    refine dwalk_flat_step hst3_run hft3 rfl rfl ?_
    rw [← hst4]
    refine dwalk_flat_step hst4_run hft4 rfl rfl ?_
    rw [← hst5]
    refine dwalk_flat_step hst5_run hft5 rfl rfl ?_
    rw [← hst6]
    have hlast : DWalk e.prog e.mkEvent 0 st6 (e.prog.evalInst it6 st6) [e.mkEvent it6 st6] :=
      .last hst6_run hft6 rfl (by rw [← hf]; exact hf_run)
    rwa [← hf] at hlast
  refine ⟨f, [e.mkEvent it0 sMid, e.mkEvent it1 st1, e.mkEvent it2 st2,
      e.mkEvent it3 st3, e.mkEvent it4 st4, e.mkEvent it5 st5, e.mkEvent it6 st6],
    hWalk, ⟨hf_pc, hf_sp, hf_callee, hf_x18⟩, hf_x0, hf_mem, ?_, ?_, ?_, rfl, ?_⟩
  · simp only [dataBytes, hevt0, hevt1, hevt2, hevt3, hevt4, hevt5, hevt6,
      List.flatMap_cons, List.flatMap_nil]
    rfl
  · simp only [dataBytes, hevt0, hevt1, hevt2, hevt3, hevt4, hevt5, hevt6,
      List.flatMap_cons, List.flatMap_nil]
    rfl
  · exact calls_eq_nil_of_all e _ fun ev hev => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hevt0, hevt1, hevt2, hevt3, hevt4, hevt5, hevt6]
  · intro ev hev
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hevt0, hevt1, hevt2, hevt3, hevt4, hevt5, hevt6, BitVec.sub_self]

private theorem eval_mainnet (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : PresetImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : a.preset = .mainnet) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = e.state.mem.write64 (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) ∧
      dataBytes e false evs = expectedReads e m a ∧
      dataBytes e true evs = expectedWrites e m a ∧
      calls e evs = [] ∧
      evs.length = 15 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) := by
  have hEntCopy := hent
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hProgM : e.prog = Arm64.Program.ofWords e.base (presetWords .mainnet).toList := by
    rw [hProg, hp]
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hLoadedM : (Arm64.Program.ofWords e.base (presetWords .mainnet).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 0 (by simp [argsList, IncreaseBalance.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.index := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 1 (by simp [argsList, IncreaseBalance.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.delta := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 2 (by simp [argsList, IncreaseBalance.argsList])
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hSFit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hIFit : Fits a.index 8 := hent.2.2.2.2.2.2.1
  have hDFit : Fits a.delta 8 := hent.2.2.2.2.2.2.2.2.2.1
  have hbo_fits := balancesOffset_fits a.preset
  have hCanR_idx : e.state.mem.canRead (addr a.index) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.index) fun j hj =>
      hAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIFit hj))))
  have hCanR_dlt : e.state.mem.canRead (addr a.delta) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.delta) fun j hj =>
      hAdm.readPerm _ (Or.inr (Or.inr (Or.inr (within_of_add hDFit hj))))
  have hCanR_off : e.state.mem.canRead (addr (a.state + balancesOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + balancesOffset a.preset)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hCanR_cnt : e.state.mem.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + balancesOffset a.preset + 8)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hReadIdx := read64_eq_ofNat_u64At e.state.mem m hAdm.memory a.index
  have hReadDlt := read64_eq_ofNat_u64At e.state.mem m hAdm.memory a.delta
  have hReadOff := read64_eq_ofNat_u64At e.state.mem m hAdm.memory (a.state + balancesOffset a.preset)
  have hReadCnt := read64_eq_ofNat_u64At e.state.mem m hAdm.memory (a.state + balancesOffset a.preset + 8)
  -- Step 0: ldr x3, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨0, by decide⟩]
    exact dec_0 .mainnet
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.index, none) := by
    simp [evalAddrMode, hX1]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.index))
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_idx, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadIdx,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs1_mem : s1.mem = e.state.mem := by rw [s1_eq]
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [s1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  -- Step 1: ldr x4, [x2]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_mem, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨1, by decide⟩]
    exact dec_1 .mainnet
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode s1 (.Offset (.gpr 2#5) 0#64) = (addr a.delta, none) := by
    simp [evalAddrMode, hs1_x2]
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 4#5 (BitVec.ofNat 64 (u64At m a.delta))
      pc := e.base + BitVec.ofNat 64 8 } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa1, MemWidth.bytes, hs1_mem, hCanR_dlt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadDlt,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 4 by rw [s1_eq], BitVec.add_assoc]
    rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_mem : s2.mem = e.state.mem := by rw [s2_eq, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
  -- Step 2: movz x16, #0x138
  have f2 : e.prog.fetchMem s2.mem s2.pc = some im2 := by
    rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨2, by decide⟩]
    exact dec_m2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst im2 s2 := ⟨_, rfl⟩
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 16#5 0x138#64
      pc := e.base + BitVec.ofNat 64 12 } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im2, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s2.pc = e.base + BitVec.ofNat 64 8 by rw [s2_eq], BitVec.add_assoc]
    rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_mem : s3.mem = e.state.mem := by rw [s3_eq, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
  have hs3_x16 : s3.readReg64 (.gpr 16#5) = 0x138#64 := by
    rw [s3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  -- Step 3: movk x16, #0x8, lsl #16
  have f3 : e.prog.fetchMem s3.mem s3.pc = some im3 := by
    rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨3, by decide⟩]
    exact dec_m3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst im3 s3 := ⟨_, rfl⟩
  have s4_eq : s4 = { s3 with
      regs := s3.regs.write 16#5 0x80138#64
      pc := e.base + BitVec.ofNat 64 16 } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im3, execMoveWide, Arm64.State.readReg, hs3_x16, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s3.pc = e.base + BitVec.ofNat 64 12 by rw [s3_eq], BitVec.add_assoc]
    rfl
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_mem : s4.mem = e.state.mem := by rw [s4_eq, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [s4_eq, hs3_sp]
  have hs4_x16 : s4.readReg64 (.gpr 16#5) = 0x80138#64 := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  -- Step 4: ldr x5, [x0, x16]
  have f4 : e.prog.fetchMem s4.mem s4.pc = some im4 := by
    rw [hs4_mem, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨4, by decide⟩]
    exact dec_m4
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst im4 s4 := ⟨_, rfl⟩
  have hEa4 : evalAddrMode s4 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
      (addr (a.state + balancesOffset a.preset), none) := by
    have hadd4 : addr a.state + 0x80138#64 = addr (a.state + balancesOffset .mainnet) :=
      addr_add_nat a.state (balancesOffset .mainnet)
        (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
    dsimp only [evalAddrMode, extendVal]
    rw [hs4_x0, hs4_x16, BitVec.shiftLeft_zero, hadd4, hp]
  have s5_eq : s5 = { s4 with
      regs := s4.regs.write 5#5 (BitVec.ofNat 64 (balancesPartOffset m a))
      pc := e.base + BitVec.ofNat 64 20 } := by
    rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im4, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa4, MemWidth.bytes, hs4_mem, hCanR_off, Bool.not_true, Bool.false_eq_true, ite_false,
      show (5#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadOff,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s4.pc = e.base + BitVec.ofNat 64 16 by rw [s4_eq], BitVec.add_assoc]
    rfl
  have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
  have hs5_mem : s5.mem = e.state.mem := by rw [s5_eq, hs4_mem]
  have hs5_sp : s5.sp = e.state.sp := by rw [s5_eq, hs4_sp]
  -- Step 5: movz x16, #0x140
  have f5 : e.prog.fetchMem s5.mem s5.pc = some im5 := by
    rw [hs5_mem, show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨5, by decide⟩]
    exact dec_m5
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst im5 s5 := ⟨_, rfl⟩
  have s6_eq : s6 = { s5 with
      regs := s5.regs.write 16#5 0x140#64
      pc := e.base + BitVec.ofNat 64 24 } := by
    rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im5, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s5.pc = e.base + BitVec.ofNat 64 20 by rw [s5_eq], BitVec.add_assoc]
    rfl
  have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
  have hs6_mem : s6.mem = e.state.mem := by rw [s6_eq, hs5_mem]
  have hs6_sp : s6.sp = e.state.sp := by rw [s6_eq, hs5_sp]
  have hs6_x16 : s6.readReg64 (.gpr 16#5) = 0x140#64 := by
    rw [s6_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  -- Step 6: movk x16, #0x8, lsl #16
  have f6 : e.prog.fetchMem s6.mem s6.pc = some im6 := by
    rw [hs6_mem, show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨6, by decide⟩]
    exact dec_m6
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst im6 s6 := ⟨_, rfl⟩
  have s7_eq : s7 = { s6 with
      regs := s6.regs.write 16#5 0x80140#64
      pc := e.base + BitVec.ofNat 64 28 } := by
    rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im6, execMoveWide, Arm64.State.readReg, hs6_x16, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show s6.pc = e.base + BitVec.ofNat 64 24 by rw [s6_eq], BitVec.add_assoc]
    rfl
  have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
  have hs7_mem : s7.mem = e.state.mem := by rw [s7_eq, hs6_mem]
  have hs7_sp : s7.sp = e.state.sp := by rw [s7_eq, hs6_sp]
  have hs7_x16 : s7.readReg64 (.gpr 16#5) = 0x80140#64 := by
    rw [s7_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 16#5 _
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s7_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]
    exact hs4_x0
  -- Step 7: ldr x6, [x0, x16]
  have f7 : e.prog.fetchMem s7.mem s7.pc = some im7 := by
    rw [hs7_mem, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq], hProgM,
      fetch_word_at e.base (presetWords .mainnet) e.state.mem hLoadedM ⟨7, by decide⟩]
    exact dec_m7
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst im7 s7 := ⟨_, rfl⟩
  have hEa7 : evalAddrMode s7 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
      (addr (a.state + balancesOffset a.preset + 8), none) := by
    have hadd7 : addr a.state + 0x80140#64 = addr (a.state + balancesOffset .mainnet + 8) :=
      addr_add_nat a.state (balancesOffset .mainnet + 8)
        (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
    dsimp only [evalAddrMode, extendVal]
    rw [hs7_x0, hs7_x16, BitVec.shiftLeft_zero, hadd7, hp]
  have s8_eq : s8 = { s7 with
      regs := s7.regs.write 6#5 (BitVec.ofNat 64 (u64At m (a.state + balancesOffset a.preset + 8)))
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [im7, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa7, MemWidth.bytes, hs7_mem, hCanR_cnt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (6#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadCnt,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s7.pc = e.base + BitVec.ofNat 64 28 by rw [s7_eq]]
    rw [pc_step_eq e.base 28 (4 * tailStart a.preset) (by rw [hp]; decide)]
  have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
  have hs8_mem : s8.mem = e.state.mem := by rw [s8_eq, hs7_mem]
  have hs8_sp : s8.sp = e.state.sp := by rw [s8_eq, hs7_sp]
  have hs8_pc : s8.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) := by rw [s8_eq]
  have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s8_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 6#5)]
    exact hs7_x0
  have hs8_x3 : s8.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) := by
    rw [s8_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 6#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5), s1_eq,
        regFile_read_write_same e.state.regs 3#5 _]
  have hs8_x4 : s8.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [s8_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s2_eq,
        regFile_read_write_same s1.regs 4#5 _]
  have hs8_x5 : s8.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
    rw [s8_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 16#5), s5_eq,
        regFile_read_write_same s4.regs 5#5 _]
  have hs8_pres : ∀ k, 18 ≤ k → k ≤ 30 →
      s8.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [s8_eq]; dsimp only [argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, hne31, ite_false]
    rw [regFile_read_write_ne _ _ hne6, s7_eq, regFile_read_write_ne _ _ hne16,
        s6_eq, regFile_read_write_ne _ _ hne16, s5_eq, regFile_read_write_ne _ _ hne5,
        s4_eq, regFile_read_write_ne _ _ hne16, s3_eq, regFile_read_write_ne _ _ hne16,
        s2_eq, regFile_read_write_ne _ _ hne4, s1_eq, regFile_read_write_ne _ _ hne3]
  obtain ⟨f, tailEvs, hTailWalk, hfRet, hfX0, hfMem, hTailRd, hTailWr, hTailCl, hTailLen, hTailSp⟩ :=
    eval_tail e m a hEntCopy hAdm hProg hText hLoaded hMkEv s8 hs8_run hs8_mem hs8_sp hs8_pc
      hs8_x0 hs8_x3 hs8_x4 hs8_x5 hs8_pres
  let pfxEvs : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent im2 s2, e.mkEvent im3 s3,
     e.mkEvent im4 s4, e.mkEvent im5 s5, e.mkEvent im6 s6, e.mkEvent im7 s7]
  have hev0 : e.mkEvent i0 e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.index, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, i0, dataAccesses, hEa0, callTarget]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, e.state.sp, [⟨false, addr a.delta, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, i1, dataAccesses, hEa1, callTarget, hs1_sp]
  have hev2 : e.mkEvent im2 s2 = ⟨s2.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, im2, dataAccesses, callTarget, hs2_sp]
  have hev3 : e.mkEvent im3 s3 = ⟨s3.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, im3, dataAccesses, callTarget, hs3_sp]
  have hev4 : e.mkEvent im4 s4 =
      ⟨s4.pc, e.state.sp, [⟨false, addr (a.state + balancesOffset a.preset), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, im4, dataAccesses, hEa4, callTarget, hs4_sp]
  have hev5 : e.mkEvent im5 s5 = ⟨s5.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, im5, dataAccesses, callTarget, hs5_sp]
  have hev6 : e.mkEvent im6 s6 = ⟨s6.pc, e.state.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEv, im6, dataAccesses, callTarget, hs6_sp]
  have hev7 : e.mkEvent im7 s7 =
      ⟨s7.pc, e.state.sp, [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, im7, dataAccesses, hEa7, callTarget, hs7_sp]
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs) := by
    refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run f3 rfl rfl ?_; rw [← hs4]
    refine dwalk_flat_step hs4_run f4 rfl rfl ?_; rw [← hs5]
    refine dwalk_flat_step hs5_run f5 rfl rfl ?_; rw [← hs6]
    refine dwalk_flat_step hs6_run f6 rfl rfl ?_; rw [← hs7]
    refine dwalk_flat_step hs7_run f7 rfl rfl ?_; rw [← hs8]
    exact hTailWalk
  refine ⟨f, pfxEvs ++ tailEvs, hWalk, hfRet, hfX0, hfMem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dataBytes_append, hTailRd]
    dsimp only [pfxEvs]
    simp only [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append,
      List.filter_cons, List.filter_nil, List.filter_append, List.flatMap_append,
      expectedReads, List.append_assoc]
    rfl
  · rw [dataBytes_append, hTailWr]
    dsimp only [pfxEvs]
    simp only [dataBytes, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, List.filter_append, List.flatMap_append,
      expectedWrites]
    rfl
  · rw [calls_append, hTailCl]
    simp [pfxEvs, calls, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7]
  · rw [List.length_append, hTailLen]; rfl
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hev | hev
    · simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, BitVec.sub_self]
    · exact hTailSp ev hev

private theorem eval_minimal (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hImg : PresetImage e a.preset)
    (hAdm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hp : a.preset = .minimal) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = e.state.mem.write64 (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) ∧
      dataBytes e false evs = expectedReads e m a ∧
      dataBytes e true evs = expectedWrites e m a ∧
      calls e evs = [] ∧
      evs.length = 11 ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) := by
  have hEntCopy := hent
  rcases hImg with ⟨hProg, hText, hMkEv, hOff⟩
  have hProgN : e.prog = Arm64.Program.ofWords e.base (presetWords .minimal).toList := by
    rw [hProg, hp]
  have hLoaded : (Arm64.Program.ofWords e.base (presetWords a.preset).toList).CodeLoaded e.state.mem := by
    rw [← hProg]; exact hAdm.loaded
  have hLoadedN : (Arm64.Program.ofWords e.base (presetWords .minimal).toList).CodeLoaded e.state.mem := by
    rw [← hp]; exact hLoaded
  have hX0 : e.state.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 0 (by simp [argsList, IncreaseBalance.argsList])
  have hX1 : e.state.readReg64 (.gpr 1#5) = addr a.index := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 1 (by simp [argsList, IncreaseBalance.argsList])
  have hX2 : e.state.readReg64 (.gpr 2#5) = addr a.delta := by
    simpa [argsList, IncreaseBalance.argsList, argReg, addr] using
      hAdm.argRegs 2 (by simp [argsList, IncreaseBalance.argsList])
  have hPc0 : e.state.pc = e.base + BitVec.ofNat 64 0 := by rw [hAdm.pc, hOff]
  have hSFit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hIFit : Fits a.index 8 := hent.2.2.2.2.2.2.1
  have hDFit : Fits a.delta 8 := hent.2.2.2.2.2.2.2.2.2.1
  have hbo_fits := balancesOffset_fits a.preset
  have hCanR_idx : e.state.mem.canRead (addr a.index) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.index) fun j hj =>
      hAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIFit hj))))
  have hCanR_dlt : e.state.mem.canRead (addr a.delta) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr a.delta) fun j hj =>
      hAdm.readPerm _ (Or.inr (Or.inr (Or.inr (within_of_add hDFit hj))))
  have hCanR_off : e.state.mem.canRead (addr (a.state + balancesOffset a.preset)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + balancesOffset a.preset)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hCanR_cnt : e.state.mem.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true :=
    canRead8_of_canRead1 e.state.mem (addr (a.state + balancesOffset a.preset + 8)) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
  have hReadIdx := read64_eq_ofNat_u64At e.state.mem m hAdm.memory a.index
  have hReadDlt := read64_eq_ofNat_u64At e.state.mem m hAdm.memory a.delta
  have hReadOff := read64_eq_ofNat_u64At e.state.mem m hAdm.memory (a.state + balancesOffset a.preset)
  have hReadCnt := read64_eq_ofNat_u64At e.state.mem m hAdm.memory (a.state + balancesOffset a.preset + 8)
  -- Step 0: ldr x3, [x1]
  have f0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hPc0, show (0#64 : BitVec 64) = BitVec.ofNat 64 (4 * 0) from rfl, hProgN,
      fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨0, by decide⟩]
    exact dec_0 .minimal
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode e.state (.Offset (.gpr 1#5) 0#64) = (addr a.index, none) := by
    simp [evalAddrMode, hX1]
  have s1_eq : s1 = { e.state with
      regs := e.state.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.index))
      pc := e.base + BitVec.ofNat 64 4 } := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanR_idx, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadIdx,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  have hs1_run : s1.status = .Running := by rw [s1_eq]; exact hAdm.running
  have hs1_mem : s1.mem = e.state.mem := by rw [s1_eq]
  have hs1_sp : s1.sp = e.state.sp := by rw [s1_eq]
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [s1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]
    exact hX2
  -- Step 1: ldr x4, [x2]
  have f1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_mem, show s1.pc = e.base + BitVec.ofNat 64 (4 * 1) by rw [s1_eq], hProgN,
      fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨1, by decide⟩]
    exact dec_1 .minimal
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode s1 (.Offset (.gpr 2#5) 0#64) = (addr a.delta, none) := by
    simp [evalAddrMode, hs1_x2]
  have s2_eq : s2 = { s1 with
      regs := s1.regs.write 4#5 (BitVec.ofNat 64 (u64At m a.delta))
      pc := e.base + BitVec.ofNat 64 8 } := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa1, MemWidth.bytes, hs1_mem, hCanR_dlt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadDlt,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s1.pc = e.base + BitVec.ofNat 64 4 by rw [s1_eq], BitVec.add_assoc]
    rfl
  have hs2_run : s2.status = .Running := by rw [s2_eq]; exact hs1_run
  have hs2_mem : s2.mem = e.state.mem := by rw [s2_eq, hs1_mem]
  have hs2_sp : s2.sp = e.state.sp := by rw [s2_eq, hs1_sp]
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5), s1_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]
    exact hX0
  -- Step 2: ldr x5, [x0, #0x1138]
  have f2 : e.prog.fetchMem s2.mem s2.pc = some in2 := by
    rw [hs2_mem, show s2.pc = e.base + BitVec.ofNat 64 (4 * 2) by rw [s2_eq], hProgN,
      fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨2, by decide⟩]
    exact dec_n2
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst in2 s2 := ⟨_, rfl⟩
  have hEa2 : evalAddrMode s2 (.Offset (.gpr 0#5) 0x1138#64) =
      (addr (a.state + balancesOffset a.preset), none) := by
    have hadd2 : addr a.state + 0x1138#64 = addr (a.state + balancesOffset .minimal) :=
      addr_add_nat a.state (balancesOffset .minimal)
        (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
    dsimp only [evalAddrMode]
    rw [hs2_x0, hadd2, hp]
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 5#5 (BitVec.ofNat 64 (balancesPartOffset m a))
      pc := e.base + BitVec.ofNat 64 12 } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [in2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa2, MemWidth.bytes, hs2_mem, hCanR_off, Bool.not_true, Bool.false_eq_true, ite_false,
      show (5#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadOff,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + BitVec.ofNat 64 8 by rw [s2_eq], BitVec.add_assoc]
    rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_mem : s3.mem = e.state.mem := by rw [s3_eq, hs2_mem]
  have hs3_sp : s3.sp = e.state.sp := by rw [s3_eq, hs2_sp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]
    exact hs2_x0
  -- Step 3: ldr x6, [x0, #0x1140]
  have f3 : e.prog.fetchMem s3.mem s3.pc = some in3 := by
    rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hProgN,
      fetch_word_at e.base (presetWords .minimal) e.state.mem hLoadedN ⟨3, by decide⟩]
    exact dec_n3
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst in3 s3 := ⟨_, rfl⟩
  have hEa3 : evalAddrMode s3 (.Offset (.gpr 0#5) 0x1140#64) =
      (addr (a.state + balancesOffset a.preset + 8), none) := by
    have hadd3 : addr a.state + 0x1140#64 = addr (a.state + balancesOffset .minimal + 8) :=
      addr_add_nat a.state (balancesOffset .minimal + 8)
        (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
    dsimp only [evalAddrMode]
    rw [hs3_x0, hadd3, hp]
  have s4_eq : s4 = { s3 with
      regs := s3.regs.write 6#5 (BitVec.ofNat 64 (u64At m (a.state + balancesOffset a.preset + 8)))
      pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
    rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [in3, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa3, MemWidth.bytes, hs3_mem, hCanR_cnt, Bool.not_true, Bool.false_eq_true, ite_false,
      show (6#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hReadCnt,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s3.pc = e.base + BitVec.ofNat 64 12 by rw [s3_eq]]
    rw [pc_step_eq e.base 12 (4 * tailStart a.preset) (by rw [hp]; decide)]
  have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
  have hs4_mem : s4.mem = e.state.mem := by rw [s4_eq, hs3_mem]
  have hs4_sp : s4.sp = e.state.sp := by rw [s4_eq, hs3_sp]
  have hs4_pc : s4.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) := by rw [s4_eq]
  have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 6#5)]
    exact hs3_x0
  have hs4_x3 : s4.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 6#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s2_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5), s1_eq,
        regFile_read_write_same e.state.regs 3#5 _]
  have hs4_x4 : s4.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At m a.delta) := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 6#5), s3_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s2_eq,
        regFile_read_write_same s1.regs 4#5 _]
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (balancesPartOffset m a) := by
    rw [s4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (5#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (5#5 : BitVec 5) ≠ 6#5), s3_eq,
        regFile_read_write_same s2.regs 5#5 _]
  have hs4_pres : ∀ k, 18 ≤ k → k ≤ 30 →
      s4.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne3 : BitVec.ofNat 5 k ≠ 3#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne6 : BitVec.ofNat 5 k ≠ 6#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
    rw [s4_eq]; dsimp only [argReg, Arm64.State.readReg64]
    simp only [beq_iff_eq, hne31, ite_false]
    rw [regFile_read_write_ne _ _ hne6, s3_eq, regFile_read_write_ne _ _ hne5,
        s2_eq, regFile_read_write_ne _ _ hne4, s1_eq, regFile_read_write_ne _ _ hne3]
  obtain ⟨f, tailEvs, hTailWalk, hfRet, hfX0, hfMem, hTailRd, hTailWr, hTailCl, hTailLen, hTailSp⟩ :=
    eval_tail e m a hEntCopy hAdm hProg hText hLoaded hMkEv s4 hs4_run hs4_mem hs4_sp hs4_pc
      hs4_x0 hs4_x3 hs4_x4 hs4_x5 hs4_pres
  let pfxEvs : List Event :=
    [e.mkEvent i0 e.state, e.mkEvent i1 s1, e.mkEvent in2 s2, e.mkEvent in3 s3]
  have hev0 : e.mkEvent i0 e.state = ⟨e.state.pc, e.state.sp, [⟨false, addr a.index, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, i0, dataAccesses, hEa0, callTarget]
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, e.state.sp, [⟨false, addr a.delta, 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, i1, dataAccesses, hEa1, callTarget, hs1_sp]
  have hev2 : e.mkEvent in2 s2 =
      ⟨s2.pc, e.state.sp, [⟨false, addr (a.state + balancesOffset a.preset), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, in2, dataAccesses, hEa2, callTarget, hs2_sp]
  have hev3 : e.mkEvent in3 s3 =
      ⟨s3.pc, e.state.sp, [⟨false, addr (a.state + balancesOffset a.preset + 8), 8⟩], none⟩ := by
    rw [hMkEv]; simp [mkEv, in3, dataAccesses, hEa3, callTarget, hs3_sp]
  have hWalk : DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ tailEvs) := by
    refine dwalk_flat_step hAdm.running f0 rfl rfl ?_; rw [← hs1]
    refine dwalk_flat_step hs1_run f1 rfl rfl ?_; rw [← hs2]
    refine dwalk_flat_step hs2_run f2 rfl rfl ?_; rw [← hs3]
    refine dwalk_flat_step hs3_run f3 rfl rfl ?_; rw [← hs4]
    exact hTailWalk
  refine ⟨f, pfxEvs ++ tailEvs, hWalk, hfRet, hfX0, hfMem, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dataBytes_append, hTailRd]
    dsimp only [pfxEvs]
    simp only [dataBytes, hev0, hev1, hev2, hev3,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, List.filter_append, List.flatMap_append,
      expectedReads, List.append_assoc]
    rfl
  · rw [dataBytes_append, hTailWr]
    dsimp only [pfxEvs]
    simp only [dataBytes, hev0, hev1, hev2, hev3,
      List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_cons, List.filter_nil, List.filter_append, List.flatMap_append,
      expectedWrites]
    rfl
  · rw [calls_append, hTailCl]
    simp [pfxEvs, calls, hev0, hev1, hev2, hev3]
  · rw [List.length_append, hTailLen]; rfl
  · intro ev hev
    rw [List.mem_append] at hev
    rcases hev with hev | hev
    · simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, BitVec.sub_self]
    · exact hTailSp ev hev

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (_hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hvm : VariantMatch e a.preset) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      (project e f evs).reads = expectedReads e m a ∧
      (project e f evs).writes = expectedWrites e m a ∧
      (project e f evs).calls = [] ∧
      (project e f evs).effects = [] ∧
      (project e f evs).steps = (if a.preset = .mainnet then 15 else 11) := by
  obtain ⟨v, hv, hvp, hImg0⟩ := hvm
  have hveq : variantWords v = presetWords a.preset := variantWords_eq hv hvp
  have hImg : PresetImage e a.preset := by
    rcases hImg0 with ⟨h1, h2, h3, h4⟩
    rw [hveq] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  have hEntCopy := hent
  have hst_fit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hidx_fit : Fits a.index 8 := hent.2.2.2.2.2.2.1
  have hdlt_fit : Fits a.delta 8 := hent.2.2.2.2.2.2.2.2.2.1
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := target_fits hent
  have hnoOv : u64At m (targetBalanceAddr m a) + u64At m a.delta < 2 ^ 64 :=
    hent.2.2.2.2.2.2.2.2.2.2.2.2
  have hRes : ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      Returned e f ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = e.state.mem.write64 (addr (targetBalanceAddr m a))
        (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta)) ∧
      dataBytes e false evs = expectedReads e m a ∧
      dataBytes e true evs = expectedWrites e m a ∧
      calls e evs = [] ∧
      evs.length = (if a.preset = .mainnet then 15 else 11) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat = 0) := by
    cases hp : a.preset
    · simpa [hp] using eval_mainnet e m a hEntCopy hImg hadm hp
    · simpa [hp] using eval_minimal e m a hEntCopy hImg hadm hp
  obtain ⟨f, evs, hWalk, hRet, hfX0, hfMem, hRd, hWr, hCl, hLen, hSpAll⟩ := hRes
  refine ⟨f, evs, hWalk, ?_, hRet, hRd, hWr, hCl, rfl, hLen⟩
  refine
    { result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := fun hne => False.elim (hne (by change (f.readReg64 (argReg 0)).toNat = 0; rw [show argReg 0 = .gpr 0#5 from rfl, hfX0]; rfl))
      noFailedEffects := fun hne => False.elim (hne (by change (f.readReg64 (argReg 0)).toNat = 0; rw [show argReg 0 = .gpr 0#5 from rfl, hfX0]; rfl))
      calls := fun c hc => by change c ∈ calls e evs at hc; rw [hCl] at hc; cases hc
      stack := stackUse_le_of_all e evs 0 fun ev hev => Nat.le_of_eq (hSpAll ev hev)
      steps := by
        change evs.length ≤ stepBound m a
        rw [hLen]; cases hpa : a.preset <;> simp [stepBound, hpa]
      effects := rfl }
  · -- result
    refine ⟨by change (f.readReg64 (argReg 0)).toNat = Status.OK; rw [show argReg 0 = .gpr 0#5 from rfl, hfX0]; rfl, ?_, ?_⟩
    · obtain ⟨s', hexp, hsz', hval⟩ := expectedState_ok hEntCopy.2.2.2.2.2.2.2.1 hnoOv
      refine ⟨s', hexp, hsz', fun i hi => ?_⟩
      have hbc : i < balancesCount m a := hsz' ▸ hi
      have hfit_i : Fits (balanceAddr m a i) 8 := by
        have := hEntCopy.2.2.2.2.1
        unfold Fits balanceAddr at *; omega
      rw [hval i hi]
      by_cases heq : i = u64At m a.index
      · subst heq
        simp only [↓reduceIte]
        refine ⟨hnoOv, ?_⟩
        change u64At f.mem.read8 (balanceAddr m a (u64At m a.index)) =
          u64At m (targetBalanceAddr m a) + u64At m a.delta
        rw [hfMem]
        change u64At (fun p => (e.state.mem.write64 (addr (targetBalanceAddr m a))
          (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) + u64At m a.delta))).read8 p)
          (targetBalanceAddr m a) = _
        rw [readLE_write64 e.state.mem (targetBalanceAddr m a) _ hbal_fit,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnoOv]
      · simp only [heq, ↓reduceIte]
        have hlt_bal : u64At m (balanceAddr m a i) < 2 ^ 64 := IncreaseBalance.u64At_lt m _
        refine ⟨hlt_bal, ?_⟩
        apply u64At_eq_of_agree
        intro j hj
        have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (balanceAddr m a i + j)) := by
          apply target_apart_other_balance hEntCopy heq
          have hlt2 : balanceAddr m a i + j < 2 ^ 64 := by unfold Fits at hfit_i; omega
          unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
        change f.mem.read8 (addr (balanceAddr m a i + j)) = m (addr (balanceAddr m a i + j))
        rw [hfMem, read8_write64_outside e.state.mem (targetBalanceAddr m a) hbal_fit _ _ hnw,
          hadm.memory]
    · intro i hi
      have hnw : ¬Within (targetBalanceAddr m a) 8 (addr (a.state + i)) := by
        intro hw
        apply target_apart_fixed hEntCopy hw
        have hlt2 : a.state + i < 2 ^ 64 := by unfold Fits at hst_fit; omega
        unfold Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]; omega
      change f.mem.read8 (addr (a.state + i)) = m (addr (a.state + i))
      rw [hfMem, read8_write64_outside e.state.mem (targetBalanceAddr m a) hbal_fit _ _ hnw,
        hadm.memory]
  · -- writes
    intro p hp
    change p ∈ dataBytes e true evs at hp
    rw [hWr] at hp
    simp only [expectedWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨⟨j, hj, rfl⟩, _⟩
    left; exact within_of_add hbal_fit hj
  · -- reads
    intro p hp
    change p ∈ dataBytes e false evs at hp
    rw [hRd] at hp
    simp only [expectedReads, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨(((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩, _⟩
    · left; right; right; left; exact within_of_add hidx_fit hj
    · left; right; right; right; exact within_of_add hdlt_fit hj
    · left; left
      have hbf := balancesOffset_fits a.preset
      exact within_of_le_add (by omega) (by omega) hst_fit hj
    · left; left
      have hbf := balancesOffset_fits a.preset
      exact within_of_le_add (by omega) (by omega) hst_fit hj
    · right; left; exact within_of_add hbal_fit hj
  · -- unchanged
    intro p hnw _ _
    change f.mem.read8 p = m p
    rw [hfMem, read8_write64_outside e.state.mem (targetBalanceAddr m a) hbal_fit _ p hnw,
      hadm.memory]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨⟨hfix, hadm⟩, hvm⟩
  obtain ⟨f, evs, hwalk, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm hvm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ hent1 hent2
    ⟨⟨hfix1, hadm1⟩, hvm1⟩ ⟨⟨hfix2, hadm2⟩, hvm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨f₁', evs₁', hw₁', _, _, hrds₁, hwrs₁, hcls₁, heff₁, hstp₁⟩ :=
    eval_fn e₁ m₁ a hent1 hfix1 hadm1 hvm1
  obtain ⟨f₂', evs₂', hw₂', _, _, hrds₂, hwrs₂, hcls₂, heff₂, hstp₂⟩ :=
    eval_fn e₂ m₂ a hent2 hfix2 hadm2 hvm2
  rcases hex1 with ⟨evs₁, hw₁, hproj₁⟩
  rcases hex2 with ⟨evs₂, hw₂, hproj₂⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₁' hw₁
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw₂' hw₂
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
    have hbf := balancesOffset_fits a.preset
    have hwin := within_of_le_add (a := a.state) (n := beaconStateMinBytes a.preset)
      (b := a.state + balancesOffset a.preset) (k := 8) (by omega) (by omega) hent1.2.1 hj
    rw [addr_add_nat (a.state + balancesOffset a.preset) j (by have := hent1.2.1; unfold Fits at *; omega)] at hwin
    exact hnonsec _ (Or.inl hwin) (by dsimp [spec]; exact not_false)
  have htgt_eq : targetBalanceAddr m₁ a = targetBalanceAddr m₂ a := by
    simp only [targetBalanceAddr, balanceAddr, hidx_eq, hbo_eq]
  have hpf := pubFilter_eq hpub
  rw [hproj₁, hproj₂, hrds₁, hrds₂, hwrs₁, hwrs₂, hcls₁, hcls₂, heff₁, heff₂, hstp₁, hstp₂]
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · simp only [expectedReads, htgt_eq, hpf]
  · simp only [expectedWrites, htgt_eq, hpf]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  let a : Args := ⟨.minimal, 0x100000, 0x180000, 0x200000⟩
  let base : BitVec 64 := 0x400000#64
  let sp : BitVec 64 := 0x500000#64
  let prog := Arm64.Program.ofWords base words1.toList
  let codeMem := mkCodeMem base prog
  let mem : Arm64.Memory :=
    { cells := fun p =>
        if p = 0x101138#64 then some (some Perm.rw, 0x00#8)
        else if p = 0x101139#64 then some (some Perm.rw, 0x20#8)
        else if p = 0x101140#64 then some (some Perm.rw, 0x01#8)
        else if (0x100000 ≤ p.toNat ∧ p.toNat < 0x102008) ∨
                (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
                (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) then
          some (some Perm.rw, 0#8)
        else codeMem.cells p }
  let regs : RegFile :=
    ((((default : RegFile).write 0#5 (addr a.state)).write 1#5 (addr a.index)).write 2#5 (addr a.delta))
  let s : Arm64.State :=
    { regs := regs
      sp := sp
      pc := base
      pstate := PState.ofBits4 0#4
      mem := mem
      status := .Running }
  let e : Env :=
    { state := s
      prog := prog
      base := base
      textBytes := 44
      calleeName := fun _ => ""
      mkEvent := mkEv
      stackBytes := 0
      entryOffset := 0 }
  have hCodeLoad : prog.CodeLoaded codeMem :=
    mkCodeMem_codeLoaded base words1 (by decide) (by decide)
  have hLoaded : prog.CodeLoaded mem := by
    unfold Arm64.Program.CodeLoaded at hCodeLoad ⊢
    obtain ⟨hal, hfit, hbytes⟩ := hCodeLoad
    refine ⟨hal, hfit, fun i hi => ?_⟩
    have hlen : prog.code.length = 44 := by
      simpa [prog] using (ofWords_code_length base words1.toList).trans (by decide)
    have hi44 : i < 44 := by rw [hlen] at hi; exact hi
    have haddr : (prog.base + BitVec.ofNat 64 i).toNat = 0x400000 + i := by
      change (0x400000#64 + BitVec.ofNat 64 i).toNat = 0x400000 + i
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : 0x400000 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 0x400000 + i < 2 ^ 64)]
    have hne1 : prog.base + BitVec.ofNat 64 i ≠ 0x101138#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hne2 : prog.base + BitVec.ofNat 64 i ≠ 0x101139#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hne3 : prog.base + BitVec.ofNat 64 i ≠ 0x101140#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; simp only [BitVec.toNat_ofNat] at this; omega
    have hnotData : ¬((0x100000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x102008) ∨
        (0x180000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x180008) ∨
        (0x200000 ≤ (prog.base + BitVec.ofNat 64 i).toNat ∧
        (prog.base + BitVec.ofNat 64 i).toNat < 0x200008)) := by
      rw [haddr]; omega
    have hcell : mem.cells (prog.base + BitVec.ofNat 64 i) =
        codeMem.cells (prog.base + BitVec.ofNat 64 i) := by
      dsimp only [mem]
      simp only [hne1, hne2, hne3, hnotData, ite_false]
    change mem.read8 _ = prog.code[i] ∧ mem.perm _ = some Perm.rx ∧ mem.isLazyFree _ = false
    simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
    exact hbytes i hi
  have hbo : balancesPartOffset mem.read8 a = 0x2000 := by
    unfold balancesPartOffset balancesOffset a
    decide
  have hcnt : balancesCount mem.read8 a = 1 := by
    unfold balancesCount balancesOffset a
    decide
  have hidx : u64At mem.read8 a.index = 0 := by
    unfold u64At a; decide
  have hdlt : u64At mem.read8 a.delta = 0 := by
    unfold u64At a; decide
  have hbal0 : u64At mem.read8 (targetBalanceAddr mem.read8 a) = 0 := by
    unfold targetBalanceAddr balanceAddr
    rw [hbo, hidx]
    unfold u64At a; decide
  refine ⟨e, fun p => mem.read8 p, a, ?_, ⟨⟨⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl, rfl⟩, ?_⟩, ⟨⟨none, .minimal, some .phase0, 1⟩, by decide, rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  · refine ⟨by decide, by unfold Fits a beaconStateMinBytes; decide,
      by rw [hbo], by rw [hbo]; unfold beaconStateMinBytes a; decide,
      by rw [hbo, hcnt]; unfold Fits a; decide,
      by decide, by unfold Fits a; decide,
      by rw [hidx, hcnt]; omega,
      by decide, by unfold Fits a; decide,
      Or.inl (by rw [hbo, hcnt]; unfold a; decide),
      Or.inl (by rw [hbo, hcnt]; unfold a; decide),
      by rw [hbal0, hdlt]; decide⟩
  · refine
      { loaded := hLoaded
        placed := by change (0x400000#64 : BitVec 64).toNat + 44 ≤ 2 ^ 64; decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := fun i hi => by
          have hi3 : i < 3 := hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
            simp [e, s, regs, argReg, argsList, IncreaseBalance.argsList, a, Arm64.State.readReg64,
              Arm64.RegFile.write, Arm64.RegFile.read]
        argFit := fun x hx => by
          simp [argsList, IncreaseBalance.argsList, a] at hx
          rcases hx with rfl | rfl | rfl <;> decide
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        dataApart := fun p hw hc => by
          change Within (targetBalanceAddr mem.read8 a) 8 p at hw
          rw [targetBalanceAddr, balanceAddr, hbo, hidx] at hw
          dsimp only [a] at hw
          unfold Within at hw
          change 0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + 44 at hc
          omega
        stackPerm := fun p hp => by
          simp [Lantern.Proofs.ARM64.Contract.stack, e, s, sp] at hp; omega
        readPerm := fun p hp => by
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102008) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := by
            rcases hp with h | h | h | h
            · dsimp only [a, beaconStateMinBytes] at h; unfold Within at h; exact Or.inl (by omega)
            · rw [hbo, hcnt] at h; dsimp only [a] at h; unfold Within at h; exact Or.inl (by omega)
            · dsimp only [a] at h; unfold Within at h; exact Or.inr (Or.inl (by omega))
            · dsimp only [a] at h; unfold Within at h; exact Or.inr (Or.inr (by omega))
          have hperm_rw : mem.perm p = some Perm.rw ∧ mem.isLazyFree p = false := by
            dsimp only [mem, Arm64.Memory.perm, Arm64.Memory.isLazyFree]
            by_cases h1 : p = 0x101138#64
            · simp [h1, Perm.rw]; rfl
            · by_cases h2 : p = 0x101139#64
              · simp [h2, Perm.rw]; rfl
              · by_cases h3 : p = 0x101140#64
                · simp [h3, Perm.rw]; rfl
                · simp [h1, h2, h3, hcond, Perm.rw]; rfl
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, e, s]
          rw [hperm_rw.1, hperm_rw.2]; decide
        writePerm := fun p hw => by
          rw [show (spec.writable mem.read8 a p) = Within (targetBalanceAddr mem.read8 a) 8 p from rfl,
            targetBalanceAddr, balanceAddr, hbo, hidx] at hw
          dsimp only [a] at hw
          unfold Within at hw
          have hcond : (0x100000 ≤ p.toNat ∧ p.toNat < 0x102008) ∨
              (0x180000 ≤ p.toNat ∧ p.toNat < 0x180008) ∨
              (0x200000 ≤ p.toNat ∧ p.toNat < 0x200008) := Or.inl (by omega)
          have hne1 : p ≠ 0x101138#64 := by intro h; subst h; revert hw; decide
          have hne2 : p ≠ 0x101139#64 := by intro h; subst h; revert hw; decide
          have hne3 : p ≠ 0x101140#64 := by intro h; subst h; revert hw; decide
          have hcell : mem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [mem]
            simp only [hne1, hne2, hne3, hcond, ite_false, ite_true]
          dsimp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, e, s]
          rw [hcell]; decide }

end Lantern.ARM64.lantern_increase_balance
