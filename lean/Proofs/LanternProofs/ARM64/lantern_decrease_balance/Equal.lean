import LanternReference.SaturatingSub
import LanternReference.DecreaseBalance
import LanternModels.ARM64.lantern_saturating_subImage
import LanternModels.ARM64.lantern_decrease_balanceImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_saturating_sub.Equal

/-!
ARM64 (`Armv8.0-A`, AAPCS64) `equal`, `publicTrace`, and `nonVacuity`
proofs for `lantern_decrease_balance` (`<fork>.o`, all 8 forks × `mainnet`/`minimal`),
composing `Lantern.ARM64.lantern_saturating_sub.equal` across the
`bl lantern_saturating_sub` call.
-/
namespace Lantern.Proofs.ARM64.lantern_decrease_balance

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_decrease_balance
open Lantern.Reference
open Lantern.Reference.DecreaseBalance
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.DecreaseBalance.spec

def argsList (a : Args) : List Nat :=
  Lantern.Reference.DecreaseBalance.argsList a

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  match a.preset with
  | .mainnet => 23
  | .minimal => 19

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def presetWords : Preset → Array (BitVec 32)
  | .mainnet => words0
  | .minimal => words1

def tailStart : Preset → Nat
  | .mainnet => 9
  | .minimal => 5

def callIdx (p : Preset) : Nat := tailStart p + 4

def callOff (p : Preset) : Nat := 4 * callIdx p

def linkedArr (p : Preset) (base calleeBase : BitVec 64) : Array (BitVec 32) :=
  (presetWords p).setIfInBounds (callIdx p) (blWord (callImm (base + BitVec.ofNat 64 (callOff p)) calleeBase))

def linkedWords (p : Preset) (base calleeBase : BitVec 64) : List (BitVec 32) :=
  (linkedArr p base calleeBase).toList

def HasCalleePreset (e : Contract.Env) (p : Preset) : Prop :=
  e.textBytes = 4 * (presetWords p).size ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  ∃ calleeBase : BitVec 64,
    e.prog = Arm64.Program.ofWords e.base (linkedWords p e.base calleeBase) ∧
    CallReach (e.base + BitVec.ofNat 64 (callOff p)) calleeBase ∧
    e.calleeName calleeBase = "lantern_saturating_sub" ∧
    (Arm64.Program.ofWords calleeBase
      Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).CodeLoaded e.state.mem ∧
    (∀ q, Within calleeBase.toNat 28 q → ¬stack e q)

def fixEnv (e : Contract.Env) : Prop :=
  ∃ p : Preset, HasCalleePreset e p

def machine : Lantern.Contract.Machine Args :=
  let base := Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv
  { base with admissible := fun e m a => base.admissible e m a ∧ HasCalleePreset e a.preset }

private theorem presetWords_size (p : Preset) :
    (presetWords p).size = tailStart p + 7 := by
  cases p <;> decide

private theorem linkedArr_size (p : Preset) (base calleeBase : BitVec 64) :
    (linkedArr p base calleeBase).size = tailStart p + 7 := by
  unfold linkedArr
  rw [Array.size_setIfInBounds, presetWords_size]

private theorem linkedWords_len (p : Preset) (base calleeBase : BitVec 64) :
    (linkedWords p base calleeBase).length = tailStart p + 7 := by
  unfold linkedWords
  rw [Array.length_toList, linkedArr_size]

private theorem linkedArr_ne_call (p : Preset) (base calleeBase : BitVec 64)
    (k : Nat) (hk : k < tailStart p + 7) (hne : k ≠ callIdx p) :
    (linkedArr p base calleeBase)[k]'(by rw [linkedArr_size]; exact hk) =
      (presetWords p)[k]'(by rw [presetWords_size]; exact hk) := by
  have hlt : k < (presetWords p).size := by rw [presetWords_size]; exact hk
  simp [linkedArr, hlt, hne.symm]

private theorem linkedArr_at_call (p : Preset) (base calleeBase : BitVec 64) :
    (linkedArr p base calleeBase)[callIdx p]'(by rw [linkedArr_size]; simp [callIdx]) =
      blWord (callImm (base + BitVec.ofNat 64 (callOff p)) calleeBase) := by
  simp [linkedArr]

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64))
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 1#5) 0#64)

private def im3 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x138#16 0
private def im4 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im5 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)
private def im6 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 16#5) 0x140#16 0
private def im7 : Arm64.Instr := .moveWide .W64 .MOVK (.gpr 16#5) 0x8#16 16
private def im8 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0)

private def in3 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 0#5) 0x1138#64)
private def in4 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 5#5) (.Offset (.gpr 0#5) 0x1140#64)

private def it0 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 4#5) (.gpr 0#5) (.gpr 4#5) .LSL 0
private def it1 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 4#5) (.gpr 3#5) .LSL 3
private def it2 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0
private def it3 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 0#5) .LSL 0
private def it5 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 16#64)
private def it6 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_0 (p : Preset) :
    Arm64.decode ((presetWords p)[0]!) = some i0 := by
  cases p <;> decide
private theorem dec_1 (p : Preset) :
    Arm64.decode ((presetWords p)[1]!) = some i1 := by
  cases p <;> decide
private theorem dec_2 (p : Preset) :
    Arm64.decode ((presetWords p)[2]!) = some i2 := by
  cases p <;> decide

private theorem dec_m3 : Arm64.decode (words0[3]!) = some im3 := by decide
private theorem dec_m4 : Arm64.decode (words0[4]!) = some im4 := by decide
private theorem dec_m5 : Arm64.decode (words0[5]!) = some im5 := by decide
private theorem dec_m6 : Arm64.decode (words0[6]!) = some im6 := by decide
private theorem dec_m7 : Arm64.decode (words0[7]!) = some im7 := by decide
private theorem dec_m8 : Arm64.decode (words0[8]!) = some im8 := by decide

private theorem dec_n3 : Arm64.decode (words1[3]!) = some in3 := by decide
private theorem dec_n4 : Arm64.decode (words1[4]!) = some in4 := by decide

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
private theorem dec_t5 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 5]'(by rw [presetWords_size]; omega)) = some it5 := by
  cases p <;> decide
private theorem dec_t6 (p : Preset) :
    Arm64.decode ((presetWords p)[tailStart p + 6]'(by rw [presetWords_size]; omega)) = some it6 := by
  cases p <;> decide

private theorem blWord_top (imm : BitVec 26) :
    blWord imm &&& 0xfc000000#32 = 0x94000000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [blWord, BitVec.getLsbD_and, BitVec.getLsbD_append]
  have hsplit : k < 26 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 := by omega
  rcases hsplit with hlt | rfl | rfl | rfl | rfl | rfl | rfl
  · have hf : (0xfc000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    have hf2 : (0x94000000#32 : BitVec 32).getLsbD k = false := by revert hlt; revert k; decide
    rw [hf, hf2, Bool.and_false]
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  · rw [ite_eq_right (fun h => absurd h (by omega))]; decide

private theorem blWord_mask_ne (imm : BitVec 26) (mask val : BitVec 32)
    (h : ((0x94000000#32 &&& (mask &&& 0xfc000000#32)) == (val &&& (mask &&& 0xfc000000#32))) = false) :
    (blWord imm &&& mask == val) = false := by
  apply Bool.eq_false_iff.mpr
  intro heq
  have h1 := congrArg (· &&& (mask &&& 0xfc000000#32)) (beq_iff_eq.mp heq)
  have h2 : (blWord imm &&& mask) &&& (mask &&& 0xfc000000#32) =
      (blWord imm &&& 0xfc000000#32) &&& (mask &&& 0xfc000000#32) := by
    apply BitVec.eq_of_getLsbD_eq; intro k _
    simp [BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  rw [h2, blWord_top] at h1
  exact Bool.false_ne_true (h.symm.trans (beq_iff_eq.mpr h1))

private theorem decode_blWord (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  have hget31 : (blWord imm).getLsbD 31 = true := by
    simp only [blWord, BitVec.getLsbD_append]
    rw [ite_eq_right (fun h => absurd h (by omega))]; decide
  have hextr : (blWord imm).extractLsb' 0 26 = imm := by
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [blWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hk]
  have htop : (blWord imm &&& 0x7c000000#32 == 0x14000000#32) = true := by
    apply beq_iff_eq.mpr
    have h1 := congrArg (· &&& 0x7c000000#32) (blWord_top imm)
    have h2 : (blWord imm &&& 0xfc000000#32) &&& 0x7c000000#32 = blWord imm &&& 0x7c000000#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro k hk
      simp only [BitVec.getLsbD_and]
      have hmask : ∀ j : Nat, j < 32 →
          ((0xfc000000#32 : BitVec 32).getLsbD j && (0x7c000000#32 : BitVec 32).getLsbD j) =
            (0x7c000000#32 : BitVec 32).getLsbD j := by decide
      rw [Bool.and_assoc, hmask k hk]
    rw [h2] at h1; exact h1.trans (by decide)
  have h6 := blWord_mask_ne imm 0xffffffff#32 0xd503201f#32 (by decide)
  have h11 := blWord_mask_ne imm 0xffe0001f#32 0xd4000001#32 (by decide)
  have h12 := blWord_mask_ne imm 0xffe0001f#32 0xd4200000#32 (by decide)
  have h13 := blWord_mask_ne imm 0xfffff01f#32 0xd503201f#32 (by decide)
  have h14 : (blWord imm &&& 0xffff0000#32 == 0#32 && blWord imm != 0#32) = false := by
    rw [blWord_mask_ne imm 0xffff0000#32 0#32 (by decide), Bool.false_and]
  have h15 := blWord_mask_ne imm 0xffffffe0#32 0xd50b7420#32 (by decide)
  have h16 := blWord_mask_ne imm 0x1f000000#32 0x10000000#32 (by decide)
  have h17 := blWord_mask_ne imm 0x1f800000#32 0x11000000#32 (by decide)
  have h18 := blWord_mask_ne imm 0x1f800000#32 0x12000000#32 (by decide)
  have h19 := blWord_mask_ne imm 0x1f800000#32 0x12800000#32 (by decide)
  have h20 := blWord_mask_ne imm 0x1f800000#32 0x13000000#32 (by decide)
  have h21 := blWord_mask_ne imm 0x7f800000#32 0x13800000#32 (by decide)
  have h00 : (blWord imm == 0xd503201f#32) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have h0' := congrArg (· &&& 0xffffffff#32) (beq_iff_eq.mp heq)
    have : (blWord imm &&& 0xffffffff#32 == 0xd503201f#32) = true := beq_iff_eq.mpr (by simpa using h0')
    rw [h6] at this; exact Bool.false_ne_true this
  unfold decode
  simp only [htop, h00, h11, h12, h13, h14, h15,
    h16, h17, h18, h19, h20, h21, Bool.false_eq_true, ↓reduceIte, hget31, hextr]

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem dwalk_compose_call_rel {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk1 mk2 : Arm64.Instr → Arm64.State → Event}
    (hmk_acc : ∀ i s, (mk2 i s).accesses = (mk1 i s).accesses)
    (hmk_low : ∀ i s, (mk2 i s).low = (mk1 i s).low)
    (hmk_tgt : ∀ i s, (mk1 i s).target = none → (mk2 i s).target = none)
    {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1) mk1 d s t evs →
      (∀ ev ∈ evs, ev.target = none) →
      DWalk (Arm64.Program.ofWords base2 w2) mk2 (k - 1) t f_final evs_after →
      ∃ evs',
        DWalk (Arm64.Program.ofWords base2 w2) mk2 (d + k) s f_final (evs' ++ evs_after) ∧
        evs'.length = evs.length ∧
        evs'.flatMap Event.accesses = evs.flatMap Event.accesses ∧
        (∀ ev ∈ evs', ev.target = none) ∧
        evs'.map Event.low = evs.map Event.low
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    refine ⟨[mk2 inst s], ?_, rfl, ?_, ?_, ?_⟩
    · dsimp only [List.singleton_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_ret (0 + k) hisret, heval]
      simpa [Nat.zero_add] using hafter
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hmk_acc]
    · intro ev hev; simp only [List.mem_singleton] at hev; subst hev
      exact hmk_tgt _ _ (htgt _ (List.mem_singleton_self _))
    · simp only [List.map_cons, List.map_nil, hmk_low]
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, htgt, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    have heval : ∀ instr, (Arm64.Program.ofWords base2 w2).evalInst instr s =
        (Arm64.Program.ofWords base1 w1).evalInst instr s := fun _ => rfl
    have htgt_rest : ∀ ev : Event, ev ∈ _ → ev.target = none := fun ev hev => htgt ev (List.mem_cons_of_mem _ hev)
    obtain ⟨evs', hw', hlen', hacc', htgt', hlow'⟩ :=
      dwalk_compose_call_rel hmk_acc hmk_low hmk_tgt hk hrest htgt_rest hafter
    refine ⟨mk2 inst s :: evs', ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [List.cons_append]
      refine .step hrun hfetch2 (fun h => by omega) ?_
      rw [depthAfter_shift _ d k hinner, heval]
      exact hw'
    · simp only [List.length_cons, hlen']
    · simp only [List.flatMap_cons, hmk_acc, hacc']
    · intro ev hev; simp only [List.mem_cons] at hev
      rcases hev with rfl | hev'
      · exact hmk_tgt _ _ (htgt _ List.mem_cons_self)
      · exact htgt' ev hev'
    · simp only [List.map_cons, hmk_low, hlow']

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
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (a.state + balancesOffset a.preset + 8) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr (targetBalanceAddr m a) + BitVec.ofNat 64 j) ++
   ((List.range 8).map fun j => addr a.delta + BitVec.ofNat 64 j)).filter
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

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem read64_eq_ofNat_u64At (mem : Arm64.Memory) (m : Lantern.Reference.Memory)
    (hm : ∀ p, mem.read8 p = m p) (a : Nat) :
    mem.read64 (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At mem m hm a, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (DecreaseBalance.u64At_lt m a)]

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

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (a : BitVec 64) (n : Nat) :
    m1.canRead a n = true → m2.canRead a n = true := by
  have hall : ∀ (f : Option Perm → Bool) (base : BitVec 64) (k : Nat),
      m2.allPerm f base k = m1.allPerm f base k := by
    intro f base k
    induction k generalizing base with
    | zero => rfl
    | succ k ih => simp [Arm64.Memory.allPerm, hp, ih]
  have hallL : ∀ (base : BitVec 64) (k : Nat),
      m1.allNoLazyFree base k = true → m2.allNoLazyFree base k = true := by
    intro base k h1
    induction k generalizing base with
    | zero => rfl
    | succ k ih =>
      simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h1 ⊢
      exact ⟨hl base h1.1, ih (base + 1#64) h1.2⟩
  intro h1
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h1 ⊢
  exact ⟨(hall _ _ _).trans h1.1, hallL a n h1.2⟩

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (h : prog.CodeLoaded m1)
    (hr : ∀ (i : Nat), i < prog.code.length →
      m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at h ⊢
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  have hpt := h.2.2 i hi
  exact ⟨(hr i hi).trans hpt.1, (hp _).trans hpt.2.1, hl _ hpt.2.2⟩

private theorem read8_write64_ne_of_forall (m : Arm64.Memory) (a v p : BitVec 64)
    (h : ∀ k < 8, p ≠ a + BitVec.ofNat 64 k) :
    (m.write64 a v).read8 p = m.read8 p := by
  have hb : ∀ (j : Nat), j < 8 → p ≠ a + BitVec.ofNat 64 j := h
  simp only [Arm64.Memory.write64, BitVec.add_zero]
  rw [read8_write8_ne _ _ (hb 7 (by omega)), read8_write8_ne _ _ (hb 6 (by omega)),
    read8_write8_ne _ _ (hb 5 (by omega)), read8_write8_ne _ _ (hb 4 (by omega)),
    read8_write8_ne _ _ (hb 3 (by omega)), read8_write8_ne _ _ (hb 2 (by omega)),
    read8_write8_ne _ _ (hb 1 (by omega)), read8_write8_ne _ _ (by simpa using hb 0 (by omega))]

private theorem pack_extractLsb8 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  have hi64 : i < 64 := by omega
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi64]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 16 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 24 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 32 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 40 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 48 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 56 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi64]

private theorem read64_write64 (m : Arm64.Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  unfold Arm64.Memory.read64; dsimp only
  have hb : ∀ (j : Nat), j < 8 →
      (m.write64 a v).read8 (a + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
    intro j hj
    have hneq : ∀ k : Nat, k < 8 → k ≠ j → a + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k := by
      intro k hk hne heq
      have hsub : BitVec.ofNat 64 j = BitVec.ofNat 64 k := by
        rw [← BitVec.add_sub_cancel (BitVec.ofNat 64 j) a, BitVec.add_comm (BitVec.ofNat 64 j) a, heq,
          BitVec.add_comm a (BitVec.ofNat 64 k), BitVec.add_sub_cancel]
      have hnat := congrArg BitVec.toNat hsub
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnat
      exact hne hnat.symm
    simp only [Arm64.Memory.write64, BitVec.add_zero]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [BitVec.add_zero,
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_ne _ _ (by simp),
        read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 2 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 3 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 4 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 5 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)),
        read8_write8_ne _ _ (hneq 6 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_ne _ _ (hneq 7 (by omega) (by omega)), read8_write8_eq]
    · rw [read8_write8_eq]
  have h0 : (m.write64 a v).read8 (a + 0#64) = v.extractLsb' 0 8 := by simpa using hb 0 (by omega)
  rw [h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact pack_extractLsb8 v

private theorem sub_sub_16_toNat (sp : BitVec 64) : (sp - (sp - 16#64)).toNat = 16 := by bv_omega
private theorem sub_self_toNat (sp : BitVec 64) : (sp - sp).toNat = 0 := by bv_omega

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

private theorem readLE_eq_of_pointwise (m1 m2 : Lantern.Reference.Memory) (a k : Nat)
    (h : ∀ j < k, m1 (addr (a + j)) = m2 (addr (a + j))) :
    readLE m1 a k = readLE m2 a k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have hb : byteAt m1 a = byteAt m2 a := by simpa [byteAt] using h 0 (by omega)
    have htail := ih (a + 1) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h (j + 1) (by omega)
    rw [hb, htail]

/-! ## Callee `lantern_saturating_sub` DWalk uniqueness helper -/

private def ci0 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 0#5) 0#64)
private def ci1 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 1#5) 0#64)
private def ci2 : Arm64.Instr := .addSubShift .W64 .SUBS (.gpr 5#5) (.gpr 3#5) (.gpr 4#5) .LSL 0
private def ci3 : Arm64.Instr := .condSelect .W64 .CSEL (.gpr 5#5) (.gpr 5#5) .xzr .HI
private def ci4 : Arm64.Instr := .str .X64 (.gpr 5#5) (.Offset (.gpr 2#5) 0#64)
private def ci5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def ci6 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec_ci0 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[0]!) = some ci0 := by decide
private theorem dec_ci1 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[1]!) = some ci1 := by decide
private theorem dec_ci2 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[2]!) = some ci2 := by decide
private theorem dec_ci3 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[3]!) = some ci3 := by decide
private theorem dec_ci4 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[4]!) = some ci4 := by decide
private theorem dec_ci5 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[5]!) = some ci5 := by decide
private theorem dec_ci6 : Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[6]!) = some ci6 := by decide

private theorem subs_csel_hi (a b : BitVec 64) :
    (if ConditionHolds .HI (AddWithCarry64 a (~~~b) true).2 then a - b else 0#64) =
      BitVec.ofNat 64 (a.toNat - b.toNat) := by
  let sum : BitVec 65 := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt
  have hb := b.isLt
  have husum : sum.toNat = 2 ^ 64 + a.toNat - b.toNat := by
    dsimp [sum]; simp only [BitVec.toNat_setWidth]; simp [hnot]; omega
  have htrunc : sum.setWidth 64 = a - b := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, husum, BitVec.toNat_sub]; omega
  have hmsb : sum.msb = decide (b.toNat ≤ a.toNat) := by
    rw [BitVec.msb_eq_decide, husum]
    by_cases hle : b.toNat ≤ a.toNat <;> simp [hle] <;> omega
  change (if (sum.msb && !(sum.setWidth 64 == 0#64)) then a - b else 0#64) = BitVec.ofNat 64 (a.toNat - b.toNat)
  rw [htrunc, hmsb]
  by_cases hlt : b.toNat < a.toNat
  · have hle : b.toNat ≤ a.toNat := by omega
    have hne : a - b ≠ 0#64 := by
      intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat] at ht
      omega
    simp [hle, hne]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · by_cases heq : a = b
    · subst heq; simp [BitVec.sub_self, Nat.sub_self]
    · have hnle : ¬(b.toNat ≤ a.toNat) := fun hle => heq (BitVec.eq_of_toNat_eq (by omega))
      have hzero : a.toNat - b.toNat = 0 := by omega
      simp [hnle, hzero]

private theorem read64_eq_of_agree {m1 m2 : Arm64.Memory} (b : Nat)
    (h : ∀ j < 8, m1.read8 (addr b + BitVec.ofNat 64 j) = m2.read8 (addr b + BitVec.ofNat 64 j)) :
    m1.read64 (addr b) = m2.read64 (addr b) := by
  unfold Arm64.Memory.read64; dsimp only
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h 0 (by omega),
      show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h 1 (by omega),
      show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h 2 (by omega),
      show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h 3 (by omega),
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h 4 (by omega),
      show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h 5 (by omega),
      show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h 6 (by omega),
      show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h 7 (by omega)]

private theorem step_subs (prog : Arm64.Program) (s : Arm64.State) (rd rn rm : BitVec 5) :
    prog.evalInst (.addSubShift .W64 .SUBS (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      { (s.writeReg64 (.gpr rd) (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).1) with
        pstate := (AddWithCarry64 (s.readReg64 (.gpr rn)) (~~~(s.readReg64 (.gpr rm))) true).2
        pc := s.pc + 4#64 } := by
  simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, execAddSubShift, shiftVal, shift64,
    evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPState,
    Arm64.State.advancePC, ↓reduceIte, Nat.zero_mod, BitVec.shiftLeft_zero]
  rfl

private theorem step_csel_hi_xzr (prog : Arm64.Program) (s : Arm64.State) (rd rn : BitVec 5) :
    prog.evalInst (.condSelect .W64 .CSEL (.gpr rd) (.gpr rn) .xzr .HI) s =
      { s.writeReg64 (.gpr rd) (if ConditionHolds .HI s.pstate then s.readReg64 (.gpr rn) else 0#64) with
        pc := s.pc + 4#64 } := by
  unfold Arm64.Program.evalInst Arm64.execInstWithSvc execCondSelect
  simp only [Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.advancePC]
  rfl

private theorem addWithCarry_sub_eq (a b : BitVec 64) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  unfold AddWithCarry64; dsimp
  apply BitVec.eq_of_toNat_eq
  have hnot : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have ha := a.isLt; have hb := b.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub]
  simp only [BitVec.toNat_setWidth, hnot, BitVec.toNat_ofNat]
  omega

private theorem callee_dwalk_exec (eC : Contract.Env) (mC : Lantern.Reference.Memory)
    (x : Lantern.Reference.SaturatingSub.Args)
    (hProg : eC.prog = Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0.toList)
    (hText : eC.textBytes = 28)
    (hEo : eC.entryOffset = 0)
    (hMk : eC.mkEvent = Lantern.ARM64.lantern_saturating_sub.mkEventFn)
    (hEnt : Lantern.Reference.SaturatingSub.spec.entry mC x)
    (hAdm : Lantern.Proofs.ARM64.Contract.Admissible (Lantern.Reference.SaturatingSub.argsList x)
      (Lantern.Reference.SaturatingSub.spec.stackBound .arm64 mC x)
      (Lantern.Reference.SaturatingSub.spec.readable mC x)
      (Lantern.Reference.SaturatingSub.spec.writable mC x) eC mC) :
    ∃ fc0 evs0,
      DWalk eC.prog eC.mkEvent 0 eC.state fc0 evs0 ∧
      evs0.length = 7 ∧
      fc0.mem = eC.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b)) ∧
      (∀ ev ∈ evs0, ev.target = none) ∧
      (∀ ev ∈ evs0, ev.low = eC.state.sp) ∧
      (evs0.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr x.a, bytes := 8 },
         { write := false, address := addr x.b, bytes := 8 }] ∧
      (evs0.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := addr x.out, bytes := 8 }] := by
  rcases hEnt with ⟨_, _, _, ha_fit, hb_fit, ho_fit⟩
  have hLoad : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).CodeLoaded
      eC.state.mem := hProg ▸ hAdm.loaded
  have hPc0 : eC.state.pc = eC.base + BitVec.ofNat 64 (4 * 0) := by
    rw [hAdm.pc, hEo]
  have hX0 : eC.state.readReg64 (.gpr 0#5) = addr x.a := by
    simpa [Lantern.Reference.SaturatingSub.argsList, argReg] using hAdm.argRegs 0 (by simp [Lantern.Reference.SaturatingSub.argsList])
  have hX1 : eC.state.readReg64 (.gpr 1#5) = addr x.b := by
    simpa [Lantern.Reference.SaturatingSub.argsList, argReg] using hAdm.argRegs 1 (by simp [Lantern.Reference.SaturatingSub.argsList])
  have hX2 : eC.state.readReg64 (.gpr 2#5) = addr x.out := by
    simpa [Lantern.Reference.SaturatingSub.argsList, argReg] using hAdm.argRegs 2 (by simp [Lantern.Reference.SaturatingSub.argsList])
  have hCanRa : eC.state.mem.canRead (addr x.a) 8 = true :=
    canRead8_of_canRead1 eC.state.mem (addr x.a) fun j hj =>
      hAdm.readPerm _ (Or.inl (within_of_add ha_fit hj))
  have hCanRb : eC.state.mem.canRead (addr x.b) 8 = true :=
    canRead8_of_canRead1 eC.state.mem (addr x.b) fun j hj =>
      hAdm.readPerm _ (Or.inr (within_of_add hb_fit hj))
  have hCanWout : eC.state.mem.canWrite (addr x.out) 8 = true :=
    canWrite8_of_canWrite1 eC.state.mem (addr x.out) fun j hj =>
      (hAdm.writePerm _ (within_of_add ho_fit hj)).2
  have hRa := read64_eq_ofNat_u64At eC.state.mem mC hAdm.memory x.a
  have hRb := read64_eq_ofNat_u64At eC.state.mem mC hAdm.memory x.b
  have hfetchAt : ∀ (k : Fin 7) (mem : Arm64.Memory),
      (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).CodeLoaded mem →
      eC.prog.fetchMem mem (eC.base + BitVec.ofNat 64 (4 * k.val)) =
        Arm64.decode (Lantern.Models.ARM64.lantern_saturating_sub.words0[k.val]) := by
    intro k mem hl
    rw [hProg]
    exact fetch_word_at eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0 mem hl ⟨k.val, k.isLt⟩
  -- ci0: ldr x3, [x0]
  have hf0 : eC.prog.fetchMem eC.state.mem eC.state.pc = some ci0 := by
    rw [hPc0, hfetchAt ⟨0, by decide⟩ eC.state.mem hLoad]; exact dec_ci0
  obtain ⟨sc1, hsc1⟩ : ∃ sc1, sc1 = eC.prog.evalInst ci0 eC.state := ⟨_, rfl⟩
  have hEa0 : evalAddrMode eC.state (.Offset (.gpr 0#5) 0#64) = (addr x.a, none) := by
    simp [evalAddrMode, hX0]
  have sc1_eq : sc1 = { eC.state with
      regs := eC.state.regs.write 3#5 (BitVec.ofNat 64 (u64At mC x.a))
      pc := eC.base + BitVec.ofNat 64 4 } := by
    rw [hsc1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci0, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa0, MemWidth.bytes, hCanRa, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hRa,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, hPc0, BitVec.add_assoc]
    rfl
  have hsc1_run : sc1.status = .Running := by rw [sc1_eq]; exact hAdm.running
  have hsc1_mem : sc1.mem = eC.state.mem := by rw [sc1_eq]
  have hsc1_sp : sc1.sp = eC.state.sp := by rw [sc1_eq]
  have hsc1_x3 : sc1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.a) := by
    rw [sc1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 3#5 _
  have hsc1_x1 : sc1.readReg64 (.gpr 1#5) = addr x.b := by
    rw [sc1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 3#5)]; exact hX1
  have hsc1_x2 : sc1.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hX2
  -- ci1: ldr x4, [x1]
  have hf1 : eC.prog.fetchMem sc1.mem sc1.pc = some ci1 := by
    rw [hsc1_mem, show sc1.pc = eC.base + BitVec.ofNat 64 (4 * 1) by rw [sc1_eq],
      hfetchAt ⟨1, by decide⟩ eC.state.mem hLoad]; exact dec_ci1
  obtain ⟨sc2, hsc2⟩ : ∃ sc2, sc2 = eC.prog.evalInst ci1 sc1 := ⟨_, rfl⟩
  have hEa1 : evalAddrMode sc1 (.Offset (.gpr 1#5) 0#64) = (addr x.b, none) := by
    simp [evalAddrMode, hsc1_x1]
  have sc2_eq : sc2 = { sc1 with
      regs := sc1.regs.write 4#5 (BitVec.ofNat 64 (u64At mC x.b))
      pc := eC.base + BitVec.ofNat 64 8 } := by
    rw [hsc2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci1, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa1, MemWidth.bytes, hsc1_mem, hCanRb, Bool.not_true, Bool.false_eq_true, ite_false,
      show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hRb,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show sc1.pc = eC.base + BitVec.ofNat 64 4 by rw [sc1_eq], BitVec.add_assoc]
    rfl
  have hsc2_run : sc2.status = .Running := by rw [sc2_eq]; exact hsc1_run
  have hsc2_mem : sc2.mem = eC.state.mem := by rw [sc2_eq, hsc1_mem]
  have hsc2_sp : sc2.sp = eC.state.sp := by rw [sc2_eq, hsc1_sp]
  have hsc2_x3 : sc2.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At mC x.a) := by
    rw [sc2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hsc1_x3
  have hsc2_x4 : sc2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (u64At mC x.b) := by
    rw [sc2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 4#5 _
  have hsc2_x2 : sc2.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hsc1_x2
  -- ci2: subs x5, x3, x4
  have hf2 : eC.prog.fetchMem sc2.mem sc2.pc = some ci2 := by
    rw [hsc2_mem, show sc2.pc = eC.base + BitVec.ofNat 64 (4 * 2) by rw [sc2_eq],
      hfetchAt ⟨2, by decide⟩ eC.state.mem hLoad]; exact dec_ci2
  obtain ⟨sc3, hsc3⟩ : ∃ sc3, sc3 = eC.prog.evalInst ci2 sc2 := ⟨_, rfl⟩
  let va := BitVec.ofNat 64 (u64At mC x.a)
  let vb := BitVec.ofNat 64 (u64At mC x.b)
  have sc3_eq : sc3 = { (sc2.writeReg64 (.gpr 5#5) (AddWithCarry64 va (~~~vb) true).1) with
      pstate := (AddWithCarry64 va (~~~vb) true).2
      pc := eC.base + BitVec.ofNat 64 12 } := by
    rw [hsc3]; dsimp only [ci2]
    rw [step_subs, hsc2_x3, hsc2_x4, show sc2.pc = eC.base + BitVec.ofNat 64 8 by rw [sc2_eq],
      pc_step_eq eC.base 8 12 (by omega)]
  have hsc3_run : sc3.status = .Running := by rw [sc3_eq]; exact hsc2_run
  have hsc3_mem : sc3.mem = eC.state.mem := by rw [sc3_eq]; exact hsc2_mem
  have hsc3_sp : sc3.sp = eC.state.sp := by rw [sc3_eq]; exact hsc2_sp
  have hsc3_x5 : sc3.readReg64 (.gpr 5#5) = va - vb := by
    rw [sc3_eq]; change (sc2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 5#5) = _
    rw [writeReg64_readReg64_same _ 5#5 (by decide), addWithCarry_sub_eq]
  have hsc3_ps : sc3.pstate = (AddWithCarry64 va (~~~vb) true).2 := by rw [sc3_eq]
  have hsc3_x2 : sc3.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc3_eq]; change (sc2.writeReg64 (.gpr 5#5) _).readReg64 (.gpr 2#5) = _
    exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hsc2_x2
  -- ci3: csel x5, x5, xzr, hi
  have hf3 : eC.prog.fetchMem sc3.mem sc3.pc = some ci3 := by
    rw [hsc3_mem, show sc3.pc = eC.base + BitVec.ofNat 64 (4 * 3) by rw [sc3_eq],
      hfetchAt ⟨3, by decide⟩ eC.state.mem hLoad]; exact dec_ci3
  obtain ⟨sc4, hsc4⟩ : ∃ sc4, sc4 = eC.prog.evalInst ci3 sc3 := ⟨_, rfl⟩
  have hdiff_val : (if ConditionHolds .HI (AddWithCarry64 va (~~~vb) true).2 then va - vb else 0#64) =
      BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b) := by
    rw [subs_csel_hi]
    have ha_lt := DecreaseBalance.u64At_lt mC x.a
    have hb_lt := DecreaseBalance.u64At_lt mC x.b
    simp [va, vb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
  have sc4_eq : sc4 = { (sc3.writeReg64 (.gpr 5#5) (BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b))) with
      pc := eC.base + BitVec.ofNat 64 16 } := by
    rw [hsc4]; dsimp only [ci3]
    rw [step_csel_hi_xzr, hsc3_ps, hsc3_x5, hdiff_val, show sc3.pc = eC.base + BitVec.ofNat 64 12 by rw [sc3_eq],
      pc_step_eq eC.base 12 16 (by omega)]
  have hsc4_run : sc4.status = .Running := by rw [sc4_eq]; exact hsc3_run
  have hsc4_mem : sc4.mem = eC.state.mem := by rw [sc4_eq]; exact hsc3_mem
  have hsc4_sp : sc4.sp = eC.state.sp := by rw [sc4_eq]; exact hsc3_sp
  have hsc4_x5 : sc4.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b) := by
    rw [sc4_eq]; exact writeReg64_readReg64_same _ 5#5 (by decide) _
  have hsc4_x2 : sc4.readReg64 (.gpr 2#5) = addr x.out := by
    rw [sc4_eq]; exact (writeReg64_readReg64_diff _ 5#5 2#5 _ (by decide)).trans hsc3_x2
  -- ci4: str x5, [x2]
  have hf4 : eC.prog.fetchMem sc4.mem sc4.pc = some ci4 := by
    rw [hsc4_mem, show sc4.pc = eC.base + BitVec.ofNat 64 (4 * 4) by rw [sc4_eq],
      hfetchAt ⟨4, by decide⟩ eC.state.mem hLoad]; exact dec_ci4
  obtain ⟨sc5, hsc5⟩ : ∃ sc5, sc5 = eC.prog.evalInst ci4 sc4 := ⟨_, rfl⟩
  have hEa4 : evalAddrMode sc4 (.Offset (.gpr 2#5) 0#64) = (addr x.out, none) := by
    simp [evalAddrMode, hsc4_x2]
  have sc5_eq : sc5 = { sc4 with
      mem := eC.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b))
      pc := eC.base + BitVec.ofNat 64 20 } := by
    rw [hsc5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci4, execStr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa4, MemWidth.bytes, hsc4_mem, hCanWout, Bool.not_true, Bool.false_eq_true, ite_false,
      Arm64.Memory.writeSized, hsc4_x5, Arm64.State.setMem, Arm64.State.advancePC,
      show sc4.pc = eC.base + BitVec.ofNat 64 16 by rw [sc4_eq], BitVec.add_assoc]
    rfl
  have hsc5_run : sc5.status = .Running := by rw [sc5_eq]; exact hsc4_run
  have hsc5_mem : sc5.mem = eC.state.mem.write64 (addr x.out) (BitVec.ofNat 64 (u64At mC x.a - u64At mC x.b)) := by
    rw [sc5_eq]
  have hsc5_sp : sc5.sp = eC.state.sp := by rw [sc5_eq, hsc4_sp]
  have hLoad5 : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).CodeLoaded
      sc5.mem := by
    refine codeLoaded_of_mem_eq hLoad ?_ ?_ ?_
    · intro i hi
      rw [hsc5_mem]
      apply read8_write64_ne_of_forall
      intro k hk heq
      have hin : Within x.out 8 (eC.base + BitVec.ofNat 64 i) := by
        change eC.base + BitVec.ofNat 64 i = addr x.out + BitVec.ofNat 64 k at heq
        rw [heq]; exact within_of_add ho_fit hk
      apply hAdm.dataApart _ hin
      unfold image Within
      have hlen : (Arm64.Program.ofWords eC.base Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).code.length = 28 := by
        rw [ofWords_code_length]; decide
      have hpl := hAdm.placed; rw [hText] at hpl
      have htoNat : (eC.base + BitVec.ofNat 64 i).toNat = eC.base.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
      rw [htoNat, hText]; rw [hlen] at hi; omega
    · intro p; rw [hsc5_mem, perm_write64]
    · intro p hp; rw [hsc5_mem]; exact isLazyFree_write64_false _ _ _ _ hp
  -- ci5: movz x0, #0
  have hf5 : eC.prog.fetchMem sc5.mem sc5.pc = some ci5 := by
    rw [show sc5.pc = eC.base + BitVec.ofNat 64 (4 * 5) by rw [sc5_eq],
      hfetchAt ⟨5, by decide⟩ sc5.mem hLoad5]; exact dec_ci5
  obtain ⟨sc6, hsc6⟩ : ∃ sc6, sc6 = eC.prog.evalInst ci5 sc5 := ⟨_, rfl⟩
  have sc6_eq : sc6 = { sc5 with
      regs := sc5.regs.write 0#5 0#64
      pc := eC.base + BitVec.ofNat 64 24 } := by
    rw [hsc6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [ci5, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (0#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show sc5.pc = eC.base + BitVec.ofNat 64 20 by rw [sc5_eq], BitVec.add_assoc]
    rfl
  have hsc6_run : sc6.status = .Running := by rw [sc6_eq]; exact hsc5_run
  have hsc6_mem : sc6.mem = sc5.mem := by rw [sc6_eq]
  have hsc6_sp : sc6.sp = eC.state.sp := by rw [sc6_eq, hsc5_sp]
  -- ci6: ret
  have hf6 : eC.prog.fetchMem sc6.mem sc6.pc = some ci6 := by
    rw [hsc6_mem, show sc6.pc = eC.base + BitVec.ofNat 64 (4 * 6) by rw [sc6_eq],
      hfetchAt ⟨6, by decide⟩ sc5.mem hLoad5]; exact dec_ci6
  obtain ⟨sc7, hsc7⟩ : ∃ sc7, sc7 = eC.prog.evalInst ci6 sc6 := ⟨_, rfl⟩
  have sc7_eq : sc7 = sc6.setPC (sc6.readReg64 (.gpr 30#5)) := by
    rw [hsc7]; rfl
  have hsc7_run : sc7.status = .Running := by rw [sc7_eq]; exact hsc6_run
  let evs0 := [eC.mkEvent ci0 eC.state, eC.mkEvent ci1 sc1, eC.mkEvent ci2 sc2,
    eC.mkEvent ci3 sc3, eC.mkEvent ci4 sc4, eC.mkEvent ci5 sc5, eC.mkEvent ci6 sc6]
  have hw0 : DWalk eC.prog eC.mkEvent 0 eC.state sc7 evs0 := by
    refine dwalk_flat_step hAdm.running hf0 rfl rfl ?_; rw [← hsc1]
    refine dwalk_flat_step hsc1_run hf1 rfl rfl ?_; rw [← hsc2]
    refine dwalk_flat_step hsc2_run hf2 rfl rfl ?_; rw [← hsc3]
    refine dwalk_flat_step hsc3_run hf3 rfl rfl ?_; rw [← hsc4]
    refine dwalk_flat_step hsc4_run hf4 rfl rfl ?_; rw [← hsc5]
    refine dwalk_flat_step hsc5_run hf5 rfl rfl ?_; rw [← hsc6]
    have hlast : DWalk eC.prog eC.mkEvent 0 sc6 (eC.prog.evalInst ci6 sc6) [eC.mkEvent ci6 sc6] :=
      .last hsc6_run hf6 rfl (by rw [← hsc7]; exact hsc7_run)
    rwa [← hsc7] at hlast
  have hce0 : eC.mkEvent ci0 eC.state = ⟨eC.state.pc, eC.state.sp, [{ write := false, address := addr x.a, bytes := 8 }], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci0, dataAccesses, hEa0]
  have hce1 : eC.mkEvent ci1 sc1 = ⟨sc1.pc, eC.state.sp, [{ write := false, address := addr x.b, bytes := 8 }], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci1, dataAccesses, hEa1, hsc1_sp]
  have hce2 : eC.mkEvent ci2 sc2 = ⟨sc2.pc, eC.state.sp, [], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci2, dataAccesses, hsc2_sp]
  have hce3 : eC.mkEvent ci3 sc3 = ⟨sc3.pc, eC.state.sp, [], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci3, dataAccesses, hsc3_sp]
  have hce4 : eC.mkEvent ci4 sc4 = ⟨sc4.pc, eC.state.sp, [{ write := true, address := addr x.out, bytes := 8 }], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci4, dataAccesses, hEa4, hsc4_sp]
  have hce5 : eC.mkEvent ci5 sc5 = ⟨sc5.pc, eC.state.sp, [], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci5, dataAccesses, hsc5_sp]
  have hce6 : eC.mkEvent ci6 sc6 = ⟨sc6.pc, eC.state.sp, [], none⟩ := by
    rw [hMk]; simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, ci6, dataAccesses, hsc6_sp]
  refine ⟨sc7, evs0, hw0, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sc7_eq]; exact hsc6_mem.trans hsc5_mem
  · intro ev hev
    simp only [evs0, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hce0, hce1, hce2, hce3, hce4, hce5, hce6]
  · intro ev hev
    simp only [evs0, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hce0, hce1, hce2, hce3, hce4, hce5, hce6]
  · simp [evs0, hce0, hce1, hce2, hce3, hce4, hce5, hce6]
  · simp [evs0, hce0, hce1, hce2, hce3, hce4, hce5, hce6]

/-! ## Prefix + Tail execution for `lantern_decrease_balance` -/



private theorem eval_prefix (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a)
    (hBaseAdm : Lantern.Proofs.ARM64.Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hEo : e.entryOffset = 0)
    (hMkEv : e.mkEvent = mkEvent)
    (calleeBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase)) :
    ∃ (sMid : Arm64.State) (pfxEvs : List Event),
      (∀ f evs_tail, DWalk e.prog e.mkEvent 0 sMid f evs_tail →
        DWalk e.prog e.mkEvent 0 e.state f (pfxEvs ++ evs_tail)) ∧
      sMid.status = .Running ∧
      sMid.mem = (e.state.mem.write64 (e.state.sp - 16#64) (e.state.readReg64 (argReg 29))).write64
        (e.state.sp - 8#64) (e.state.readReg64 (argReg 30)) ∧
      sMid.sp = e.state.sp - 16#64 ∧
      sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset) ∧
      sMid.readReg64 (.gpr 0#5) = addr a.state ∧
      sMid.readReg64 (.gpr 2#5) = addr a.delta ∧
      sMid.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) ∧
      sMid.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (balancesPartOffset m a) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (e.prog.CodeLoaded sMid.mem) ∧
      (∀ p, ¬stack e p → sMid.mem.read8 p = e.state.mem.read8 p) ∧
      (pfxEvs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr a.index, bytes := 8 },
         { write := false, address := addr (a.state + balancesOffset a.preset), bytes := 8 },
         { write := false, address := addr (a.state + balancesOffset a.preset + 8), bytes := 8 }] ∧
      (pfxEvs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := e.state.sp - 16#64, bytes := 8 },
         { write := true, address := e.state.sp - 8#64, bytes := 8 }] ∧
      (∀ ev ∈ pfxEvs, ev.target = none) ∧
      pfxEvs.length = tailStart a.preset ∧
      (∀ ev ∈ pfxEvs, (e.state.sp - ev.low).toNat ≤ 16) := by
  let s0 := e.state
  have hsb16 : e.stackBytes = 16 := by simpa [DecreaseBalance.spec] using hBaseAdm.stackBytes
  have hsp16 : 16 ≤ s0.sp.toNat := by simpa [DecreaseBalance.spec, hsb16] using hBaseAdm.stackRoom
  have hspAligned : s0.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h16 : s0.sp.toNat % 16 = 0 := hBaseAdm.spAligned
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact h16
  have hstackIn : ∀ j < 16, stack e (s0.sp - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    unfold stack; rw [hsb16]
    have htoNat : (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 16 + j := by
      have := s0.sp.isLt
      rw [BitVec.toNat_add, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    change s0.sp.toNat - 16 ≤ (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat ∧
      (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat < s0.sp.toNat
    rw [htoNat]; omega
  have hfetchAt : ∀ (idx : Nat) (hidx : idx < tailStart a.preset + 7) (hne : idx ≠ callIdx a.preset)
      (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) =
        Arm64.decode ((presetWords a.preset)[idx]!) := by
    intro idx hidx hne mem hcl
    rw [hProg]
    have hf := fetch_word_at e.base (linkedArr a.preset e.base calleeBase) mem
      (by simpa [linkedWords] using hcl) ⟨idx, by rw [linkedArr_size]; exact hidx⟩
    have hlt : idx < (presetWords a.preset).size := by rw [presetWords_size]; exact hidx
    simpa [linkedWords, linkedArr_ne_call a.preset e.base calleeBase idx hidx hne,
      getElem!_pos (presetWords a.preset) idx hlt] using hf
  have hX0 : s0.readReg64 (.gpr 0#5) = addr a.state := by
    simpa [s0, argsList, DecreaseBalance.argsList, argReg] using hBaseAdm.argRegs 0 (by simp [argsList, DecreaseBalance.argsList])
  have hX1 : s0.readReg64 (.gpr 1#5) = addr a.index := by
    simpa [s0, argsList, DecreaseBalance.argsList, argReg] using hBaseAdm.argRegs 1 (by simp [argsList, DecreaseBalance.argsList])
  have hX2 : s0.readReg64 (.gpr 2#5) = addr a.delta := by
    simpa [s0, argsList, DecreaseBalance.argsList, argReg] using hBaseAdm.argRegs 2 (by simp [argsList, DecreaseBalance.argsList])
  have hPc0 : s0.pc = e.base + BitVec.ofNat 64 (4 * 0) := by
    simpa [s0, hEo] using hBaseAdm.pc
  have hcw0_a : s0.mem.canWrite (s0.sp - 16#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    exact (hBaseAdm.stackPerm _ (hstackIn j (by omega))).2
  have hcw0_b : s0.mem.canWrite (s0.sp - 8#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    have heq : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [heq]; exact (hBaseAdm.stackPerm _ (hstackIn (8 + j) (by omega))).2
  -- Step 0: stp x29, x30, [sp, #-16]!
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 := by
    rw [hPc0, hfetchAt 0 (by cases a.preset <;> decide) (by cases a.preset <;> decide) s0.mem (hProg ▸ hBaseAdm.loaded)]
    exact dec_0 a.preset
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hs1_eq : s1 = ((((s0.setMem ((s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 8#64) (s0.readReg64 (argReg 30)))).writeReg64 .sp (s0.sp - 16#64)).advancePC)) := by
    rw [hs1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i0, execStp]
    have hea : evalAddrMode s0 (.PreIndex .sp (-16#64)) = (s0.sp - 16#64, some (.sp, s0.sp - 16#64)) := by
      simp only [evalAddrMode, State.readReg64, s0]
      have hadd : e.state.sp + (-16#64 : BitVec 64) = e.state.sp - 16#64 := by bv_omega
      rw [hadd]
    have hspA : checkAddrSPAligned s0 (.PreIndex .sp (-16#64)) = true := hspAligned
    have hsub8 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_omega
    simp only [hspA, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hcw0_a, hcw0_b, Arm64.Memory.writeSized, argReg]
    rfl
  have hs1_run : s1.status = .Running := by
    rw [hs1_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg, State.setMem] using hBaseAdm.running
  have hs1_pc : s1.pc = e.base + 4#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem, hPc0]
  have hs1_sp : s1.sp = s0.sp - 16#64 := by
    rw [hs1_eq]; simp [State.advancePC, State.writeReg64, State.setMem]
  have hs1_mem_eq : s1.mem = (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).write64
      (s0.sp - 8#64) (s0.readReg64 (argReg 30)) := by rw [hs1_eq]; rfl
  have hs1_mem_outside : ∀ p, ¬stack e p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp
    have hne1 : ∀ k < 8, p ≠ s0.sp - 16#64 + BitVec.ofNat 64 k := fun k hk heq => hp (heq ▸ hstackIn k (by omega))
    have hne2 : ∀ k < 8, p ≠ s0.sp - 8#64 + BitVec.ofNat 64 k := fun k hk heq => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 k = s0.sp - 16#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact hp (heq ▸ ha ▸ hstackIn (8 + k) (by omega))
    rw [hs1_mem_eq, read8_write64_ne_of_forall _ _ _ _ hne2, read8_write64_ne_of_forall _ _ _ _ hne1]
  have hload1 : e.prog.CodeLoaded s1.mem := by
    refine codeLoaded_of_mem_eq hBaseAdm.loaded ?_ ?_ ?_
    · intro i hi
      apply hs1_mem_outside
      have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = 4 * (presetWords a.preset).size := by
          rw [hProg, linkedWords, ofWords_code_length, Array.length_toList, linkedArr_size, presetWords_size]
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hBaseAdm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hst => (hBaseAdm.stackApart _ hst).1 himg
    · intro p; rw [hs1_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_x0 : s1.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs1_eq, readReg64_advancePC]; simpa [State.setMem, State.writeReg64, State.readReg64] using hX0
  have hs1_x1 : s1.readReg64 (.gpr 1#5) = addr a.index := by
    rw [hs1_eq, readReg64_advancePC]; simpa [State.setMem, State.writeReg64, State.readReg64] using hX1
  have hs1_x2 : s1.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [hs1_eq, readReg64_advancePC]; simpa [State.setMem, State.writeReg64, State.readReg64] using hX2
  have hs1_saved : ∀ k, 18 ≤ k → k ≤ 28 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k _ _; rw [hs1_eq, readReg64_advancePC]
    simp [State.setMem, State.writeReg64, State.readReg64, RegFile.read, argReg]
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hs1_pc, hfetchAt 1 (by cases a.preset <;> decide) (by cases a.preset <;> decide) s1.mem (hProg ▸ hload1)]
    exact dec_1 a.preset
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) s1.sp).advancePC := by
    rw [hs2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, i1, execAddSubImm]
    simp [State.readReg, State.readReg64, evalAddSub, addWithCarry64_false_res, State.writeReg]
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by
    rw [hs2_eq]; simp [State.advancePC, State.writeReg64, hs1_pc]; bv_omega
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_sp : s2.sp = s1.sp := by rw [hs2_eq]; rfl
  have hs2_x0 : s2.readReg64 (.gpr 0#5) = addr a.state := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)).trans hs1_x0
  have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.index := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 29#5 1#5 _ (by decide)).trans hs1_x1
  have hs2_x2 : s2.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [hs2_eq, readReg64_advancePC]; exact (writeReg64_readReg64_diff _ 29#5 2#5 _ (by decide)).trans hs1_x2
  have hs2_saved : ∀ k, 18 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 29#5 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
    rw [hs2_eq, readReg64_advancePC]
    exact (writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne).trans (hs1_saved k hk1 hk2)
  -- Step 2: ldr x3, [x1]
  have hSFit : Fits a.state (beaconStateMinBytes a.preset) := hent.2.1
  have hIFit : Fits a.index 8 := hent.2.2.2.2.2.2.1
  have hbo_fits := balancesOffset_fits a.preset
  have hCanR_idx : s1.mem.canRead (addr a.index) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (addr a.index) fun j hj =>
      hBaseAdm.readPerm _ (Or.inr (Or.inr (Or.inl (within_of_add hIFit hj))))
    exact canRead_of_perm_mono (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      _ 8 hcr
  have hCanR_off : s1.mem.canRead (addr (a.state + balancesOffset a.preset)) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (addr (a.state + balancesOffset a.preset)) fun j hj =>
      hBaseAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
    exact canRead_of_perm_mono (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      _ 8 hcr
  have hCanR_cnt : s1.mem.canRead (addr (a.state + balancesOffset a.preset + 8)) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (addr (a.state + balancesOffset a.preset + 8)) fun j hj =>
      hBaseAdm.readPerm _ (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
    exact canRead_of_perm_mono (fun q => by rw [hs1_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hs1_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      _ 8 hcr
  have hs1_readIdx : s1.mem.read64 (addr a.index) = BitVec.ofNat 64 (u64At m a.index) := by
    have heq64 : s1.mem.read64 (addr a.index) = s0.mem.read64 (addr a.index) :=
      read64_eq_of_agree a.index fun j hj =>
        hs1_mem_outside _ fun hstk => (hBaseAdm.stackApart _ hstk).2.1
          (Or.inr (Or.inr (Or.inl (within_of_add hIFit hj))))
    rw [heq64]; exact read64_eq_ofNat_u64At s0.mem m hBaseAdm.memory _
  have hs1_readOff : s1.mem.read64 (addr (a.state + balancesOffset a.preset)) = BitVec.ofNat 64 (balancesPartOffset m a) := by
    have heq64 : s1.mem.read64 (addr (a.state + balancesOffset a.preset)) = s0.mem.read64 (addr (a.state + balancesOffset a.preset)) :=
      read64_eq_of_agree (a.state + balancesOffset a.preset) fun j hj =>
        hs1_mem_outside _ fun hstk => (hBaseAdm.stackApart _ hstk).2.1
          (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
    rw [heq64]; exact read64_eq_ofNat_u64At s0.mem m hBaseAdm.memory _
  have hs1_readCnt : s1.mem.read64 (addr (a.state + balancesOffset a.preset + 8)) = BitVec.ofNat 64 (balancesCount m a) := by
    have heq64 : s1.mem.read64 (addr (a.state + balancesOffset a.preset + 8)) = s0.mem.read64 (addr (a.state + balancesOffset a.preset + 8)) :=
      read64_eq_of_agree (a.state + balancesOffset a.preset + 8) fun j hj =>
        hs1_mem_outside _ fun hstk => (hBaseAdm.stackApart _ hstk).2.1
          (Or.inl (within_of_le_add (by omega) (by omega) hSFit hj))
    rw [heq64]; exact read64_eq_ofNat_u64At s0.mem m hBaseAdm.memory _
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 := by
    rw [hs2_mem, hs2_pc, hfetchAt 2 (by cases a.preset <;> decide) (by cases a.preset <;> decide) s1.mem (hProg ▸ hload1)]
    exact dec_2 a.preset
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hEa2 : evalAddrMode s2 (.Offset (.gpr 1#5) 0#64) = (addr a.index, none) := by
    simp [evalAddrMode, hs2_x1]
  have s3_eq : s3 = { s2 with
      regs := s2.regs.write 3#5 (BitVec.ofNat 64 (u64At m a.index))
      pc := e.base + BitVec.ofNat 64 12 } := by
    rw [hs3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [i2, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      hEa2, MemWidth.bytes, hs2_mem, hCanR_idx, Bool.not_true, Bool.false_eq_true, ite_false,
      show (3#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hs1_readIdx,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      show s2.pc = e.base + 8#64 by rw [hs2_pc], BitVec.add_assoc]
    rfl
  have hs3_run : s3.status = .Running := by rw [s3_eq]; exact hs2_run
  have hs3_mem : s3.mem = s1.mem := by rw [s3_eq, hs2_mem]
  have hs3_sp : s3.sp = s0.sp - 16#64 := by rw [s3_eq, hs2_sp, hs1_sp]
  have hs3_x0 : s3.readReg64 (.gpr 0#5) = addr a.state := by
    rw [s3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 3#5)]; exact hs2_x0
  have hs3_x2 : s3.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [s3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 3#5)]; exact hs2_x2
  have hs3_x3 : s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) := by
    rw [s3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 3#5 _
  have hs3_saved : ∀ k, 18 ≤ k → k ≤ 28 → s3.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 3#5 := by
      intro h; have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
    rw [s3_eq]; dsimp only [Arm64.State.readReg64, argReg]
    simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
      intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega,
      ite_false]
    rw [regFile_read_write_ne _ _ hne]
    have h2 := hs2_saved k hk1 hk2
    dsimp only [Arm64.State.readReg64, argReg] at h2
    simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
      intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega,
      ite_false] at h2
    exact h2
  have hev0 : e.mkEvent i0 s0 = ⟨s0.pc, s0.sp,
      [{ write := true, address := s0.sp - 16#64, bytes := 8 },
       { write := true, address := s0.sp - 8#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i0, dataAccesses, evalAddrMode, State.readReg64, s0]
    constructor <;> bv_omega
  have hev1 : e.mkEvent i1 s1 = ⟨s1.pc, s0.sp - 16#64, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i1, dataAccesses, hs1_sp]
  have hev2 : e.mkEvent i2 s2 = ⟨s2.pc, s0.sp - 16#64,
      [{ write := false, address := addr a.index, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, i2, dataAccesses, hEa2, hs2_sp, hs1_sp]
  -- Split by preset
  cases hp : a.preset
  · -- mainnet: steps 3..8 (im3..im8)
    have hfetchM : ∀ (idx : Nat) (hidx : idx < 16) (hne : idx ≠ 13),
        e.prog.fetchMem s1.mem (e.base + BitVec.ofNat 64 (4 * idx)) =
          Arm64.decode (words0[idx]!) := by
      intro idx hidx hne
      have hf := hfetchAt idx (by rw [hp, tailStart]; exact hidx) (by simp [callIdx, tailStart, hp]; exact hne) s1.mem (hProg ▸ hload1)
      simpa [presetWords, hp] using hf
    -- Step 3: movz x16, #0x138
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some im3 := by
      rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hfetchM 3 (by decide) (by decide)]
      exact dec_m3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst im3 s3 := ⟨_, rfl⟩
    have s4_eq : s4 = { s3 with regs := s3.regs.write 16#5 0x138#64, pc := e.base + BitVec.ofNat 64 16 } := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im3, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, show s3.pc = e.base + BitVec.ofNat 64 12 by rw [s3_eq], BitVec.add_assoc]
      rfl
    have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
    have hs4_mem : s4.mem = s1.mem := by rw [s4_eq, hs3_mem]
    have hs4_sp : s4.sp = s0.sp - 16#64 := by rw [s4_eq, hs3_sp]
    have hs4_x16 : s4.readReg64 (.gpr 16#5) = 0x138#64 := by
      rw [s4_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    -- Step 4: movk x16, #0x8, lsl #16
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some im4 := by
      rw [hs4_mem, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], hfetchM 4 (by decide) (by decide)]
      exact dec_m4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst im4 s4 := ⟨_, rfl⟩
    have s5_eq : s5 = { s4 with regs := s4.regs.write 16#5 0x80138#64, pc := e.base + BitVec.ofNat 64 20 } := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im4, execMoveWide, Arm64.State.readReg, hs4_x16, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, show s4.pc = e.base + BitVec.ofNat 64 16 by rw [s4_eq], BitVec.add_assoc]
      rfl
    have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
    have hs5_mem : s5.mem = s1.mem := by rw [s5_eq, hs4_mem]
    have hs5_sp : s5.sp = s0.sp - 16#64 := by rw [s5_eq, hs4_sp]
    have hs5_x16 : s5.readReg64 (.gpr 16#5) = 0x80138#64 := by
      rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5)]
      exact hs3_x0
    -- Step 5: ldr x4, [x0, x16]
    have hf5 : e.prog.fetchMem s5.mem s5.pc = some im5 := by
      rw [hs5_mem, show s5.pc = e.base + BitVec.ofNat 64 (4 * 5) by rw [s5_eq], hfetchM 5 (by decide) (by decide)]
      exact dec_m5
    obtain ⟨s6, hs6⟩ : ∃ s6, s6 = e.prog.evalInst im5 s5 := ⟨_, rfl⟩
    have hEa5 : evalAddrMode s5 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + balancesOffset a.preset), none) := by
      have hadd : addr a.state + 0x80138#64 = addr (a.state + balancesOffset .mainnet) :=
        addr_add_nat a.state (balancesOffset .mainnet)
          (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
      dsimp only [evalAddrMode, extendVal]
      rw [hs5_x0, hs5_x16, BitVec.shiftLeft_zero, hadd, hp]
    have hCanR_off' : s1.mem.canRead (addr (a.state + balancesOffset .mainnet)) 8 = true := hp ▸ hCanR_off
    have hs1_readOff' : s1.mem.read64 (addr (a.state + balancesOffset .mainnet)) = BitVec.ofNat 64 (balancesPartOffset m a) := hp ▸ hs1_readOff
    have s6_eq : s6 = { s5 with
        regs := s5.regs.write 4#5 (BitVec.ofNat 64 (balancesPartOffset m a))
        pc := e.base + BitVec.ofNat 64 24 } := by
      rw [hs6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im5, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa5, MemWidth.bytes, hs5_mem, hp, hCanR_off', Bool.not_true, Bool.false_eq_true, ite_false,
        show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hs1_readOff',
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        show s5.pc = e.base + BitVec.ofNat 64 20 by rw [s5_eq], BitVec.add_assoc]
      rfl
    have hs6_run : s6.status = .Running := by rw [s6_eq]; exact hs5_run
    have hs6_mem : s6.mem = s1.mem := by rw [s6_eq, hs5_mem]
    have hs6_sp : s6.sp = s0.sp - 16#64 := by rw [s6_eq, hs5_sp]
    -- Step 6: movz x16, #0x140
    have hf6 : e.prog.fetchMem s6.mem s6.pc = some im6 := by
      rw [hs6_mem, show s6.pc = e.base + BitVec.ofNat 64 (4 * 6) by rw [s6_eq], hfetchM 6 (by decide) (by decide)]
      exact dec_m6
    obtain ⟨s7, hs7⟩ : ∃ s7, s7 = e.prog.evalInst im6 s6 := ⟨_, rfl⟩
    have s7_eq : s7 = { s6 with regs := s6.regs.write 16#5 0x140#64, pc := e.base + BitVec.ofNat 64 28 } := by
      rw [hs7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im6, execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, show s6.pc = e.base + BitVec.ofNat 64 24 by rw [s6_eq], BitVec.add_assoc]
      rfl
    have hs7_run : s7.status = .Running := by rw [s7_eq]; exact hs6_run
    have hs7_mem : s7.mem = s1.mem := by rw [s7_eq, hs6_mem]
    have hs7_sp : s7.sp = s0.sp - 16#64 := by rw [s7_eq, hs6_sp]
    have hs7_x16 : s7.readReg64 (.gpr 16#5) = 0x140#64 := by
      rw [s7_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    -- Step 7: movk x16, #0x8, lsl #16
    have hf7 : e.prog.fetchMem s7.mem s7.pc = some im7 := by
      rw [hs7_mem, show s7.pc = e.base + BitVec.ofNat 64 (4 * 7) by rw [s7_eq], hfetchM 7 (by decide) (by decide)]
      exact dec_m7
    obtain ⟨s8, hs8⟩ : ∃ s8, s8 = e.prog.evalInst im7 s7 := ⟨_, rfl⟩
    have s8_eq : s8 = { s7 with regs := s7.regs.write 16#5 0x80140#64, pc := e.base + BitVec.ofNat 64 32 } := by
      rw [hs8]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im7, execMoveWide, Arm64.State.readReg, hs7_x16, Arm64.State.writeReg, Arm64.State.writeReg64,
        show (16#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
        Arm64.State.advancePC, show s7.pc = e.base + BitVec.ofNat 64 28 by rw [s7_eq], BitVec.add_assoc]
      rfl
    have hs8_run : s8.status = .Running := by rw [s8_eq]; exact hs7_run
    have hs8_mem : s8.mem = s1.mem := by rw [s8_eq, hs7_mem]
    have hs8_sp : s8.sp = s0.sp - 16#64 := by rw [s8_eq, hs7_sp]
    have hs8_x16 : s8.readReg64 (.gpr 16#5) = 0x80140#64 := by
      rw [s8_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (16#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      exact regFile_read_write_same _ 16#5 _
    have hs8_x0 : s8.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s8_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]
      exact hs5_x0
    -- Step 8: ldr x5, [x0, x16]
    have hf8 : e.prog.fetchMem s8.mem s8.pc = some im8 := by
      rw [hs8_mem, show s8.pc = e.base + BitVec.ofNat 64 (4 * 8) by rw [s8_eq], hfetchM 8 (by decide) (by decide)]
      exact dec_m8
    obtain ⟨s9, hs9⟩ : ∃ s9, s9 = e.prog.evalInst im8 s8 := ⟨_, rfl⟩
    have hEa8 : evalAddrMode s8 (.RegOffset (.gpr 0#5) (.gpr 16#5) .UXTX 0) =
        (addr (a.state + balancesOffset a.preset + 8), none) := by
      have hadd : addr a.state + 0x80140#64 = addr (a.state + balancesOffset .mainnet + 8) := by
        have := addr_add_nat a.state (balancesOffset .mainnet + 8)
          (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
        simpa [balancesOffset] using this
      dsimp only [evalAddrMode, extendVal]
      rw [hs8_x0, hs8_x16, BitVec.shiftLeft_zero, hadd, hp]
    have hCanR_cnt' : s1.mem.canRead (addr (a.state + balancesOffset .mainnet + 8)) 8 = true := hp ▸ hCanR_cnt
    have hs1_readCnt' : s1.mem.read64 (addr (a.state + balancesOffset .mainnet + 8)) = BitVec.ofNat 64 (balancesCount m a) := hp ▸ hs1_readCnt
    have s9_eq : s9 = { s8 with
        regs := s8.regs.write 5#5 (BitVec.ofNat 64 (balancesCount m a))
        pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
      rw [hs9]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [im8, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa8, MemWidth.bytes, hs8_mem, hp, hCanR_cnt', Bool.not_true, Bool.false_eq_true, ite_false,
        show (5#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hs1_readCnt',
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        show s8.pc = e.base + BitVec.ofNat 64 32 by rw [s8_eq], BitVec.add_assoc, tailStart]
      rfl
    have hs9_run : s9.status = .Running := by rw [s9_eq]; exact hs8_run
    have hs9_mem : s9.mem = s1.mem := by rw [s9_eq, hs8_mem]
    have hs9_sp : s9.sp = s0.sp - 16#64 := by rw [s9_eq, hs8_sp]
    have hev3 : e.mkEvent im3 s3 = ⟨s3.pc, s0.sp - 16#64, [], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im3, dataAccesses, hs3_sp]
    have hev4 : e.mkEvent im4 s4 = ⟨s4.pc, s0.sp - 16#64, [], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im4, dataAccesses, hs4_sp]
    have hev5 : e.mkEvent im5 s5 = ⟨s5.pc, s0.sp - 16#64,
        [{ write := false, address := addr (a.state + balancesOffset a.preset), bytes := 8 }], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im5, dataAccesses, hEa5, hs5_sp]
    have hev6 : e.mkEvent im6 s6 = ⟨s6.pc, s0.sp - 16#64, [], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im6, dataAccesses, hs6_sp]
    have hev7 : e.mkEvent im7 s7 = ⟨s7.pc, s0.sp - 16#64, [], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im7, dataAccesses, hs7_sp]
    have hev8 : e.mkEvent im8 s8 = ⟨s8.pc, s0.sp - 16#64,
        [{ write := false, address := addr (a.state + balancesOffset a.preset + 8), bytes := 8 }], none⟩ := by
      rw [hMkEv]; simp [mkEvent, im8, dataAccesses, hEa8, hs8_sp]
    let pfxEvs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
      e.mkEvent im3 s3, e.mkEvent im4 s4, e.mkEvent im5 s5,
      e.mkEvent im6 s6, e.mkEvent im7 s7, e.mkEvent im8 s8]
    refine ⟨s9, pfxEvs, ?_, hs9_run, by rw [hs9_mem, hs1_mem_eq], hs9_sp,
      by rw [s9_eq, hp], ?_, ?_, ?_, ?_, ?_, by rw [hs9_mem]; exact hload1,
      fun p hp => by rw [hs9_mem]; exact hs1_mem_outside p hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro f evs_tail hTail
      refine dwalk_flat_step hBaseAdm.running hf0 rfl rfl ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hf1 rfl rfl ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf2 rfl rfl ?_; rw [← hs3]
      refine dwalk_flat_step hs3_run hf3 rfl rfl ?_; rw [← hs4]
      refine dwalk_flat_step hs4_run hf4 rfl rfl ?_; rw [← hs5]
      refine dwalk_flat_step hs5_run hf5 rfl rfl ?_; rw [← hs6]
      refine dwalk_flat_step hs6_run hf6 rfl rfl ?_; rw [← hs7]
      refine dwalk_flat_step hs7_run hf7 rfl rfl ?_; rw [← hs8]
      refine dwalk_flat_step hs8_run hf8 rfl rfl ?_; rw [← hs9]
      exact hTail
    · rw [s9_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hs8_x0
    · rw [s9_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s8_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 16#5)]
      exact hs3_x2
    · rw [s9_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s8_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5), s5_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 16#5)]
      exact hs3_x3
    · rw [s9_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s8_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s7_eq,
        regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 16#5), s6_eq,
        regFile_read_write_same]
    · intro k hk1 hk2
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hne16 : BitVec.ofNat 5 k ≠ 16#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [s9_eq]; dsimp only [Arm64.State.readReg64, argReg]; simp only [beq_iff_eq, hne31, ite_false]
      rw [regFile_read_write_ne _ _ hne5, s8_eq, regFile_read_write_ne _ _ hne16,
        s7_eq, regFile_read_write_ne _ _ hne16, s6_eq, regFile_read_write_ne _ _ hne4,
        s5_eq, regFile_read_write_ne _ _ hne16, s4_eq, regFile_read_write_ne _ _ hne16]
      have h3 := hs3_saved k hk1 hk2
      dsimp only [Arm64.State.readReg64, argReg] at h3
      simp only [beq_iff_eq, hne31, ite_false] at h3
      exact h3
    · simp [pfxEvs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, hp]
    · simp [pfxEvs, hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8, s0]
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4, hev5, hev6, hev7, hev8]
    · simp [pfxEvs, tailStart]
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hev0]; dsimp only; rw [sub_self_toNat]; decide
      · rw [hev1]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev2]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev3]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev4]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev5]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev6]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev7]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev8]; dsimp only; rw [sub_sub_16_toNat]; decide
  · -- minimal: steps 3..4 (in3, in4)
    have hfetchN : ∀ (idx : Nat) (hidx : idx < 12) (hne : idx ≠ 9),
        e.prog.fetchMem s1.mem (e.base + BitVec.ofNat 64 (4 * idx)) =
          Arm64.decode (words1[idx]!) := by
      intro idx hidx hne
      have hf := hfetchAt idx (by rw [hp, tailStart]; exact hidx) (by simp [callIdx, tailStart, hp]; exact hne) s1.mem (hProg ▸ hload1)
      simpa [presetWords, hp] using hf
    -- Step 3: ldr x4, [x0, #0x1138]
    have hf3 : e.prog.fetchMem s3.mem s3.pc = some in3 := by
      rw [hs3_mem, show s3.pc = e.base + BitVec.ofNat 64 (4 * 3) by rw [s3_eq], hfetchN 3 (by decide) (by decide)]
      exact dec_n3
    obtain ⟨s4, hs4⟩ : ∃ s4, s4 = e.prog.evalInst in3 s3 := ⟨_, rfl⟩
    have hEa3 : evalAddrMode s3 (.Offset (.gpr 0#5) 0x1138#64) =
        (addr (a.state + balancesOffset a.preset), none) := by
      have hadd : addr a.state + 0x1138#64 = addr (a.state + balancesOffset .minimal) :=
        addr_add_nat a.state (balancesOffset .minimal)
          (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
      dsimp only [evalAddrMode]
      rw [hs3_x0, hadd, hp]
    have hCanR_off' : s1.mem.canRead (addr (a.state + balancesOffset .minimal)) 8 = true := hp ▸ hCanR_off
    have hs1_readOff' : s1.mem.read64 (addr (a.state + balancesOffset .minimal)) = BitVec.ofNat 64 (balancesPartOffset m a) := hp ▸ hs1_readOff
    have s4_eq : s4 = { s3 with
        regs := s3.regs.write 4#5 (BitVec.ofNat 64 (balancesPartOffset m a))
        pc := e.base + BitVec.ofNat 64 16 } := by
      rw [hs4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [in3, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa3, MemWidth.bytes, hs3_mem, hp, hCanR_off', Bool.not_true, Bool.false_eq_true, ite_false,
        show (4#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hs1_readOff',
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        show s3.pc = e.base + BitVec.ofNat 64 12 by rw [s3_eq], BitVec.add_assoc]
      rfl
    have hs4_run : s4.status = .Running := by rw [s4_eq]; exact hs3_run
    have hs4_mem : s4.mem = s1.mem := by rw [s4_eq, hs3_mem]
    have hs4_sp : s4.sp = s0.sp - 16#64 := by rw [s4_eq, hs3_sp]
    have hs4_x0 : s4.readReg64 (.gpr 0#5) = addr a.state := by
      rw [s4_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 4#5)]; exact hs3_x0
    -- Step 4: ldr x5, [x0, #0x1140]
    have hf4 : e.prog.fetchMem s4.mem s4.pc = some in4 := by
      rw [hs4_mem, show s4.pc = e.base + BitVec.ofNat 64 (4 * 4) by rw [s4_eq], hfetchN 4 (by decide) (by decide)]
      exact dec_n4
    obtain ⟨s5, hs5⟩ : ∃ s5, s5 = e.prog.evalInst in4 s4 := ⟨_, rfl⟩
    have hEa4 : evalAddrMode s4 (.Offset (.gpr 0#5) 0x1140#64) =
        (addr (a.state + balancesOffset a.preset + 8), none) := by
      have hadd : addr a.state + 0x1140#64 = addr (a.state + balancesOffset .minimal + 8) := by
        have := addr_add_nat a.state (balancesOffset .minimal + 8)
          (by unfold Fits at hSFit; rw [hp] at hSFit hbo_fits; omega)
        simpa [balancesOffset] using this
      dsimp only [evalAddrMode]
      rw [hs4_x0, hadd, hp]
    have hCanR_cnt' : s1.mem.canRead (addr (a.state + balancesOffset .minimal + 8)) 8 = true := hp ▸ hCanR_cnt
    have hs1_readCnt' : s1.mem.read64 (addr (a.state + balancesOffset .minimal + 8)) = BitVec.ofNat 64 (balancesCount m a) := hp ▸ hs1_readCnt
    have s5_eq : s5 = { s4 with
        regs := s4.regs.write 5#5 (BitVec.ofNat 64 (balancesCount m a))
        pc := e.base + BitVec.ofNat 64 (4 * tailStart a.preset) } := by
      rw [hs5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
      simp only [in4, execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
        hEa4, MemWidth.bytes, hs4_mem, hp, hCanR_cnt', Bool.not_true, Bool.false_eq_true, ite_false,
        show (5#5 == 31#5) = false from rfl, Arm64.Memory.readSized, hs1_readCnt',
        Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
        show s4.pc = e.base + BitVec.ofNat 64 16 by rw [s4_eq], BitVec.add_assoc, tailStart]
      rfl
    have hs5_run : s5.status = .Running := by rw [s5_eq]; exact hs4_run
    have hs5_mem : s5.mem = s1.mem := by rw [s5_eq, hs4_mem]
    have hs5_sp : s5.sp = s0.sp - 16#64 := by rw [s5_eq, hs4_sp]
    have hev3 : e.mkEvent in3 s3 = ⟨s3.pc, s0.sp - 16#64,
        [{ write := false, address := addr (a.state + balancesOffset a.preset), bytes := 8 }], none⟩ := by
      rw [hMkEv]; simp [mkEvent, in3, dataAccesses, hEa3, hs3_sp]
    have hev4 : e.mkEvent in4 s4 = ⟨s4.pc, s0.sp - 16#64,
        [{ write := false, address := addr (a.state + balancesOffset a.preset + 8), bytes := 8 }], none⟩ := by
      rw [hMkEv]; simp [mkEvent, in4, dataAccesses, hEa4, hs4_sp]
    let pfxEvs := [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2,
      e.mkEvent in3 s3, e.mkEvent in4 s4]
    refine ⟨s5, pfxEvs, ?_, hs5_run, by rw [hs5_mem, hs1_mem_eq], hs5_sp,
      by rw [s5_eq, hp], ?_, ?_, ?_, ?_, ?_, by rw [hs5_mem]; exact hload1,
      fun p hp => by rw [hs5_mem]; exact hs1_mem_outside p hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro f evs_tail hTail
      refine dwalk_flat_step hBaseAdm.running hf0 rfl rfl ?_; rw [← hs1]
      refine dwalk_flat_step hs1_run hf1 rfl rfl ?_; rw [← hs2]
      refine dwalk_flat_step hs2_run hf2 rfl rfl ?_; rw [← hs3]
      refine dwalk_flat_step hs3_run hf3 rfl rfl ?_; rw [← hs4]
      refine dwalk_flat_step hs4_run hf4 rfl rfl ?_; rw [← hs5]
      exact hTail
    · rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 5#5)]; exact hs4_x0
    · rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 5#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]
      exact hs3_x2
    · rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 5#5), s4_eq,
        regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]
      exact hs3_x3
    · rw [s5_eq]; dsimp only [Arm64.State.readReg64]
      simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
      rw [regFile_read_write_ne _ _ (by decide : (4#5 : BitVec 5) ≠ 5#5), s4_eq,
        regFile_read_write_same]
    · intro k hk1 hk2
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hne31 : BitVec.ofNat 5 k ≠ 31#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [s5_eq]; dsimp only [Arm64.State.readReg64, argReg]; simp only [beq_iff_eq, hne31, ite_false]
      rw [regFile_read_write_ne _ _ hne5, s4_eq, regFile_read_write_ne _ _ hne4]
      have h3 := hs3_saved k hk1 hk2
      dsimp only [Arm64.State.readReg64, argReg] at h3
      simp only [beq_iff_eq, hne31, ite_false] at h3
      exact h3
    · simp [pfxEvs, hev0, hev1, hev2, hev3, hev4, hp]
    · simp [pfxEvs, hev0, hev1, hev2, hev3, hev4, s0]
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl <;>
        simp [hev0, hev1, hev2, hev3, hev4]
    · simp [pfxEvs, tailStart]
    · intro ev hev
      simp only [pfxEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl | rfl
      · rw [hev0]; dsimp only; rw [sub_self_toNat]; decide
      · rw [hev1]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev2]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev3]; dsimp only; rw [sub_sub_16_toNat]; decide
      · rw [hev4]; dsimp only; rw [sub_sub_16_toNat]; decide

private theorem mkEvent_target_none (i : Arm64.Instr) (s : Arm64.State)
    (ht : (Lantern.ARM64.lantern_saturating_sub.mkEventFn i s).target = none) :
    (mkEvent i s).target = none := by
  cases i <;> simp [Lantern.ARM64.lantern_saturating_sub.mkEventFn, mkEvent] at ht ⊢

private theorem eval_tail_pre (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hMkEv : e.mkEvent = mkEvent)
    (calleeBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hReach : (callImm (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase).signExtend 64 <<< 2 =
      calleeBase - (e.base + BitVec.ofNat 64 (callOff a.preset)))
    (sMid : Arm64.State)
    (hsMid_run : sMid.status = .Running)
    (hsMid_sp : sMid.sp = e.state.sp - 16#64)
    (hsMid_pc : sMid.pc = e.base + BitVec.ofNat 64 (4 * tailStart a.preset))
    (hsMid_x0 : sMid.readReg64 (.gpr 0#5) = addr a.state)
    (hsMid_x2 : sMid.readReg64 (.gpr 2#5) = addr a.delta)
    (hsMid_x3 : sMid.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index))
    (hsMid_x4 : sMid.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (balancesPartOffset m a))
    (hsMid_saved : ∀ k, 18 ≤ k → k ≤ 28 → sMid.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hsMid_load : e.prog.CodeLoaded sMid.mem) :
    ∃ (st5 : Arm64.State) (preEvs : List Event),
      (∀ f evs_tail, DWalk e.prog e.mkEvent 1 st5 f evs_tail →
        DWalk e.prog e.mkEvent 0 sMid f (preEvs ++ evs_tail)) ∧
      st5.status = .Running ∧
      st5.mem = sMid.mem ∧
      st5.sp = e.state.sp - 16#64 ∧
      st5.pc = calleeBase ∧
      st5.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) ∧
      st5.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a) ∧
      st5.readReg64 (.gpr 1#5) = addr a.delta ∧
      st5.readReg64 (.gpr 2#5) = addr (targetBalanceAddr m a) ∧
      (∀ k, 18 ≤ k → k ≤ 28 → st5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      (preEvs.flatMap Event.accesses).filter (fun da => da.write == false) = [] ∧
      (preEvs.flatMap Event.accesses).filter (fun da => da.write == true) = [] ∧
      preEvs.filterMap (fun ev => ev.target.map e.calleeName) = [e.calleeName calleeBase] ∧
      preEvs.length = 5 ∧
      (∀ ev ∈ preEvs, (e.state.sp - ev.low).toNat ≤ 16) := by
  let s0 := e.state
  rcases hEnt with ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt, hdlt8, hdlt_fit, hapI, hapD⟩
  have hEnt' : spec.entry m a := ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt, hdlt8, hdlt_fit, hapI, hapD⟩
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := targetBalanceAddr_fits hEnt'
  have hfetchTail : ∀ (idx : Nat) (hidx : idx < tailStart a.preset + 7) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) =
        Arm64.decode ((linkedArr a.preset e.base calleeBase)[idx]'(by rw [linkedArr_size]; exact hidx)) := by
    intro idx hidx mem hcl
    rw [hProg]
    exact fetch_word_at e.base (linkedArr a.preset e.base calleeBase) mem
      (by simpa [linkedWords] using hcl) ⟨idx, by rw [linkedArr_size]; exact hidx⟩
  -- t0: add x4, x0, x4
  have hft0 : e.prog.fetchMem sMid.mem sMid.pc = some it0 := by
    rw [hsMid_pc]
    have hf := hfetchTail (tailStart a.preset) (by omega) sMid.mem (hProg ▸ hsMid_load)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t0 a.preset
  obtain ⟨st1, hst1⟩ : ∃ st1, st1 = e.prog.evalInst it0 sMid := ⟨_, rfl⟩
  have hevt0 : e.mkEvent it0 sMid = ⟨sMid.pc, s0.sp - 16#64, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it0, dataAccesses, hsMid_sp, s0]
  have hBnd_bo : a.state + balancesPartOffset m a < 2 ^ 64 := by
    unfold Fits at hbalArr_fit; omega
  have hSum0 : addr a.state + BitVec.ofNat 64 (balancesPartOffset m a) =
      addr (a.state + balancesPartOffset m a) :=
    addr_add_nat a.state (balancesPartOffset m a) hBnd_bo
  have st1_eq : st1 = { sMid with
      regs := sMid.regs.write 4#5 (addr (a.state + balancesPartOffset m a))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) } := by
    rw [hst1]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it0, execAddSubShift, Arm64.State.readReg, hsMid_x0, hsMid_x4, Arm64.shiftVal, Arm64.shift64,
      show 0 % 64 = 0 from rfl, BitVec.shiftLeft_zero, evalAddSub_W64_ADD, addWithCarry64_false_res,
      hSum0, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (4#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, hsMid_pc]
    rw [pc_step_eq e.base (4 * tailStart a.preset) (4 * (tailStart a.preset + 1)) (by omega)]
  have hst1_run : st1.status = .Running := by rw [st1_eq]; exact hsMid_run
  have hst1_mem : st1.mem = sMid.mem := by rw [st1_eq]
  have hst1_sp : st1.sp = s0.sp - 16#64 := by rw [st1_eq, hsMid_sp]
  have hst1_x4 : st1.readReg64 (.gpr 4#5) = addr (a.state + balancesPartOffset m a) := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (4#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 4#5 _
  have hst1_x3 : st1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (u64At m a.index) := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (3#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (3#5 : BitVec 5) ≠ 4#5)]; exact hsMid_x3
  have hst1_x2 : st1.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [st1_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 4#5)]; exact hsMid_x2
  -- t1: add x0, x4, x3, lsl #3
  have hft1 : e.prog.fetchMem st1.mem st1.pc = some it1 := by
    rw [hst1_mem, show st1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [st1_eq]]
    have hf := hfetchTail (tailStart a.preset + 1) (by omega) sMid.mem (hProg ▸ hsMid_load)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t1 a.preset
  obtain ⟨st2, hst2⟩ : ∃ st2, st2 = e.prog.evalInst it1 st1 := ⟨_, rfl⟩
  have hevt1 : e.mkEvent it1 st1 = ⟨st1.pc, s0.sp - 16#64, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it1, dataAccesses, hst1_sp]
  have hShift3 : (BitVec.ofNat 64 (u64At m a.index)) <<< 3 = BitVec.ofNat 64 (8 * u64At m a.index) := by
    apply BitVec.eq_of_toNat_eq
    have hidx_lt := DecreaseBalance.u64At_lt m a.index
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
      regs := st1.regs.write 0#5 (addr (targetBalanceAddr m a))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) } := by
    rw [hst2]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it1, execAddSubShift, Arm64.State.readReg, hst1_x4, hst1_x3, Arm64.shiftVal, Arm64.shift64,
      show 3 % 64 = 3 from rfl, hShift3, evalAddSub_W64_ADD, addWithCarry64_false_res, hSum1,
      Arm64.State.writeReg, Arm64.State.writeReg64, show (0#5 == 31#5) = false from rfl,
      Bool.false_eq_true, ite_false, Arm64.State.advancePC,
      show st1.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 1)) by rw [st1_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 1)) (4 * (tailStart a.preset + 2)) (by omega)]
  have hst2_run : st2.status = .Running := by rw [st2_eq]; exact hst1_run
  have hst2_mem : st2.mem = sMid.mem := by rw [st2_eq, hst1_mem]
  have hst2_sp : st2.sp = s0.sp - 16#64 := by rw [st2_eq, hst1_sp]
  have hst2_x0 : st2.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a) := by
    rw [st2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 0#5 _
  have hst2_x2 : st2.readReg64 (.gpr 2#5) = addr a.delta := by
    rw [st2_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (2#5 : BitVec 5) ≠ 0#5)]; exact hst1_x2
  -- t2: mov x1, x2
  have hft2 : e.prog.fetchMem st2.mem st2.pc = some it2 := by
    rw [hst2_mem, show st2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [st2_eq]]
    have hf := hfetchTail (tailStart a.preset + 2) (by omega) sMid.mem (hProg ▸ hsMid_load)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t2 a.preset
  obtain ⟨st3, hst3⟩ : ∃ st3, st3 = e.prog.evalInst it2 st2 := ⟨_, rfl⟩
  have hevt2 : e.mkEvent it2 st2 = ⟨st2.pc, s0.sp - 16#64, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it2, dataAccesses, hst2_sp]
  have st3_eq : st3 = { st2 with
      regs := st2.regs.write 1#5 (addr a.delta)
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) } := by
    have hxzr2 : st2.readReg64 .xzr = 0#64 := rfl
    rw [hst3]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it2, execLogicalShift, Arm64.State.readReg, hxzr2, hst2_x2,
      Arm64.shiftVal, Arm64.shift64, evalLogical, show 0 % 64 = 0 from rfl,
      BitVec.shiftLeft_zero, BitVec.zero_or, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (1#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show st2.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 2)) by rw [st2_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 2)) (4 * (tailStart a.preset + 3)) (by omega)]
  have hst3_run : st3.status = .Running := by rw [st3_eq]; exact hst2_run
  have hst3_mem : st3.mem = sMid.mem := by rw [st3_eq, hst2_mem]
  have hst3_sp : st3.sp = s0.sp - 16#64 := by rw [st3_eq, hst2_sp]
  have hst3_x0 : st3.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a) := by
    rw [st3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 1#5)]; exact hst2_x0
  have hst3_x1 : st3.readReg64 (.gpr 1#5) = addr a.delta := by
    rw [st3_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 1#5 _
  -- t3: mov x2, x0
  have hft3 : e.prog.fetchMem st3.mem st3.pc = some it3 := by
    rw [hst3_mem, show st3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [st3_eq]]
    have hf := hfetchTail (tailStart a.preset + 3) (by omega) sMid.mem (hProg ▸ hsMid_load)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t3 a.preset
  obtain ⟨st4, hst4⟩ : ∃ st4, st4 = e.prog.evalInst it3 st3 := ⟨_, rfl⟩
  have hevt3 : e.mkEvent it3 st3 = ⟨st3.pc, s0.sp - 16#64, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it3, dataAccesses, hst3_sp]
  have st4_eq : st4 = { st3 with
      regs := st3.regs.write 2#5 (addr (targetBalanceAddr m a))
      pc := e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 4)) } := by
    have hxzr3 : st3.readReg64 .xzr = 0#64 := rfl
    rw [hst4]; dsimp only [Arm64.Program.evalInst, execInstWithSvc]
    simp only [it3, execLogicalShift, Arm64.State.readReg, hxzr3, hst3_x0,
      Arm64.shiftVal, Arm64.shift64, evalLogical, show 0 % 64 = 0 from rfl,
      BitVec.shiftLeft_zero, BitVec.zero_or, Arm64.State.writeReg, Arm64.State.writeReg64,
      show (2#5 == 31#5) = false from rfl, Bool.false_eq_true, ite_false,
      Arm64.State.advancePC, show st3.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 3)) by rw [st3_eq]]
    rw [pc_step_eq e.base (4 * (tailStart a.preset + 3)) (4 * (tailStart a.preset + 4)) (by omega)]
  have hst4_run : st4.status = .Running := by rw [st4_eq]; exact hst3_run
  have hst4_mem : st4.mem = sMid.mem := by rw [st4_eq, hst3_mem]
  have hst4_sp : st4.sp = s0.sp - 16#64 := by rw [st4_eq, hst3_sp]
  have hst4_x0 : st4.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a) := by
    rw [st4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (0#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (0#5 : BitVec 5) ≠ 2#5)]; exact hst3_x0
  have hst4_x1 : st4.readReg64 (.gpr 1#5) = addr a.delta := by
    rw [st4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (1#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    rw [regFile_read_write_ne _ _ (by decide : (1#5 : BitVec 5) ≠ 2#5)]; exact hst3_x1
  have hst4_x2 : st4.readReg64 (.gpr 2#5) = addr (targetBalanceAddr m a) := by
    rw [st4_eq]; dsimp only [Arm64.State.readReg64]
    simp only [beq_iff_eq, show (2#5 : BitVec 5) ≠ 31#5 by decide, ite_false]
    exact regFile_read_write_same _ 2#5 _
  -- t4: bl lantern_saturating_sub
  let it4 := Arm64.Instr.bl ((callImm (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase).signExtend 64 <<< 2)
  have hft4 : e.prog.fetchMem st4.mem st4.pc = some it4 := by
    rw [hst4_mem, show st4.pc = e.base + BitVec.ofNat 64 (callOff a.preset) by rw [st4_eq]; rfl]
    have hf := hfetchTail (callIdx a.preset) (by simp [callIdx]) sMid.mem (hProg ▸ hsMid_load)
    change e.prog.fetchMem sMid.mem (e.base + BitVec.ofNat 64 (callOff a.preset)) =
      decode ((linkedArr a.preset e.base calleeBase)[callIdx a.preset]'(by rw [linkedArr_size]; simp [callIdx])) at hf
    rw [linkedArr_at_call] at hf
    rw [hf, decode_blWord]
  obtain ⟨st5, hst5⟩ : ∃ st5, st5 = e.prog.evalInst it4 st4 := ⟨_, rfl⟩
  have hst5_eq : st5 = ((st4.writeReg64 Reg.lr (e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)))).setPC
      calleeBase) := by
    rw [hst5]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it4]
    have hpc4 : st4.pc + 4#64 = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) := by
      rw [st4_eq]; exact pc_step_eq e.base (4 * (tailStart a.preset + 4)) (4 * (tailStart a.preset + 5)) (by omega)
    have htgt : st4.pc + ((callImm (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase).signExtend 64 <<< 2) =
        calleeBase := by
      rw [show st4.pc = e.base + BitVec.ofNat 64 (callOff a.preset) by rw [st4_eq]; rfl, hReach]
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rw [hpc4, htgt]
  have hst5_run : st5.status = .Running := by rw [hst5_eq]; exact hst4_run
  have hst5_mem : st5.mem = sMid.mem := by
    rw [hst5_eq]; simp only [Arm64.State.setPC, Arm64.State.writeReg64, hst4_mem]
  have hst5_pc : st5.pc = calleeBase := by rw [hst5_eq]; rfl
  have hst5_sp : st5.sp = s0.sp - 16#64 := by rw [hst5_eq]; simp [State.setPC, State.writeReg64, hst4_sp]
  have hst5_lr : st5.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) := by
    rw [hst5_eq, readReg64_setPC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hst5_x0 : st5.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a) := by
    rw [hst5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide)).trans hst4_x0
  have hst5_x1 : st5.readReg64 (.gpr 1#5) = addr a.delta := by
    rw [hst5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 30#5 1#5 _ (by decide)).trans hst4_x1
  have hst5_x2 : st5.readReg64 (.gpr 2#5) = addr (targetBalanceAddr m a) := by
    rw [hst5_eq, readReg64_setPC]; exact (writeReg64_readReg64_diff _ 30#5 2#5 _ (by decide)).trans hst4_x2
  have hst5_saved : ∀ k, 18 ≤ k → k ≤ 28 → st5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
    have h1 : st1.readReg64 (argReg k) = sMid.readReg64 (argReg k) := by
      have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [st1_eq]; dsimp only [Arm64.State.readReg64, argReg]
      simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega, ite_false]
      rw [regFile_read_write_ne _ _ hne4]
    have h2 : st2.readReg64 (argReg k) = st1.readReg64 (argReg k) := by
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [st2_eq]; dsimp only [Arm64.State.readReg64, argReg]
      simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega, ite_false]
      rw [regFile_read_write_ne _ _ hne0]
    have h3 : st3.readReg64 (argReg k) = st2.readReg64 (argReg k) := by
      have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [st3_eq]; dsimp only [Arm64.State.readReg64, argReg]
      simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega, ite_false]
      rw [regFile_read_write_ne _ _ hne1]
    have h4 : st4.readReg64 (argReg k) = st3.readReg64 (argReg k) := by
      have hne2 : BitVec.ofNat 5 k ≠ 2#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      rw [st4_eq]; dsimp only [Arm64.State.readReg64, argReg]
      simp only [beq_iff_eq, show BitVec.ofNat 5 k ≠ 31#5 by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega, ite_false]
      rw [regFile_read_write_ne _ _ hne2]
    rw [hst5_eq, readReg64_setPC]
    exact (writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne).trans
      (h4.trans (h3.trans (h2.trans (h1.trans (hsMid_saved k hk1 hk2)))))
  have hevt4 : e.mkEvent it4 st4 = ⟨st4.pc, s0.sp - 16#64, [], some calleeBase⟩ := by
    rw [hMkEv]; simp only [mkEvent, it4, dataAccesses, hst4_sp]
    have hpc_off : e.base + BitVec.ofNat 64 (callOff a.preset) +
        ((callImm (e.base + BitVec.ofNat 64 (callOff a.preset)) calleeBase).signExtend 64 <<< 2) = calleeBase := by
      rw [hReach, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [show st4.pc = e.base + BitVec.ofNat 64 (callOff a.preset) by rw [st4_eq]; rfl, hpc_off]
  let preEvs := [e.mkEvent it0 sMid, e.mkEvent it1 st1, e.mkEvent it2 st2,
    e.mkEvent it3 st3, e.mkEvent it4 st4]
  refine ⟨st5, preEvs, ?_, hst5_run, hst5_mem, hst5_sp, hst5_pc, hst5_lr, hst5_x0, hst5_x1, hst5_x2,
    hst5_saved, ?_, ?_, ?_, ?_, ?_⟩
  · intro f evs_tail hTail
    refine dwalk_flat_step hsMid_run hft0 rfl rfl ?_; rw [← hst1]
    refine dwalk_flat_step hst1_run hft1 rfl rfl ?_; rw [← hst2]
    refine dwalk_flat_step hst2_run hft2 rfl rfl ?_; rw [← hst3]
    refine dwalk_flat_step hst3_run hft3 rfl rfl ?_; rw [← hst4]
    refine .step hst4_run hft4 (fun h => by cases h.1) ?_; rw [← hst5]
    exact hTail
  · simp [preEvs, hevt0, hevt1, hevt2, hevt3, hevt4]
  · simp [preEvs, hevt0, hevt1, hevt2, hevt3, hevt4]
  · simp [preEvs, hevt0, hevt1, hevt2, hevt3, hevt4]
  · simp [preEvs]
  · intro ev hev
    simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl
    · rw [hevt0]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide
    · rw [hevt1]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide
    · rw [hevt2]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide
    · rw [hevt3]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide
    · rw [hevt4]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide

private theorem eval_tail_post (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hBaseAdm : Lantern.Proofs.ARM64.Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hText : e.textBytes = 4 * (presetWords a.preset).size)
    (hMkEv : e.mkEvent = mkEvent)
    (calleeBase : BitVec 64)
    (hProg : e.prog = Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase))
    (hcLoad : (Arm64.Program.ofWords calleeBase Lantern.Models.ARM64.lantern_saturating_sub.words0.toList).CodeLoaded e.state.mem)
    (hcNotStack : ∀ p, Within calleeBase.toNat 28 p → ¬stack e p)
    (hstackIn : ∀ j < 16, stack e (e.state.sp - 16#64 + BitVec.ofNat 64 j))
    (sMid : Arm64.State)
    (hsMid_mem_eq : sMid.mem = (e.state.mem.write64 (e.state.sp - 16#64) (e.state.readReg64 (argReg 29))).write64
      (e.state.sp - 8#64) (e.state.readReg64 (argReg 30)))
    (hsMid_load : e.prog.CodeLoaded sMid.mem)
    (hsMid_mem_out : ∀ p, ¬stack e p → sMid.mem.read8 p = e.state.mem.read8 p)
    (st5 : Arm64.State)
    (hst5_run : st5.status = .Running)
    (hst5_mem : st5.mem = sMid.mem)
    (hst5_sp : st5.sp = e.state.sp - 16#64)
    (hst5_pc : st5.pc = calleeBase)
    (hst5_lr : st5.readReg64 (argReg 30) = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)))
    (hst5_x0 : st5.readReg64 (.gpr 0#5) = addr (targetBalanceAddr m a))
    (hst5_x1 : st5.readReg64 (.gpr 1#5) = addr a.delta)
    (hst5_x2 : st5.readReg64 (.gpr 2#5) = addr (targetBalanceAddr m a))
    (hst5_saved : ∀ k, 18 ≤ k → k ≤ 28 → st5.readReg64 (argReg k) = e.state.readReg64 (argReg k)) :
    ∃ (f : Arm64.State) (postEvs : List Event),
      DWalk e.prog e.mkEvent 1 st5 f postEvs ∧
      f.status = .Running ∧
      f.pc = ret e ∧
      f.sp = e.state.sp ∧
      (f.readReg64 (argReg 0)).toNat = Status.OK ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      spec.result m a Status.OK f.mem.read8 ∧
      (∀ p, ¬Within (targetBalanceAddr m a) 8 p → ¬stack e p → f.mem.read8 p = m p) ∧
      (postEvs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr (targetBalanceAddr m a), bytes := 8 },
         { write := false, address := addr a.delta, bytes := 8 },
         { write := false, address := e.state.sp - 16#64, bytes := 8 },
         { write := false, address := e.state.sp - 8#64, bytes := 8 }] ∧
      (postEvs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := addr (targetBalanceAddr m a), bytes := 8 }] ∧
      calls e postEvs = [] ∧
      postEvs.length = 9 ∧
      (∀ ev ∈ postEvs, (e.state.sp - ev.low).toNat ≤ 16) := by
  let s0 := e.state
  have hsb16 : e.stackBytes = 16 := by simpa [DecreaseBalance.spec] using hBaseAdm.stackBytes
  have hsp16 : 16 ≤ s0.sp.toNat := by simpa [DecreaseBalance.spec, hsb16] using hBaseAdm.stackRoom
  rcases hEnt with ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt, hdlt8, hdlt_fit, hapI, hapD⟩
  have hEnt' : spec.entry m a := ⟨hs8, hst_fit, hbo8, hbo_le, hbalArr_fit, hidx8, hidx_fit, hidx_lt_cnt, hdlt8, hdlt_fit, hapI, hapD⟩
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := targetBalanceAddr_fits hEnt'
  have hbal8 : targetBalanceAddr m a % 8 = 0 := targetBalanceAddr_mod8 hEnt'
  have hbal_apart_dlt : Apart (targetBalanceAddr m a) 8 a.delta 8 :=
    targetBalanceAddr_apart_delta hEnt'
  have hfetchTail : ∀ (idx : Nat) (hidx : idx < tailStart a.preset + 7) (mem : Arm64.Memory),
      (Arm64.Program.ofWords e.base (linkedWords a.preset e.base calleeBase)).CodeLoaded mem →
      e.prog.fetchMem mem (e.base + BitVec.ofNat 64 (4 * idx)) =
        Arm64.decode ((linkedArr a.preset e.base calleeBase)[idx]'(by rw [linkedArr_size]; exact hidx)) := by
    intro idx hidx mem hcl
    rw [hProg]
    exact fetch_word_at e.base (linkedArr a.preset e.base calleeBase) mem
      (by simpa [linkedWords] using hcl) ⟨idx, by rw [linkedArr_size]; exact hidx⟩
  let cArgs : Lantern.Reference.SaturatingSub.Args :=
    ⟨targetBalanceAddr m a, a.delta, targetBalanceAddr m a⟩
  have hst5_mem_eq_m : ∀ p, Within (targetBalanceAddr m a) 8 p ∨ Within a.delta 8 p → st5.mem.read8 p = m p := by
    intro p hp
    rw [hst5_mem, hsMid_mem_out p (fun hstk => by
      rcases hp with hp | hp
      · exact (hBaseAdm.stackApart p hstk).2.2 hp
      · exact (hBaseAdm.stackApart p hstk).2.1 (Or.inr (Or.inr (Or.inr hp)))), hBaseAdm.memory]
  have hst5_read_bal : u64At st5.mem.read8 (targetBalanceAddr m a) = u64At m (targetBalanceAddr m a) := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_of_add hbal_fit hj
    rw [addr_add_nat _ j (by unfold Fits at hbal_fit; omega)] at hw
    exact hst5_mem_eq_m _ (Or.inl hw)
  have hst5_read_dlt : u64At st5.mem.read8 a.delta = u64At m a.delta := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_of_add hdlt_fit hj
    rw [addr_add_nat _ j (by unfold Fits at hdlt_fit; omega)] at hw
    exact hst5_mem_eq_m _ (Or.inr hw)
  have hcEnt : Lantern.Reference.SaturatingSub.spec.entry st5.mem.read8 cArgs :=
    ⟨hbal8, hdlt8, hbal8, hbal_fit, hdlt_fit, hbal_fit⟩
  let eC : Contract.Env :=
    { state := st5
      prog := Arm64.Program.ofWords calleeBase
        Lantern.Models.ARM64.lantern_saturating_sub.words0.toList
      base := calleeBase
      textBytes := 28
      calleeName := e.calleeName
      mkEvent := Lantern.ARM64.lantern_saturating_sub.mkEventFn
      stackBytes := 0
      entryOffset := 0 }
  have hcLoad' : eC.prog.CodeLoaded st5.mem := by
    refine codeLoaded_of_mem_eq hcLoad ?_ ?_ ?_
    · intro i hi
      rw [hst5_mem, hsMid_mem_out]
      apply hcNotStack
      have hlen : eC.prog.code.length = 28 := by simp [eC, ofWords_code_length]; decide
      have hcl0 := hcLoad; rw [Arm64.Program.CodeLoaded] at hcl0
      have hpl : calleeBase.toNat + eC.prog.code.length ≤ 2 ^ 64 := hcl0.2.1
      rw [hlen] at hpl hi
      have hsub : (calleeBase + BitVec.ofNat 64 i).toNat = calleeBase.toNat + i := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)]
      dsimp only [eC, Arm64.Program.ofWords]; unfold Within; rw [hsub]; omega
    · intro p; rw [hst5_mem, hsMid_mem_eq, perm_write64, perm_write64]
    · intro p hp; rw [hst5_mem, hsMid_mem_eq]
      exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hcBaseAdm : Lantern.Proofs.ARM64.Contract.Admissible (Lantern.Reference.SaturatingSub.argsList cArgs)
      (Lantern.Reference.SaturatingSub.spec.stackBound .arm64 st5.mem.read8 cArgs)
      (Lantern.Reference.SaturatingSub.spec.readable st5.mem.read8 cArgs)
      (Lantern.Reference.SaturatingSub.spec.writable st5.mem.read8 cArgs) eC st5.mem.read8 :=
    { loaded := hcLoad'
      placed := by
        have hcl' := hcLoad'; rw [Arm64.Program.CodeLoaded] at hcl'
        have hlen : eC.prog.code.length = 28 := by simp [eC, ofWords_code_length]; decide
        have hpl := hcl'.2.1; rw [hlen] at hpl
        simpa [eC, Arm64.Program.ofWords] using hpl
      running := hst5_run
      pc := by simpa [eC] using hst5_pc
      memory := fun _ => rfl
      argCount := by simp [Lantern.Reference.SaturatingSub.argsList]
      argRegs := fun i hi => by
        have hi3 : i < 3 := hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, argReg] using hst5_x0
        · simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, argReg] using hst5_x1
        · simpa [eC, cArgs, Lantern.Reference.SaturatingSub.argsList, argReg] using hst5_x2
      argFit := fun x hx => by
        dsimp only [cArgs, Lantern.Reference.SaturatingSub.argsList] at hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h
        · rw [h]; unfold Fits at hbal_fit; omega
        · rw [h]; unfold Fits at hdlt_fit; omega
        · rw [h]; unfold Fits at hbal_fit; omega
      spAligned := by
        have htoNat : st5.sp.toNat = e.state.sp.toNat - 16 := by
          rw [hst5_sp, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]
          have := e.state.sp.isLt; dsimp only [s0] at hsp16; omega
        change st5.sp.toNat % 16 = 0
        rw [htoNat]; have h16 := hBaseAdm.spAligned; omega
      stackBytes := rfl
      stackRoom := Nat.zero_le _
      stackApart := fun p hp => by unfold stack at hp; dsimp only [eC] at hp; omega
      dataApart := fun p hp hc => by
        change Within (targetBalanceAddr m a) 8 p at hp
        change Within calleeBase.toNat 28 p at hc
        have hcw := (hBaseAdm.writePerm p hp).2
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true, Bool.and_true] at hcw
        have hidx : (p - calleeBase).toNat < 28 := by
          unfold Within at hc
          have htoNat : (p - calleeBase).toNat = p.toNat - calleeBase.toNat := by
            rw [BitVec.toNat_sub]; have := p.isLt; have := calleeBase.isLt; omega
          rw [htoNat]; omega
        have hpeq : calleeBase + BitVec.ofNat 64 (p - calleeBase).toNat = p := by
          apply BitVec.eq_of_toNat_eq
          have := p.isLt; have := calleeBase.isLt
          unfold Within at hc
          simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hlen : eC.prog.code.length = 28 := by simp [eC, ofWords_code_length]; decide
        have hcl' := hcLoad'; rw [Arm64.Program.CodeLoaded] at hcl'
        have hprx := (hcl'.2.2 (p - calleeBase).toNat (by rw [hlen]; exact hidx)).2.1
        change st5.mem.perm (calleeBase + BitVec.ofNat 64 (p - calleeBase).toNat) = some Perm.rx at hprx
        rw [hpeq, hst5_mem, hsMid_mem_eq, perm_write64, perm_write64] at hprx
        rw [hprx] at hcw; simp [Perm.rx] at hcw
      stackPerm := fun p hp => by unfold stack at hp; dsimp only [eC] at hp; omega
      readPerm := fun p hp => by
        have hcr : s0.mem.canRead p 1 = true := by
          rcases hp with hp | hp
          · exact (hBaseAdm.writePerm p hp).1
          · exact hBaseAdm.readPerm p (Or.inr (Or.inr (Or.inr hp)))
        exact canRead_of_perm_mono
          (fun q => by rw [hst5_mem, hsMid_mem_eq, perm_write64, perm_write64])
          (fun q hq => by rw [hst5_mem, hsMid_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
          p 1 hcr
      writePerm := fun p hp => by
        have hcrw := hBaseAdm.writePerm p hp
        refine ⟨canRead_of_perm_mono
          (fun q => by rw [hst5_mem, hsMid_mem_eq, perm_write64, perm_write64])
          (fun q hq => by rw [hst5_mem, hsMid_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
          p 1 hcrw.1, ?_⟩
        dsimp only [eC]
        rw [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allPerm] at hcrw ⊢
        simpa [hst5_mem, hsMid_mem_eq, perm_write64] using hcrw.2 }
  have hcAdm : Lantern.ARM64.lantern_saturating_sub.machine.admissible eC st5.mem.read8 cArgs :=
    ⟨⟨rfl, rfl, by simp [eC, ofWords_code_length]; decide, rfl,
      fun _ => by dsimp only [eC]; unfold Arm64.Program.hookAtOff? Arm64.Program.ofWords; rfl, rfl⟩, hcBaseAdm⟩
  obtain ⟨⟨fc, runC, evsC, hwC, rfl⟩, hForallC⟩ :=
    Lantern.ARM64.lantern_saturating_sub.equal eC st5.mem.read8 cArgs hcEnt hcAdm
  obtain ⟨hGC, hRetC⟩ := hForallC fc (project eC fc evsC) ⟨evsC, hwC, rfl⟩
  obtain ⟨fc0, evsC0, hwC0, hLenC0, hMemC0, hTgtC0, hLowC0, hAccCR0, hAccCW0⟩ :=
    callee_dwalk_exec eC st5.mem.read8 cArgs rfl rfl rfl rfl hcEnt hcBaseAdm
  obtain ⟨hfc_eq, hevsC_eq⟩ := DWalk.unique hwC hwC0
  have hfc_run : fc.status = .Running := hwC.alive
  have hfc_pc : fc.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 5)) := by
    simpa [Contract.ret, eC, hst5_lr] using hRetC.1
  have hfc_sp : fc.sp = s0.sp - 16#64 := by
    simpa [eC, hst5_sp] using hRetC.2.1
  have hfc_x0 : (fc.readReg64 (argReg 0)).toNat = Status.OK := by
    simpa [project] using hGC.result.1
  have hfc_mem_eq : fc.mem = st5.mem.write64 (addr (targetBalanceAddr m a))
      (BitVec.ofNat 64 (u64At m (targetBalanceAddr m a) - u64At m a.delta)) := by
    rw [hfc_eq, hMemC0, hst5_read_bal, hst5_read_dlt]
  have hPermC : ∀ p, fc.mem.perm p = st5.mem.perm p := by
    intro p; rw [hfc_mem_eq, perm_write64]
  have hLazyC : ∀ p, st5.mem.isLazyFree p = false → fc.mem.isLazyFree p = false := by
    intro p hp; rw [hfc_mem_eq]; exact isLazyFree_write64_false _ _ _ _ hp
  have hfc_mem_outside : ∀ p, ¬Within (targetBalanceAddr m a) 8 p → fc.mem.read8 p = st5.mem.read8 p := by
    intro p hp
    exact hGC.unchanged p hp (fun h => h) (fun hst => by
      change stack eC p at hst; unfold stack at hst; dsimp only [eC] at hst; omega)
  have hfc_load : e.prog.CodeLoaded fc.mem := by
    refine codeLoaded_of_mem_eq (hst5_mem ▸ hsMid_load) ?_ ?_ ?_
    · intro i hi
      apply hfc_mem_outside
      have himg : image e (e.prog.base + BitVec.ofNat 64 i) := by
        have hb : e.prog.base = e.base := by rw [hProg]; rfl
        have hlen : e.prog.code.length = 4 * (presetWords a.preset).size := by
          rw [hProg, linkedWords, ofWords_code_length, Array.length_toList, linkedArr_size, presetWords_size]
        unfold image Within; rw [hb]
        have htoNat : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
          have hpl := hBaseAdm.placed
          rw [hText] at hpl
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by rw [hlen] at hi; omega)]
        rw [htoNat, hText]; rw [hlen] at hi; omega
      exact fun hw => hBaseAdm.dataApart _ hw himg
    · intro p; exact hPermC p
    · intro p hp; exact hLazyC p hp
  -- t5: ldp x29, x30, [sp], #16
  have hft5 : e.prog.fetchMem fc.mem fc.pc = some it5 := by
    rw [hfc_pc]
    have hf := hfetchTail (tailStart a.preset + 5) (by omega) fc.mem (hProg ▸ hfc_load)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t5 a.preset
  have hfc_cr0 : fc.mem.canRead (s0.sp - 16#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 16#64) fun j hj =>
      (hBaseAdm.stackPerm _ (hstackIn j (by omega))).1
    have hcr1 := canRead_of_perm_mono (m1 := s0.mem) (m2 := st5.mem)
      (fun q => by rw [hst5_mem, hsMid_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hst5_mem, hsMid_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      (s0.sp - 16#64) 8 hcr
    exact canRead_of_perm_mono hPermC hLazyC (s0.sp - 16#64) 8 hcr1
  have hfc_cr1 : fc.mem.canRead (s0.sp - 8#64) 8 = true := by
    have hcr := canRead8_of_canRead1 s0.mem (s0.sp - 8#64) fun j hj => by
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
      rw [ha]; exact (hBaseAdm.stackPerm _ (hstackIn (8 + j) (by omega))).1
    have hcr1 := canRead_of_perm_mono (m1 := s0.mem) (m2 := st5.mem)
      (fun q => by rw [hst5_mem, hsMid_mem_eq, perm_write64, perm_write64])
      (fun q hq => by rw [hst5_mem, hsMid_mem_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hq))
      (s0.sp - 8#64) 8 hcr
    exact canRead_of_perm_mono hPermC hLazyC (s0.sp - 8#64) 8 hcr1
  have hfc_sp_aligned : checkAddrSPAligned fc (.PostIndex .sp 16#64) = true := by
    unfold checkAddrSPAligned AddrMode.baseReg
    change fc.spAligned = true
    unfold Arm64.State.spAligned
    rw [hfc_sp]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have h16 := hBaseAdm.spAligned
    dsimp only [s0] at hsp16 ⊢
    have htoNat : (e.state.sp - 16#64).toNat = e.state.sp.toNat - 16 := by
      have := e.state.sp.isLt
      rw [BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl]; omega
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, htoNat]
    change (e.state.sp.toNat - 16) % 16 = 0; omega
  have hfc_read_x29 : fc.mem.read64 (s0.sp - 16#64) = s0.readReg64 (argReg 29) := by
    have hsame : ∀ k < 8, fc.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) =
        sMid.mem.read8 (s0.sp - 16#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← hst5_mem]
      exact hfc_mem_outside _ fun hw => (hBaseAdm.stackApart _ (hstackIn k (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 16#64) = sMid.mem.read64 (s0.sp - 16#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    have hne : ∀ k < 8, ∀ j < 8, s0.sp - 16#64 + BitVec.ofNat 64 k ≠ s0.sp - 8#64 + BitVec.ofNat 64 j := by
      intro k hk j hj heq; exfalso; bv_omega
    have hsMid_r : sMid.mem.read64 (s0.sp - 16#64) =
        (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29))).read64 (s0.sp - 16#64) := by
      rw [hsMid_mem_eq]
      unfold Arm64.Memory.read64; dsimp only
      have hb (k : Nat) (hk : k < 8) :=
        read8_write64_ne_of_forall (s0.mem.write64 (s0.sp - 16#64) (s0.readReg64 (argReg 29)))
          (s0.sp - 8#64) (s0.readReg64 (argReg 30)) (s0.sp - 16#64 + BitVec.ofNat 64 k) (hne k hk)
      rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
        hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
    rw [hread_eq, hsMid_r, read64_write64]
  have hfc_read_x30 : fc.mem.read64 (s0.sp - 8#64) = s0.readReg64 (argReg 30) := by
    have hsame : ∀ k < 8, fc.mem.read8 (s0.sp - 8#64 + BitVec.ofNat 64 k) =
        sMid.mem.read8 (s0.sp - 8#64 + BitVec.ofNat 64 k) := by
      intro k hk
      rw [← hst5_mem]
      have ha : s0.sp - 8#64 + BitVec.ofNat 64 k = s0.sp - 16#64 + BitVec.ofNat 64 (8 + k) := by bv_omega
      exact hfc_mem_outside _ fun hw => (hBaseAdm.stackApart _ (ha ▸ hstackIn (8 + k) (by omega))).2.2 hw
    have hread_eq : fc.mem.read64 (s0.sp - 8#64) = sMid.mem.read64 (s0.sp - 8#64) := by
      unfold Arm64.Memory.read64; dsimp only
      rw [hsame 0 (by omega), hsame 1 (by omega), hsame 2 (by omega), hsame 3 (by omega),
        hsame 4 (by omega), hsame 5 (by omega), hsame 6 (by omega), hsame 7 (by omega)]
    rw [hread_eq, hsMid_mem_eq, read64_write64]
  obtain ⟨st6, hst6⟩ : ∃ st6, st6 = e.prog.evalInst it5 fc := ⟨_, rfl⟩
  have st6_eq : st6 = (((fc.writeReg64 .sp s0.sp).writeReg64 (.gpr 29#5)
      (s0.readReg64 (argReg 29))).writeReg64 (.gpr 30#5) (s0.readReg64 (argReg 30))).advancePC := by
    rw [hst6]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it5, execLdp]
    have hea : evalAddrMode fc (.PostIndex .sp 16#64) = (s0.sp - 16#64, some (.sp, s0.sp)) := by
      simp only [evalAddrMode, State.readReg64, hfc_sp]
      have hadd : s0.sp - 16#64 + 16#64 = s0.sp := by bv_omega
      rw [hadd]
    have hsub8 : s0.sp - 16#64 + 8#64 = s0.sp - 8#64 := by bv_omega
    simp only [hfc_sp_aligned, hea, Bool.not_true, Bool.false_eq_true, ↓reduceIte, MemWidth.bytes,
      hsub8, hfc_cr0, hfc_cr1, Arm64.Memory.readSized]
    rw [hfc_read_x29, hfc_read_x30]; rfl
  have hst6_run : st6.status = .Running := by
    rw [st6_eq]; simpa [State.advancePC, State.writeReg64, State.writeReg] using hfc_run
  have hst6_pc : st6.pc = e.base + BitVec.ofNat 64 (4 * (tailStart a.preset + 6)) := by
    rw [st6_eq]; simp [State.advancePC, State.writeReg64, hfc_pc]
    exact pc_step_eq e.base (4 * (tailStart a.preset + 5)) (4 * (tailStart a.preset + 6)) (by omega)
  have hst6_mem : st6.mem = fc.mem := by rw [st6_eq]; rfl
  have hload6 : e.prog.CodeLoaded st6.mem := hst6_mem ▸ hfc_load
  -- t6: ret
  have hft6 : e.prog.fetchMem st6.mem st6.pc = some it6 := by
    rw [hst6_pc]
    have hf := hfetchTail (tailStart a.preset + 6) (by omega) st6.mem (hProg ▸ hload6)
    rw [linkedArr_ne_call a.preset e.base calleeBase _ (by omega) (by simp [callIdx])] at hf
    rw [hf]; exact dec_t6 a.preset
  obtain ⟨st7, hst7⟩ : ∃ st7, st7 = e.prog.evalInst it6 st6 := ⟨_, rfl⟩
  have st7_eq : st7 = st6.setPC (s0.readReg64 (argReg 30)) := by
    rw [hst7]; dsimp only [Arm64.Program.evalInst, execInstWithSvc, it6]
    have hlr : st6.readReg64 (.gpr 30#5) = s0.readReg64 (argReg 30) := by
      rw [st6_eq, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hlr]
  have hst7_run : st7.status = .Running := by rw [st7_eq]; exact hst6_run
  have hwAfter : DWalk e.prog e.mkEvent 0 fc st7 [e.mkEvent it5 fc, e.mkEvent it6 st6] := by
    refine .step hfc_run hft5 (fun h => by cases h.1) ?_
    change DWalk e.prog e.mkEvent 0 (e.prog.evalInst it5 fc) st7 [e.mkEvent it6 st6]
    rw [← hst6]
    rw [hst7]
    exact DWalk.last (mkEv := e.mkEvent) hst6_run hft6 rfl (by rw [← hst7]; exact hst7_run)
  have hCompose :=
    dwalk_compose_call_rel
      (base1 := calleeBase)
      (base2 := e.base)
      (w1 := Lantern.Models.ARM64.lantern_saturating_sub.words0.toList)
      (w2 := linkedWords a.preset e.base calleeBase)
      (mk1 := eC.mkEvent)
      (mk2 := e.mkEvent)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s => by rw [hMkEv]; rfl)
      (fun i s ht => by rw [hMkEv]; exact mkEvent_target_none i s ht)
      (k := 1) (by omega)
      (by simpa [eC] using hwC)
      (hevsC_eq ▸ hTgtC0)
      (by simpa [← hProg] using hwAfter)
  obtain ⟨evsC_mk, hwCalleeLifted0, hLenC_eq, hAccC_eq, hTargetC, hLowC_eq⟩ := hCompose
  have hwCalleeLifted :
      DWalk e.prog e.mkEvent 1 st5 st7 (evsC_mk ++ [e.mkEvent it5 fc, e.mkEvent it6 st6]) := by
    simpa [← hProg] using hwCalleeLifted0
  -- Final state properties
  have hf_run : st7.status = .Running := by rw [st7_eq]; exact hst6_run
  have hf_pc : st7.pc = ret e := by rw [st7_eq]; rfl
  have hf_sp : st7.sp = e.state.sp := by
    rw [st7_eq, st6_eq]; simp [State.setPC, State.advancePC, State.writeReg64, s0]
  have hf_x0 : (st7.readReg64 (argReg 0)).toNat = Status.OK := by
    have hfc' : fc.readReg64 (argReg 0) = fc.readReg64 (.gpr 0#5) := rfl
    rw [st7_eq, st6_eq, readReg64_setPC, readReg64_advancePC]
    dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide)]
    simpa [Arm64.State.readReg64, Arm64.State.writeReg64, argReg] using hfc_x0
  have hf_callee : ∀ k, 19 ≤ k → k ≤ 29 → st7.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
      intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
    by_cases hk29 : k = 29
    · subst hk29; rw [st7_eq, st6_eq, readReg64_setPC, readReg64_advancePC]
      exact (writeReg64_readReg64_diff _ 30#5 29#5 _ (by decide)).trans
        (writeReg64_readReg64_same _ 29#5 (by decide) _)
    · have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have hn := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at hn; omega
      have hfc_k : fc.readReg64 (argReg k) = st5.readReg64 (argReg k) := hRetC.2.2.1 k hk1 hk2
      have h5_k : st6.readReg64 (argReg k) = fc.readReg64 (argReg k) := by
        rw [st6_eq, readReg64_advancePC]
        exact (writeReg64_readReg64_diff _ 30#5 (BitVec.ofNat 5 k) _ hne30).trans
          ((writeReg64_readReg64_diff _ 29#5 (BitVec.ofNat 5 k) _ hne29).trans
            (by simp [Arm64.State.writeReg64, Arm64.State.readReg64, argReg]))
      rw [st7_eq, readReg64_setPC, h5_k, hfc_k, hst5_saved k (by omega) (by omega)]
  have hf_x18 : st7.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have hfc_18 : fc.readReg64 (argReg 18) = st5.readReg64 (argReg 18) := hRetC.2.2.2
    have h5_18 : st6.readReg64 (argReg 18) = fc.readReg64 (argReg 18) := by
      rw [st6_eq, readReg64_advancePC]
      exact (writeReg64_readReg64_diff _ 30#5 18#5 _ (by decide)).trans
        ((writeReg64_readReg64_diff _ 29#5 18#5 _ (by decide)).trans
          (by simp [Arm64.State.writeReg64, Arm64.State.readReg64, argReg]))
    rw [st7_eq, readReg64_setPC, h5_18, hfc_18, hst5_saved 18 (by omega) (by omega)]
  have hf_mem : st7.mem = fc.mem := by rw [st7_eq, st6_eq]; rfl
  have hf_unch_nw : ∀ p, ¬Within (targetBalanceAddr m a) 8 p → ¬stack e p → st7.mem.read8 p = m p := by
    intro p hnw hnst
    rw [hf_mem, hfc_mem_outside p hnw, hst5_mem, hsMid_mem_out p hnst, hBaseAdm.memory]
  have hf_unch_nonstk : ∀ p, ¬Within (targetBalanceAddr m a) 8 p →
      (Within a.state (beaconStateMinBytes a.preset) p ∨
       Within (a.state + balancesPartOffset m a) (8 * balancesCount m a) p) →
      st7.mem.read8 p = m p := by
    intro p hnw hst
    apply hf_unch_nw p hnw
    intro hstk
    apply (hBaseAdm.stackApart p hstk).2.1
    rcases hst with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  have hf_result : spec.result m a Status.OK st7.mem.read8 := by
    have hHolds : HoldsU64 st7.mem.read8 (targetBalanceAddr m a)
        (u64At m (targetBalanceAddr m a) - u64At m a.delta) := by
      refine ⟨by have := DecreaseBalance.u64At_lt m (targetBalanceAddr m a); omega, ?_⟩
      rw [hf_mem, hfc_mem_eq, readLE_write64 _ _ _ hbal_fit, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := DecreaseBalance.u64At_lt m (targetBalanceAddr m a); omega)]
    obtain ⟨s', hexp, hsz, hvals⟩ := expectedState_ok hidx_lt_cnt
    refine ⟨rfl, ⟨s', hexp, hsz, fun i hi => ?_⟩, ?_⟩
    · rw [hvals i hi]
      by_cases heq : i = u64At m a.index
      · subst heq; simp only [↓reduceIte]; exact hHolds
      · simp only [heq, ↓reduceIte]
        have hi_bc : i < balancesCount m a := hsz ▸ hi
        have hfiti : Fits (balanceAddr m a i) 8 := by
          unfold Fits at hbalArr_fit ⊢; unfold balanceAddr; omega
        refine ⟨DecreaseBalance.u64At_lt m (balanceAddr m a i), ?_⟩
        exact readLE_eq_of_pointwise st7.mem.read8 m (balanceAddr m a i) 8 fun j hj =>
          hf_unch_nonstk (addr (balanceAddr m a i + j))
            (by
              rw [← addr_add_nat _ _ (by unfold Fits at hfiti; omega)]
              exact target_apart_other_balance hEnt' heq (within_of_add hfiti hj))
            (Or.inr (by
              unfold Within addr
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfiti; omega)]
              unfold balanceAddr; omega))
    · intro p hp
      have hwa := within_of_add hst_fit hp
      rw [addr_add_nat a.state p (by unfold Fits at hst_fit; omega)] at hwa
      exact hf_unch_nonstk (addr (a.state + p)) (fun hw => target_apart_fixed hEnt' hw hwa) (Or.inl hwa)
  have hevt5 : e.mkEvent it5 fc = ⟨fc.pc, s0.sp - 16#64,
      [{ write := false, address := s0.sp - 16#64, bytes := 8 },
       { write := false, address := s0.sp - 8#64, bytes := 8 }], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it5, dataAccesses, evalAddrMode, State.readReg64, hfc_sp]
    bv_omega
  have hevt6 : e.mkEvent it6 st6 = ⟨st6.pc, s0.sp, [], none⟩ := by
    rw [hMkEv]; simp [mkEvent, it6, dataAccesses, show st6.sp = s0.sp by rw [st6_eq]; rfl]
  let postEvs := evsC_mk ++ [e.mkEvent it5 fc, e.mkEvent it6 st6]
  refine ⟨st7, postEvs, hwCalleeLifted, hf_run, hf_pc, hf_sp, hf_x0, hf_callee, hf_x18,
    hf_result, hf_unch_nw, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [postEvs]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hAccC_eq, hevsC_eq, hAccCR0, hevt5, hevt6]
    simp [cArgs, s0]
  · dsimp only [postEvs]
    simp only [List.flatMap_append, List.filter_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hAccC_eq, hevsC_eq, hAccCW0, hevt5, hevt6]
    simp [cArgs, s0]
  · have hcallsC : calls e evsC_mk = [] := calls_eq_nil_of_all e evsC_mk hTargetC
    unfold calls at hcallsC ⊢
    dsimp only [postEvs]
    simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hcallsC,
      hevt5, hevt6, Option.map_none, List.append_nil]
  · dsimp only [postEvs]
    simp only [List.length_append, List.length_cons, List.length_nil, hLenC_eq, hevsC_eq, hLenC0]
  · intro ev hev
    have hlowC : ∀ ev' ∈ evsC_mk, (s0.sp - ev'.low).toNat ≤ 16 := by
      intro ev' hev'
      have hlow_mem : ev'.low ∈ evsC.map Event.low := by
        rw [← hLowC_eq]; exact List.mem_map.mpr ⟨ev', hev', rfl⟩
      obtain ⟨evC, hevC, hevC_low⟩ := List.mem_map.mp hlow_mem
      have hevC_sp : evC.low = st5.sp := by
        rw [hevsC_eq] at hevC; exact hLowC0 evC hevC
      have hev_sp : ev'.low = s0.sp - 16#64 := by rw [← hevC_low, hevC_sp, hst5_sp]
      rw [hev_sp, sub_sub_16_toNat]; decide
    simp only [postEvs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with hevC | rfl | rfl
    · exact hlowC ev hevC
    · rw [hevt5]; dsimp only [s0]; rw [sub_sub_16_toNat]; decide
    · rw [hevt6]; dsimp only [s0]; rw [sub_self_toNat]; decide

private theorem eval_fn (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hEnt : spec.entry m a)
    (hBaseAdm : Lantern.Proofs.ARM64.Contract.Admissible (argsList a) (spec.stackBound .arm64 m a)
      (spec.readable m a) (spec.writable m a) e m)
    (hCalleePreset : HasCalleePreset e a.preset) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (Lantern.Proofs.ARM64.Contract.stack e) m a (project e f evs) ∧
      Returned e f ∧
      dataBytes e false evs = expectedReads e m a ∧
      dataBytes e true evs = expectedWrites e m a ∧
      calls e evs = ["lantern_saturating_sub"] ∧
      evs.length = stepBound m a ∧
      stackUse e evs ≤ 16 := by
  rcases hCalleePreset with ⟨hText, hEo, hMkEv, calleeBase, hProg, hReach, hCalleeName, hcLoad, hcNotStack⟩
  let s0 := e.state
  have hsb16 : e.stackBytes = 16 := by simpa [DecreaseBalance.spec] using hBaseAdm.stackBytes
  have hstackIn : ∀ j < 16, stack e (s0.sp - 16#64 + BitVec.ofNat 64 j) := by
    intro j hj
    have hsp16 : 16 ≤ s0.sp.toNat := by simpa [DecreaseBalance.spec, hsb16] using hBaseAdm.stackRoom
    unfold stack; rw [hsb16]
    have htoNat : (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat = s0.sp.toNat - 16 + j := by
      have := s0.sp.isLt
      rw [BitVec.toNat_add, BitVec.toNat_sub, show (16#64 : BitVec 64).toNat = 16 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
      omega
    change s0.sp.toNat - 16 ≤ (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat ∧
      (s0.sp - 16#64 + BitVec.ofNat 64 j).toNat < s0.sp.toNat
    rw [htoNat]; omega
  obtain ⟨sMid, pfxEvs, hPfxWalk, hsMid_run, hsMid_mem_eq, hsMid_sp, hsMid_pc,
      hsMid_x0, hsMid_x2, hsMid_x3, hsMid_x4, hsMid_saved, hsMid_load, hsMid_mem_out,
      hPfxR, hPfxW, hPfxTgt, hPfxLen, hPfxSp⟩ :=
    eval_prefix e m a hEnt hBaseAdm hText hEo hMkEv calleeBase hProg
  obtain ⟨st5, preEvs, hPreWalk, hst5_run, hst5_mem, hst5_sp, hst5_pc, hst5_lr,
      hst5_x0, hst5_x1, hst5_x2, hst5_saved, hPreR, hPreW, hPreCalls, hPreLen, hPreSp⟩ :=
    eval_tail_pre e m a hEnt hMkEv calleeBase hProg hReach sMid
      hsMid_run hsMid_sp hsMid_pc hsMid_x0 hsMid_x2 hsMid_x3 hsMid_x4 hsMid_saved hsMid_load
  obtain ⟨st7, postEvs, hPostWalk, hf_run, hf_pc, hf_sp, hf_x0, hf_callee, hf_x18,
      hf_result, hf_unch_nw, hPostR, hPostW, hPostCalls, hPostLen, hPostSp⟩ :=
    eval_tail_post e m a hEnt hBaseAdm hText hMkEv calleeBase hProg hcLoad hcNotStack hstackIn
      sMid hsMid_mem_eq hsMid_load hsMid_mem_out st5 hst5_run hst5_mem hst5_sp hst5_pc hst5_lr
      hst5_x0 hst5_x1 hst5_x2 hst5_saved
  let evs := pfxEvs ++ (preEvs ++ postEvs)
  have hwFull : DWalk e.prog e.mkEvent 0 e.state st7 evs :=
    hPfxWalk st7 (preEvs ++ postEvs) (hPreWalk st7 postEvs hPostWalk)
  have hFiltStack0 : (DataAccess.addresses ⟨true, s0.sp - 16#64, 8⟩).filter (pubFilter e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    simp [pubFilter, hstackIn j (by omega)]
  have hFiltStack1 : (DataAccess.addresses ⟨true, s0.sp - 8#64, 8⟩).filter (pubFilter e) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    rcases hp with ⟨j, hj, rfl⟩
    have ha : s0.sp - 8#64 + BitVec.ofNat 64 j = s0.sp - 16#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    simp [pubFilter, ha ▸ hstackIn (8 + j) (by omega)]
  have hReads : dataBytes e false evs = expectedReads e m a := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == false) =
        [{ write := false, address := addr a.index, bytes := 8 },
         { write := false, address := addr (a.state + balancesOffset a.preset), bytes := 8 },
         { write := false, address := addr (a.state + balancesOffset a.preset + 8), bytes := 8 },
         { write := false, address := addr (targetBalanceAddr m a), bytes := 8 },
         { write := false, address := addr a.delta, bytes := 8 },
         { write := false, address := s0.sp - 16#64, bytes := 8 },
         { write := false, address := s0.sp - 8#64, bytes := 8 }] := by
      dsimp only [evs]
      simp only [List.flatMap_append, List.filter_append, hPfxR, hPreR, hPostR, List.nil_append]
      rfl
    have hF0 : (DataAccess.addresses ⟨false, s0.sp - 16#64, 8⟩).filter (pubFilter e) = [] := by
      simpa [DataAccess.addresses] using hFiltStack0
    have hF1 : (DataAccess.addresses ⟨false, s0.sp - 8#64, 8⟩).filter (pubFilter e) = [] := by
      simpa [DataAccess.addresses] using hFiltStack1
    unfold dataBytes
    rw [hfl]
    change List.filter (pubFilter e) _ = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append, hF0, hF1]
    simp only [expectedReads, DataAccess.addresses, List.filter_append, List.append_assoc]
  have hWrites : dataBytes e true evs = expectedWrites e m a := by
    have hfl : (evs.flatMap Event.accesses).filter (fun da => da.write == true) =
        [{ write := true, address := s0.sp - 16#64, bytes := 8 },
         { write := true, address := s0.sp - 8#64, bytes := 8 },
         { write := true, address := addr (targetBalanceAddr m a), bytes := 8 }] := by
      dsimp only [evs]
      simp only [List.flatMap_append, List.filter_append, hPfxW, hPreW, hPostW, List.nil_append]
      rfl
    unfold dataBytes
    rw [hfl]
    change List.filter (pubFilter e) _ = _
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_append,
      hFiltStack0, hFiltStack1, List.nil_append]
    simp only [expectedWrites, DataAccess.addresses]
  have hCalls : calls e evs = ["lantern_saturating_sub"] := by
    have hcallsPfx : calls e pfxEvs = [] := calls_eq_nil_of_all e pfxEvs hPfxTgt
    unfold calls at hcallsPfx hPostCalls ⊢
    dsimp only [evs]
    simp only [List.filterMap_append, hcallsPfx, hPreCalls, hPostCalls, List.nil_append, List.append_nil,
      hCalleeName]
  have hLen : evs.length = stepBound m a := by
    dsimp only [evs, stepBound]
    simp only [List.length_append, hPfxLen, hPreLen, hPostLen]
    cases a.preset <;> decide
  have hStack : stackUse e evs ≤ 16 := by
    apply stackUse_le_of_all
    intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with hpfx | hpre | hpost
    · exact hPfxSp ev hpfx
    · exact hPreSp ev hpre
    · exact hPostSp ev hpost
  have hEnt' := hEnt
  rcases hEnt' with ⟨_, hst_fit, _, _, _, _, hidx_fit, _, _, hdlt_fit, _, _⟩
  have hbal_fit : Fits (targetBalanceAddr m a) 8 := targetBalanceAddr_fits hEnt
  have hbo_fits := balancesOffset_fits a.preset
  have hreads_ok : ∀ p ∈ expectedReads e m a, spec.readable m a p ∨ spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [expectedReads, List.mem_filter, List.mem_append, List.mem_map, List.mem_range] at hp
    rcases hp.1 with (((⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · exact Or.inl (Or.inr (Or.inr (Or.inl (within_of_add hidx_fit hj))))
    · exact Or.inl (Or.inl (within_of_le_add (by omega) (by omega) hst_fit hj))
    · exact Or.inl (Or.inl (within_of_le_add (by omega) (by omega) hst_fit hj))
    · exact Or.inr (Or.inl (within_of_add hbal_fit hj))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (within_of_add hdlt_fit hj))))
  have hwrites_ok : ∀ p ∈ expectedWrites e m a, spec.writable m a p ∨ spec.resourceFootprint m a p := by
    intro p hp
    simp only [expectedWrites, List.mem_filter, List.mem_map, List.mem_range] at hp
    rcases hp.1 with ⟨j, hj, rfl⟩
    exact Or.inl (within_of_add hbal_fit hj)
  refine ⟨st7, evs, hwFull, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨hf_pc, hf_sp, hf_callee, hf_x18⟩, hReads, hWrites, hCalls, hLen, hStack⟩
  · exact ⟨hf_x0, hf_result.2⟩
  · intro p hp; dsimp [project] at hp; rw [hWrites] at hp; exact hwrites_ok p hp
  · intro p hp; dsimp [project] at hp; rw [hReads] at hp; exact hreads_ok p hp
  · intro p hnw _ hnst; dsimp [project]; exact hf_unch_nw p hnw hnst
  · intro hne; exact absurd hf_x0 hne
  · intro hne; exact absurd hf_x0 hne
  · intro c hc; dsimp [project] at hc; rw [hCalls] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rw [hc]; simp [DecreaseBalance.spec]
  · dsimp [project]; simpa [DecreaseBalance.spec] using hStack
  · dsimp [project]; rw [hLen]; exact Nat.le_refl _
  · rfl

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hEnt hadm
  rcases hadm with ⟨⟨_, hBaseAdm⟩, hCP⟩
  obtain ⟨f, evs, hw, hGuar, hRet, _⟩ := eval_fn e m a hEnt hBaseAdm hCP
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' r' ⟨evs', hw', hr'⟩
  obtain ⟨hf_eq, hevs_eq⟩ := DWalk.unique hw' hw
  subst hf_eq hevs_eq
  rw [hr']
  exact ⟨hGuar, hRet⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 he1 he2 hadm1 hadm2 hpub hnonsec hex1 hex2
  change Lantern.Proofs.ARM64.Contract.Env at e1 e2
  rcases hadm1 with ⟨⟨_, hadm1⟩, hCP1⟩
  rcases hadm2 with ⟨⟨_, hadm2⟩, hCP2⟩
  obtain ⟨f1', evs1', hw1', _, _, hrds1, hwrs1, hcls1, hlen1, _⟩ :=
    eval_fn e1 m1 a he1 hadm1 hCP1
  obtain ⟨f2', evs2', hw2', _, _, hrds2, hwrs2, hcls2, hlen2, _⟩ :=
    eval_fn e2 m2 a he2 hadm2 hCP2
  rcases hex1 with ⟨evs1, hw1, rfl⟩
  rcases hex2 with ⟨evs2, hw2, rfl⟩
  obtain ⟨hf1_eq, hevs1_eq⟩ := DWalk.unique hw1' hw1
  obtain ⟨hf2_eq, hevs2_eq⟩ := DWalk.unique hw2' hw2
  subst hf1_eq hevs1_eq hf2_eq hevs2_eq
  have hidx_eq : u64At m1 a.index = u64At m2 a.index := by
    apply u64At_eq_of_agree
    intro j hj
    have hw := within_of_add he1.2.2.2.2.2.2.1 hj
    rw [addr_add_nat a.index j (by have := he1.2.2.2.2.2.2.1; unfold Fits at *; omega)] at hw
    exact hnonsec _ (Or.inr (Or.inr (Or.inl hw))) (by dsimp [spec]; exact not_false)
  have hbo_eq : balancesPartOffset m1 a = balancesPartOffset m2 a := by
    apply u64At_eq_of_agree
    intro j hj
    have hbf := balancesOffset_fits a.preset
    have hwin := within_of_le_add (a := a.state) (n := beaconStateMinBytes a.preset)
      (b := a.state + balancesOffset a.preset) (k := 8) (by omega) (by omega) he1.2.1 hj
    rw [addr_add_nat (a.state + balancesOffset a.preset) j (by have := he1.2.1; unfold Fits at *; omega)] at hwin
    exact hnonsec _ (Or.inl hwin) (by dsimp [spec]; exact not_false)
  have htgt_eq : targetBalanceAddr m1 a = targetBalanceAddr m2 a := by
    simp only [targetBalanceAddr, balanceAddr, hidx_eq, hbo_eq]
  have hpf := pubFilter_eq hpub
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [project]
    rw [hrds1, hrds2]
    simp only [expectedReads, htgt_eq, hpf]
  · simp only [project]
    rw [hwrs1, hwrs2]
    simp only [expectedWrites, htgt_eq, hpf]
  · simp only [project]; rw [hcls1, hcls2]
  · simp only [project]; rw [hlen1, hlen2]; cases a.preset <;> rfl

/-! ## Non-vacuity witness -/

section Witness

private def wBase : BitVec 64 := 0x1000#64
private def wCalleeBase : BitVec 64 := 0x2000#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨.minimal, 0x100000, 0x180000, 0x200000⟩
private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords .minimal wBase wCalleeBase)
private def wCalleeProg : Arm64.Program :=
  Arm64.Program.ofWords wCalleeBase Lantern.Models.ARM64.lantern_saturating_sub.words0.toList

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if p = 0x101138#64 then some (some Perm.rw, 0x00#8)
      else if p = 0x101139#64 then some (some Perm.rw, 0x20#8)
      else if p = 0x101140#64 then some (some Perm.rw, 0x01#8)
      else if Within wArgs.state (beaconStateMinBytes .minimal) p then some (some Perm.rw, 0#8)
      else if Within (wArgs.state + 0x2000) 8 p then some (some Perm.rw, 0#8)
      else if Within wArgs.index 8 p then some (some Perm.rw, 0#8)
      else if Within wArgs.delta 8 p then some (some Perm.rw, 0#8)
      else if Within (wSp.toNat - 16) 16 p then some (some Perm.rw, 0#8)
      else if Within wCalleeBase.toNat 28 p then
        (mkCodeMem wCalleeBase wCalleeProg).cells p
      else (mkCodeMem wBase wProg).cells p }

private def wState : Arm64.State :=
  let s0 : Arm64.State := default
  let s1 := s0.writeReg64 (argReg 0) (addr wArgs.state)
  let s2 := s1.writeReg64 (argReg 1) (addr wArgs.index)
  let s3 := s2.writeReg64 (argReg 2) (addr wArgs.delta)
  let s4 := s3.writeReg64 (argReg 30) 0x5000#64
  let s5 := s4.writeReg64 .sp wSp
  { s5 with pc := wBase, mem := wMem, status := .Running }

private def wEnv : Contract.Env where
  state := wState
  prog := wProg
  base := wBase
  textBytes := 48
  calleeName := fun p => if p = wCalleeBase then "lantern_saturating_sub" else ""
  mkEvent := mkEvent
  stackBytes := 16
  entryOffset := 0

private theorem wMem_read8_other (p : BitVec 64)
    (h1 : p ≠ 0x101138#64) (h2 : p ≠ 0x101139#64) (h3 : p ≠ 0x101140#64)
    (h4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p)
    (h5 : ¬Within (wArgs.state + 0x2000) 8 p)
    (h6 : ¬Within wArgs.index 8 p)
    (h7 : ¬Within wArgs.delta 8 p)
    (h8 : ¬Within (wSp.toNat - 16) 16 p)
    (h9 : ¬Within wCalleeBase.toNat 28 p) :
    wMem.cells p = (mkCodeMem wBase wProg).cells p := by
  simp [wMem, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wBase (linkedArr .minimal wBase wCalleeBase) (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wBase (linkedArr .minimal wBase wCalleeBase).toList = wProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi48 : i < 48 := by
    have hlen : wProg.code.length = 48 := by
      rw [wProg, linkedWords, ofWords_code_length, Array.length_toList, linkedArr_size]; decide
    rwa [hlen] at hi
  have haddr : (wProg.base + BitVec.ofNat 64 i).toNat = 0x1000 + i := by
    change (wBase + BitVec.ofNat 64 i).toNat = 0x1000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wBase.toNat = 0x1000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wBase wProg).cells (wProg.base + BitVec.ofNat 64 i) := by
    apply wMem_read8_other
    · intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x1000 + i = 0x101138 at this; omega
    · intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x1000 + i = 0x101139 at this; omega
    · intro h; have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x1000 + i = 0x101140 at this; omega
    · unfold Within; dsimp only [wArgs]; rw [haddr, hmin]; omega
    · unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    · unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    · unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    · unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
    · unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]; omega
  change wMem.read8 (wProg.base + BitVec.ofNat 64 i) = wProg.code[i] ∧
    wMem.perm (wProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wProg.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wCalleeProg_loaded : wCalleeProg.CodeLoaded wMem := by
  have hbaseLoad := mkCodeMem_codeLoaded wCalleeBase
    Lantern.Models.ARM64.lantern_saturating_sub.words0 (by decide) (by decide)
  have heqProg : Arm64.Program.ofWords wCalleeBase
      Lantern.Models.ARM64.lantern_saturating_sub.words0.toList = wCalleeProg := rfl
  rw [heqProg] at hbaseLoad
  unfold Arm64.Program.CodeLoaded at hbaseLoad ⊢
  refine ⟨hbaseLoad.1, hbaseLoad.2.1, fun i hi => ?_⟩
  have hi28 : i < 28 := by
    have hlen : wCalleeProg.code.length = 28 := by
      rw [wCalleeProg, ofWords_code_length]; decide
    rwa [hlen] at hi
  have haddr : (wCalleeProg.base + BitVec.ofNat 64 i).toNat = 0x2000 + i := by
    change (wCalleeBase + BitVec.ofNat 64 i).toNat = 0x2000 + i
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      show wCalleeBase.toNat = 0x2000 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hpt := hbaseLoad.2.2 i hi
  have hcell : wMem.cells (wCalleeProg.base + BitVec.ofNat 64 i) =
      (mkCodeMem wCalleeBase wCalleeProg).cells (wCalleeProg.base + BitVec.ofNat 64 i) := by
    have h1 : wCalleeProg.base + BitVec.ofNat 64 i ≠ 0x101138#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x2000 + i = 0x101138 at this; omega
    have h2 : wCalleeProg.base + BitVec.ofNat 64 i ≠ 0x101139#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x2000 + i = 0x101139 at this; omega
    have h3 : wCalleeProg.base + BitVec.ofNat 64 i ≠ 0x101140#64 := fun h => by
      have := congrArg BitVec.toNat h; rw [haddr] at this; change 0x2000 + i = 0x101140 at this; omega
    have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
    have h4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [wArgs]; rw [haddr, hmin]; omega
    have h5 : ¬Within (wArgs.state + 0x2000) 8 (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    have h6 : ¬Within wArgs.index 8 (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    have h7 : ¬Within wArgs.delta 8 (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; dsimp only [wArgs]; rw [haddr]; omega
    have h8 : ¬Within (wSp.toNat - 16) 16 (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; rw [haddr, show wSp.toNat = 0x400000 from rfl]; omega
    have h9 : Within wCalleeBase.toNat 28 (wCalleeProg.base + BitVec.ofNat 64 i) := by
      unfold Within; rw [haddr, show wCalleeBase.toNat = 0x2000 from rfl]; omega
    simp [wMem, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  change wMem.read8 (wCalleeProg.base + BitVec.ofNat 64 i) = wCalleeProg.code[i] ∧
    wMem.perm (wCalleeProg.base + BitVec.ofNat 64 i) = some Perm.rx ∧
    wMem.isLazyFree (wCalleeProg.base + BitVec.ofNat 64 i) = false
  exact ⟨by rw [Arm64.Memory.read8, hcell]; exact hpt.1,
    by rw [Arm64.Memory.perm, hcell]; exact hpt.2.1,
    by rw [Arm64.Memory.isLazyFree, hcell]; exact hpt.2.2⟩

private theorem wCalleePreset : HasCalleePreset wEnv .minimal := by
  refine ⟨rfl, rfl, rfl, wCalleeBase, rfl, ?_, by decide, wCalleeProg_loaded, ?_⟩
  · unfold CallReach callImm callOff; decide
  · intro p hw hst
    unfold Within at hw; unfold stack at hst
    change 0x2000 ≤ p.toNat ∧ p.toNat < 0x2000 + 28 at hw
    change 0x400000 - 16 ≤ p.toNat ∧ p.toNat < 0x400000 at hst
    omega

private theorem wMem_bo : balancesPartOffset wMem.read8 wArgs = 0x2000 := by
  unfold balancesPartOffset balancesOffset wArgs wMem
  decide

private theorem wMem_bc : balancesCount wMem.read8 wArgs = 1 := by
  unfold balancesCount balancesOffset wArgs wMem
  decide

private theorem wMem_idx : u64At wMem.read8 wArgs.index = 0 := by
  unfold u64At wArgs wMem
  decide

private theorem wMem_rw_perm (p : BitVec 64)
    (hp : Within wArgs.state (beaconStateMinBytes .minimal) p ∨
          Within (wArgs.state + 0x2000) 8 p ∨
          Within wArgs.index 8 p ∨
          Within wArgs.delta 8 p ∨
          Within (wSp.toNat - 16) 16 p) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hcell : ∃ b, wMem.cells p = some (some Perm.rw, b) := by
    by_cases h1 : p = 0x101138#64
    · subst h1; exact ⟨_, rfl⟩
    · by_cases h2 : p = 0x101139#64
      · subst h2; exact ⟨_, rfl⟩
      · by_cases h3 : p = 0x101140#64
        · subst h3; exact ⟨_, rfl⟩
        · rcases hp with h | h | h | h | h
          · exact ⟨0#8, by simp [wMem, h1, h2, h3, h]⟩
          · exact ⟨0#8, by
              have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
              have hn4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; rw [hmin]; omega
              simp [wMem, h1, h2, h3, hn4, h]⟩
          · exact ⟨0#8, by
              have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
              have hn4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; rw [hmin]; omega
              have hn5 : ¬Within (wArgs.state + 0x2000) 8 p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; omega
              simp [wMem, h1, h2, h3, hn4, hn5, h]⟩
          · exact ⟨0#8, by
              have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
              have hn4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; rw [hmin]; omega
              have hn5 : ¬Within (wArgs.state + 0x2000) 8 p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; omega
              have hn6 : ¬Within wArgs.index 8 p := by
                unfold Within at h ⊢; dsimp only [wArgs] at h ⊢; omega
              simp [wMem, h1, h2, h3, hn4, hn5, hn6, h]⟩
          · exact ⟨0#8, by
              have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
              have hwsp : wSp.toNat = 0x400000 := rfl
              unfold Within at h; rw [hwsp] at h
              have hn4 : ¬Within wArgs.state (beaconStateMinBytes .minimal) p := by
                unfold Within; dsimp only [wArgs]; rw [hmin]; omega
              have hn5 : ¬Within (wArgs.state + 0x2000) 8 p := by
                unfold Within; dsimp only [wArgs]; omega
              have hn6 : ¬Within wArgs.index 8 p := by
                unfold Within; dsimp only [wArgs]; omega
              have hn7 : ¬Within wArgs.delta 8 p := by
                unfold Within; dsimp only [wArgs]; omega
              simp [wMem, h1, h2, h3, Within, hwsp, h]⟩
  rcases hcell with ⟨b, hb⟩
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hb, Perm.rw, Perm.rwx]

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMem.read8, wArgs, ?_, ⟨⟨⟨.minimal, wCalleePreset⟩, ?_⟩, wCalleePreset⟩⟩
  · show DecreaseBalance.entry wMem.read8 wArgs
    unfold DecreaseBalance.entry
    rw [wMem_bo, wMem_bc, wMem_idx]
    unfold Fits Apart beaconStateMinBytes wArgs
    decide
  · refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 => decide +revert
          | 1 => decide +revert
          | 2 => decide +revert
          | _ + 3 => change _ < 3 at hi; omega
        argFit := by
          intro x hx
          simp only [argsList, DecreaseBalance.argsList, wArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        spAligned := by decide
        stackBytes := rfl
        stackRoom := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 16 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 48 at hc
        rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
      · intro hr
        have hmin : beaconStateMinBytes .minimal = 0x1be8 := rfl
        rcases hr with h1 | h2 | h3 | h4
        · unfold Within at h1; dsimp only [wArgs] at h1; rw [hmin] at h1; omega
        · unfold Within at h2; change _ ≤ p.toNat ∧ p.toNat < _ at h2; rw [wMem_bo, wMem_bc] at h2; dsimp only [wArgs] at h2; omega
        · unfold Within at h3; dsimp only [wArgs] at h3; omega
        · unfold Within at h4; dsimp only [wArgs] at h4; omega
      · intro hw
        change Within (targetBalanceAddr wMem.read8 wArgs) 8 p at hw
        unfold Within targetBalanceAddr balanceAddr at hw
        rw [wMem_bo, wMem_idx] at hw; dsimp only [wArgs] at hw; omega
    · intro p hw hc
      change Within (targetBalanceAddr wMem.read8 wArgs) 8 p at hw
      unfold Within targetBalanceAddr balanceAddr at hw
      rw [wMem_bo, wMem_idx] at hw; dsimp only [wArgs] at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 48 at hc
      rw [show wBase.toNat = 0x1000 from rfl] at hc; omega
    · intro p hp
      change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
      apply wMem_rw_perm
      right; right; right; right
      unfold stack at hp; exact hp
    · intro p hp
      refine (wMem_rw_perm p ?_).1
      rcases hp with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · right; left
        change Within (wArgs.state + balancesPartOffset wMem.read8 wArgs) (8 * balancesCount wMem.read8 wArgs) p at h2
        unfold Within at h2 ⊢; rw [wMem_bo, wMem_bc] at h2; dsimp only [wArgs] at h2 ⊢; omega
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · intro p hp
      change wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true
      apply wMem_rw_perm
      right; left
      change Within (targetBalanceAddr wMem.read8 wArgs) 8 p at hp
      unfold targetBalanceAddr balanceAddr at hp
      rw [wMem_bo, wMem_idx] at hp
      exact hp

end Witness

end Lantern.Proofs.ARM64.lantern_decrease_balance

namespace Lantern.ARM64.lantern_decrease_balance

abbrev machine : Lantern.Contract.Machine Lantern.Reference.DecreaseBalance.Args :=
  Lantern.Proofs.ARM64.lantern_decrease_balance.machine

abbrev stepBound :
    Lantern.Reference.Memory → Lantern.Reference.DecreaseBalance.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_decrease_balance.stepBound

theorem equal :
    Lantern.Reference.DecreaseBalance.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_decrease_balance.equal

theorem publicTrace :
    Lantern.Reference.DecreaseBalance.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_decrease_balance.publicTrace

theorem nonVacuity :
    ∃ e m a, Lantern.Reference.DecreaseBalance.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_decrease_balance.nonVacuity

end Lantern.ARM64.lantern_decrease_balance
