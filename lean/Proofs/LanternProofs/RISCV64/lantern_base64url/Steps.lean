import LanternProofs.RISCV64.lantern_base64url.SailExec

/-!
Symbolic CPU transitions, event projection, `ExecWalk`, `fixEnv`, and per-instruction
`stepScalar` stepping lemmas for `lantern_base64url` on RV64GC.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_base64url

open LeanRV64D
open LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract

/-! ## Fast byte lookup in `imageCodeBytes` -/

def expectedCodeBytes : List (BitVec 8) := [
  0x97#8, 0x0f#8, 0x00#8, 0x00#8, 0x93#8, 0x8f#8, 0x0f#8, 0x0e#8, 0x0d#8, 0x43#8, 0x63#8, 0xe9#8, 0x65#8, 0x06#8, 0x83#8, 0x42#8,
  0x05#8, 0x00#8, 0xc2#8, 0x02#8, 0x03#8, 0x43#8, 0x15#8, 0x00#8, 0x22#8, 0x03#8, 0xb3#8, 0xe2#8, 0x62#8, 0x00#8, 0x03#8, 0x43#8,
  0x25#8, 0x00#8, 0xb3#8, 0xe2#8, 0x62#8, 0x00#8, 0x0d#8, 0x05#8, 0xf5#8, 0x15#8, 0x13#8, 0xd3#8, 0x22#8, 0x01#8, 0xb3#8, 0x83#8,
  0x6f#8, 0x00#8, 0x83#8, 0xc3#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x13#8, 0xd3#8, 0xc2#8, 0x00#8,
  0x13#8, 0x73#8, 0xf3#8, 0x03#8, 0xb3#8, 0x83#8, 0x6f#8, 0x00#8, 0x83#8, 0xc3#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8,
  0x05#8, 0x06#8, 0x13#8, 0xd3#8, 0x62#8, 0x00#8, 0x13#8, 0x73#8, 0xf3#8, 0x03#8, 0xb3#8, 0x83#8, 0x6f#8, 0x00#8, 0x83#8, 0xc3#8,
  0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x13#8, 0xf3#8, 0xf2#8, 0x03#8, 0xb3#8, 0x83#8, 0x6f#8, 0x00#8,
  0x83#8, 0xc3#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x79#8, 0xb7#8, 0xb1#8, 0xcd#8, 0x83#8, 0x42#8,
  0x05#8, 0x00#8, 0xc2#8, 0x02#8, 0x09#8, 0x43#8, 0x63#8, 0xe7#8, 0x65#8, 0x00#8, 0x03#8, 0x43#8, 0x15#8, 0x00#8, 0x22#8, 0x03#8,
  0xb3#8, 0xe2#8, 0x62#8, 0x00#8, 0x13#8, 0xd3#8, 0x22#8, 0x01#8, 0xb3#8, 0x83#8, 0x6f#8, 0x00#8, 0x83#8, 0xc3#8, 0x03#8, 0x00#8,
  0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x13#8, 0xd3#8, 0xc2#8, 0x00#8, 0x13#8, 0x73#8, 0xf3#8, 0x03#8, 0xb3#8, 0x83#8,
  0x6f#8, 0x00#8, 0x83#8, 0xc3#8, 0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x09#8, 0x43#8, 0x63#8, 0xed#8,
  0x65#8, 0x00#8, 0x13#8, 0xd3#8, 0x62#8, 0x00#8, 0x13#8, 0x73#8, 0xf3#8, 0x03#8, 0xb3#8, 0x83#8, 0x6f#8, 0x00#8, 0x83#8, 0xc3#8,
  0x03#8, 0x00#8, 0x23#8, 0x00#8, 0x76#8, 0x00#8, 0x05#8, 0x06#8, 0x82#8, 0x80#8
]

set_option maxRecDepth 262144 in
theorem patchedCodeBytes_eq_expected : patchedCodeBytes = expectedCodeBytes := by decide +kernel

theorem expectedCodeBytes_length : expectedCodeBytes.length = codeSize := by rfl

def expectedHalfAt (off : Nat) : BitVec 16 :=
  (expectedCodeBytes[off + 1]!).append (expectedCodeBytes[off]!)

def expectedWordAt (off : Nat) : BitVec 32 :=
  (expectedHalfAt (off + 2)).append (expectedHalfAt off)

private theorem list_getElem!_eq {α : Type} [Inhabited α] :
    ∀ (l : List α) (i : Nat) (h : i < l.length), l[i]! = l[i]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, h => by
    simpa using list_getElem!_eq tl i (Nat.lt_of_succ_lt_succ h)

theorem imageCodeBytes_lt_codeSize (k : Nat) (hk : k < codeSize) :
    imageCodeBytes[k]'(by rw [imageCodeBytes_length]; exact Nat.lt_trans hk (by decide : codeSize < textSize)) =
      expectedCodeBytes[k]'(by rw [expectedCodeBytes_length]; exact hk) := by
  have hp : k < patchedCodeBytes.length := by rw [patchedCodeBytes_length]; exact hk
  have hp1 : k < (patchedCodeBytes ++ List.replicate 6 0#8).length := by
    rw [List.length_append]; omega
  simp only [imageCodeBytes, List.getElem_append_left hp1, List.getElem_append_left hp]
  have hcongr := congrArg (fun (l : List (BitVec 8)) => l[k]!) patchedCodeBytes_eq_expected
  rw [list_getElem!_eq patchedCodeBytes k hp,
      list_getElem!_eq expectedCodeBytes k (by rw [expectedCodeBytes_length]; exact hk)] at hcongr
  exact hcongr

def CodeLoaded (base : Addr) (mem : Lantern.Reference.Memory) : Prop :=
  ∀ (k : Nat) (hk : k < textSize),
    mem (base + BitVec.ofNat 64 k) = imageCodeBytes[k]'(by rw [imageCodeBytes_length]; exact hk)

theorem CodeLoaded.writeMem1_outside {base : Addr} {mem : Lantern.Reference.Memory}
    (hload : CodeLoaded base mem) (hplaced : RAMWindow base textSize) (a : Addr) (v : BitVec 8)
    (hout : ¬Lantern.Reference.Within base.toNat textSize a) :
    CodeLoaded base (writeMem1 mem a v) := by
  intro k hk
  have hne : base + BitVec.ofNat 64 k ≠ a := by
    intro heq
    apply hout
    unfold Lantern.Reference.Within
    have hno := hplaced.noWrap
    have hklt : k < 2 ^ 64 := by omega
    have hsum : base.toNat + k < 2 ^ 64 := by omega
    rw [← heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hsum]
    omega
  simp [writeMem1, hne, hload k hk]

private theorem append4_eq (b3 b2 b1 b0 : BitVec 8) :
    (((b3.append b2).append b1).append b0) = (b3.append b2).append (b1.append b0) := by
  change (((b3 ++ b2) ++ b1) ++ b0) = (b3 ++ b2) ++ (b1 ++ b0)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1, show i < 8 + 8 by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, show ¬(i - 8 < 8) by omega, show i - (8 + 8) < 8 by omega,
          show i - 8 - 8 = i - (8 + 8) by omega]
      · simp [h1, h2, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
          show ¬(i - (8 + 8) < 8) by omega, show i - 8 - 8 - 8 = i - (8 + 8) - 8 by omega]

private theorem bv_ofNat_add_one (off : Nat) :
    BitVec.ofNat 64 off + 1#64 = BitVec.ofNat 64 (off + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

theorem readValue2_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 2 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off := by
  have hct : codeSize ≤ textSize := by decide
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, h1, hload off (by omega), hload (off + 1) (by omega),
      imageCodeBytes_lt_codeSize off (by omega), imageCodeBytes_lt_codeSize (off + 1) (by omega)]
  simp only [expectedHalfAt]
  rw [list_getElem!_eq expectedCodeBytes (off + 1) (by rw [expectedCodeBytes_length]; omega),
      list_getElem!_eq expectedCodeBytes off (by rw [expectedCodeBytes_length]; omega)]

theorem readValue4_at {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 4 = expectedWordAt off := by
  have hct : codeSize ≤ textSize := by decide
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, bv_ofNat_add_one]
  rw [readValue, readValue, readValue, readValue, h1, h2, h3,
      hload off (by omega), hload (off + 1) (by omega),
      hload (off + 2) (by omega), hload (off + 3) (by omega),
      imageCodeBytes_lt_codeSize off (by omega),
      imageCodeBytes_lt_codeSize (off + 1) (by omega),
      imageCodeBytes_lt_codeSize (off + 2) (by omega),
      imageCodeBytes_lt_codeSize (off + 3) (by omega),
      append4_eq]
  simp only [expectedWordAt, expectedHalfAt]
  rw [list_getElem!_eq expectedCodeBytes (off + 3) (by rw [expectedCodeBytes_length]; omega),
      list_getElem!_eq expectedCodeBytes (off + 2) (by rw [expectedCodeBytes_length]; omega),
      list_getElem!_eq expectedCodeBytes (off + 1) (by rw [expectedCodeBytes_length]; omega),
      list_getElem!_eq expectedCodeBytes off (by rw [expectedCodeBytes_length]; omega)]

theorem readValue2_of_word {base : Addr} {mem : Lantern.Reference.Memory} {off : Nat}
    (hload : CodeLoaded base mem) (hfit : off + 4 ≤ codeSize) :
    readValue mem (base + BitVec.ofNat 64 off) 2 = expectedHalfAt off :=
  readValue2_at hload (by omega)

/-! ## Symbolic transition, events, `ExecWalk`, and `fixEnv` -/

instance (a : Addr) (n : Nat) : Decidable (RAMWindow a n) := by
  unfold RAMWindow; infer_instance

def cregReg (rs : cregidx) : Reg :=
  match creg2reg_idx rs with
  | .Regidx r => r

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) rd (s.pc + (imm ++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 &&& imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SLLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 <<< shamt.toNat)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + s.reg rs2)
  | .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ||| s.reg rs2)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BEQ)) =>
      { s with pc := if s.reg rs1 = s.reg rs2 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      { s with pc := if s.reg rs1 < s.reg rs2 then s.pc + imm.signExtend 64 else (cpuAdvance s 4).pc }
  | .Make_instruction_J (.JAL (imm, .Regidx rd)) =>
      cpuPut { s with pc := s.pc + imm.signExtend 64 } rd (cpuAdvance s 4).pc
  | .Make_instruction_J (.JALR (imm, .Regidx rs1, .Regidx rd)) =>
      cpuPut { s with pc := (s.reg rs1 + imm.signExtend 64) &&& (~~~1#64) } rd (cpuAdvance s 4).pc
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1)) =>
      cpuPut (cpuAdvance s 4) rd ((s.mem (s.reg rs1 + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := writeMem1 s.mem (s.reg rs1 + imm.signExtend 64) ((s.reg rs2).setWidth 8) }
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_SLLI (shamt, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd <<< shamt.toNat)
  | .Make_instruction_C (.C_J imm) =>
      { s with pc := s.pc + (imm +++ 0#1).signExtend 64 }
  | .Make_instruction_C (.C_BEQZ (imm, rs)) =>
      { s with pc := if s.reg (cregReg rs) = 0#64 then s.pc + (imm +++ 0#1).signExtend 64 else (cpuAdvance s 2).pc }
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | _ => s

def instrAccesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_L (.LOAD (imm, .Regidx base, _, _, width)) =>
      [⟨false, s.reg base + imm.signExtend 64, width.toNat⟩]
  | .Make_instruction_S (.STORE (imm, _, .Regidx base, width)) =>
      [⟨true, s.reg base + imm.signExtend 64, width.toNat⟩]
  | _ => []

def isRetInst : instruction → Bool
  | .Make_instruction_C (.C_JR (.Regidx rs1)) => rs1 == 1#5
  | _ => false

def mkEvent (s : CPU) (inst : instruction) : Event :=
  { pc := s.pc
    sp := s.reg 2#5
    accesses := instrAccesses s inst
    target := none }

inductive ExecWalk : SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {inst : instruction} :
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = true →
      StateAgrees m' (cpuStep s inst) →
      ExecWalk m s m' (cpuStep s inst) [mkEvent s inst]
  | step {m m' mf : SailMachine} {s sf : CPU} {inst : instruction} {evs : List Event} :
      stepScalar.run m = .ok (some inst) m' →
      isRetInst inst = false →
      StateAgrees m' (cpuStep s inst) →
      ExecWalk m' (cpuStep s inst) mf sf evs →
      ExecWalk m s mf sf (mkEvent s inst :: evs)

theorem ExecWalk.unique {m mf1 mf2 : SailMachine} {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : ExecWalk m s mf1 sf1 evs1) (w2 : ExecWalk m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last hstep1 hret1 _ =>
    cases w2 with
    | last hstep2 _ _ =>
      rw [hstep1] at hstep2
      cases hstep2
      exact ⟨rfl, rfl, rfl⟩
    | step hstep2 hret2 _ _ =>
      rw [hstep1] at hstep2
      cases hstep2
      exact absurd hret1 (by rw [hret2]; decide)
  | step hstep1 hret1 _ rest1 ih =>
    cases w2 with
    | last hstep2 hret2 _ =>
      rw [hstep1] at hstep2
      cases hstep2
      exact absurd hret2 (by rw [hret1]; decide)
    | step hstep2 _ _ rest2 =>
      rw [hstep1] at hstep2
      cases hstep2
      obtain ⟨h1, h2, h3⟩ := ih rest2
      exact ⟨h1, h2, by rw [h3]⟩

def fixEnv (e : Lantern.Proofs.RISCV64.Contract.Env) : Prop :=
  e.entryOffset = 0 ∧
  e.textBytes = textSize ∧
  e.base.toNat % 2 = 0 ∧
  e.board = ScalarBoard e.sail ∧
  e.view = StateAgrees e.sail e.cpu ∧
  e.placed = RAMWindow e.base textSize ∧
  e.imageRead = CodeLoaded e.base e.cpu.mem ∧
  e.canRead = (fun a n => decide (RAMWindow a n)) ∧
  e.canWrite = (fun a n => decide (RAMWindow a n)) ∧
  e.execRun = ExecWalk

/-! ## Address / fetch / sign-extension helpers -/

private theorem pc_mod2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hbase2 : base.toNat % 2 = 0)
    (hoff : off < textSize) (hoff2 : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hno := hplaced.noWrap
  have hts : textSize = 288 := rfl
  have hlt1 : off < 2 ^ 64 := by omega
  have hlt2 : base.toNat + off < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
  omega

private theorem win2_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 2 :=
  hplaced.offset (k := off) (size := 2) (by omega)

private theorem win4_at {base : Addr} {off : Nat}
    (hplaced : RAMWindow base textSize) (hfit : off + 4 ≤ textSize) :
    RAMWindow (base + BitVec.ofNat 64 off) 4 :=
  hplaced.offset (k := off) (size := 4) (by omega)

private theorem base_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hct : codeSize ≤ textSize := by decide
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase2 (by omega) hoff2,
          win4_at hplaced (by omega), ?_, ?_⟩
  · rw [readValue4_at hload hfit, hw]
  · rw [readValue2_of_word hload hfit, hrvc]

private theorem rvc_fetch_pre {base : Addr} {s : CPU} {off : Nat}
    (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    readValue s.mem s.pc 2 = hw ∧
    isRVC hw = true := by
  have hfit4 : off + 4 ≤ textSize := by
    have : codeSize + 2 ≤ textSize := by decide
    omega
  rw [hpc]
  refine ⟨pc_mod2_at hplaced hbase2 (by omega) hoff2,
          win2_at hplaced hfit4,
          fun _ => win4_at hplaced hfit4,
          ?_, hrvc⟩
  rw [readValue2_at hload hfit, hhw]

private theorem signExtend_idem_le {w1 w2 w3 : Nat} (h12 : w1 ≤ w2) (hpos : 0 < w1) (x : BitVec w1) :
    (x.signExtend w2).signExtend w3 = x.signExtend w3 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases hi2 : i < w2
  · simp only [hi2, ↓reduceIte]
    by_cases hi1 : i < w1
    · simp [hi1]
    · simp [hi1]
  · simp only [hi2, ↓reduceIte]
    have hnot1 : ¬(i < w1) := by omega
    simp only [hnot1, ↓reduceIte]
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_signExtend]
    have hsub : w2 - 1 < w2 := by omega
    by_cases hlt : w2 - 1 < w1
    · have hw : w2 - 1 = w1 - 1 := by omega
      rw [hw]
      simp [show w1 - 1 < w2 by omega, show w1 - 1 < w1 by omega, BitVec.msb_eq_getLsbD_last]
    · simp [hsub, hlt]

private theorem append0_signExtend_even {w : Nat} (imm : BitVec w) :
    ((imm +++ 0#1).signExtend 64).toNat % 2 = 0 := by
  have h0 : ((imm +++ 0#1).signExtend 64).getLsbD 0 = false := by
    rw [BitVec.getLsbD_signExtend]
    have hgt : 0 < w + 1 := Nat.succ_pos w
    have happ : (imm +++ 0#1)[0] = false := by
      change (imm ++ 0#1)[0] = false
      rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_append]
      simp
    simp [hgt, happ]
  change ((imm +++ 0#1).signExtend 64).toNat.testBit 0 = false at h0
  rw [Nat.testBit_zero] at h0
  simp_all

/-! ## Parameterized per-instruction `stepScalar` lemmas -/

theorem step_auipc {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 20} {rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))) m) :
    let inst : instruction := .Make_instruction_U (.UTYPE (imm, .Regidx rd, .AUIPC))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_UTYPE_AUIPC (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd imm
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_addi {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 12} {rs1 rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m) :
    let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_ITYPE_ADDI (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd rs1 imm
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_andi {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 12} {rs1 rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))) m) :
    let inst : instruction := .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ANDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_ITYPE_ANDI (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd rs1 imm
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_srli {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {shamt : BitVec 6} {rs1 rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))) m) :
    let inst : instruction := .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_SHIFTIOP_SRLI (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd rs1 shamt
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_add {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {rs2 rs1 rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))) m) :
    let inst : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .ADD))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_RTYPE_ADD (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd rs1 rs2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_or {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {rs2 rs1 rd : Reg}
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR))) m) :
    let inst : instruction := .Make_instruction_R (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, .OR))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hex := run_RTYPE_OR (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) rd rs1 rs2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_bltu {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 13} {rs2 rs1 : Reg} (himm2 : (imm.signExtend 64).toNat % 2 = 0)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m) :
    let inst : instruction := .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hex := run_BTYPE_BLTU (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) hboardNext rs1 rs2 imm himm2 hm2
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch m s hagree hboard 4 inst (decide (s.reg rs1 < s.reg rs2)) (s.pc + imm.signExtend 64)
      (by simpa [decide_eq_true_eq] using hex)
  have hagree'' : StateAgrees m' (cpuStep s inst) := by
    by_cases hcmp : s.reg rs1 < s.reg rs2
    · simpa [inst, cpuStep, hcmp] using hagree'
    · simpa [inst, cpuStep, hcmp] using hagree'
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree''⟩

theorem step_lbu {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 12} {rs1 rd : Reg}
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 1)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1))) m) :
    let inst : instruction := .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, true, 1))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc)
  have hramNext := hagree.ram.of_mem_eq (after := setNextPC m (cpuAdvance s 4).pc) rfl
  have hex := run_LOAD_byte (setNextPC m (cpuAdvance s 4).pc) s (hagree.regs.next _) hboardNext hramNext rs1 rd imm hwin
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr m s hagree hboard 4 inst rd _ hex
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

theorem step_sb {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ codeSize) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : expectedWordAt off = w) (hrvc : isRVC (expectedHalfAt off) = false)
    {imm : BitVec 12} {rs2 rs1 : Reg}
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 1)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1))) m) :
    let inst : instruction := .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 1))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin4, hrv4, hnrvc⟩ :=
    base_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hw hrvc
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_store_byte m s hagree hboard rs1 rs2 imm hwin
  exact ⟨m', stepScalar_base m m' s hagree hboard hm2 hwin4 w hrv4 hnrvc inst hdec hret, hboard', hagree'⟩

/-! ## Parameterized compressed (`RVC`) stepping lemmas -/

theorem step_c_li {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {imm : BitVec 6} {rd : Reg}
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m) :
    let inst : instruction := .Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx 0#5, .Regidx rd, .ADDI))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    rfl
  have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) imm
  have hexec0 := run_ITYPE_ADDI (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) rd 0#5 (imm.signExtend 12)
  have hzero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  rw [hzero, BitVec.zero_add, himm] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp rd _ hexpand hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree'⟩

theorem step_c_addi {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {imm : BitVec 6} {rsd : Reg}
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))) m) :
    let inst : instruction := .Make_instruction_C (.C_ADDI (imm, .Regidx rsd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_I (.ITYPE (imm.signExtend 12, .Regidx rsd, .Regidx rsd, .ADDI))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    rfl
  have himm : (imm.signExtend 12).signExtend 64 = imm.signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) imm
  have hexec0 := run_ITYPE_ADDI (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) rsd rsd (imm.signExtend 12)
  rw [himm] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp rsd _ hexpand hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree'⟩

theorem step_c_slli {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {shamt : BitVec 6} {rsd : Reg}
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SLLI (shamt, .Regidx rsd))) m) :
    let inst : instruction := .Make_instruction_C (.C_SLLI (shamt, .Regidx rsd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rsd, .Regidx rsd, .SLLI))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    rfl
  have hexec0 := run_SHIFTIOP_SLLI (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) rsd rsd shamt
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_gpr_expanded m s hagree hboard 2 inst exp rsd _ hexpand hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree'⟩

theorem step_c_j {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {imm : BitVec 11}
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_J imm)) m) :
    let inst : instruction := .Make_instruction_C (.C_J imm)
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let imm21 : BitVec 21 := (imm +++ 0#1).signExtend 21
  let exp : instruction := .Make_instruction_J (.JAL (imm21, .Regidx 0#5))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    rfl
  have himm : imm21.signExtend 64 = (imm +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) (imm +++ 0#1)
  have himm2 : (imm21.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even imm
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec0 := run_JAL (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) hboardNext 0#5 imm21
    (cpuAdvance s 2).pc (lookup_setNextPC m _) himm2 hm2
  rw [himm] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hagree hboard 2 inst exp _ hexpand hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree'⟩

theorem step_c_beqz {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {imm : BitVec 8} {rs : cregidx}
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_BEQZ (imm, rs))) m) :
    let inst : instruction := .Make_instruction_C (.C_BEQZ (imm, rs))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let imm13 : BitVec 13 := (imm +++ 0#1).signExtend 13
  let rs1 : Reg := cregReg rs
  let exp : instruction := .Make_instruction_B (.BTYPE (imm13, .Regidx 0#5, .Regidx rs1, .BEQ))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    cases rs
    rfl
  have himm : imm13.signExtend 64 = (imm +++ 0#1).signExtend 64 :=
    signExtend_idem_le (by decide) (by decide) (imm +++ 0#1)
  have himm2 : (imm13.signExtend 64).toNat % 2 = 0 := by
    rw [himm]; exact append0_signExtend_even imm
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec0 := run_BTYPE_BEQ (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) hboardNext rs1 0#5 imm13 himm2 hm2
  have hzero : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  rw [hzero, himm] at hexec0
  obtain ⟨m', hret, hboard', hagree'⟩ :=
    retire_branch_expanded m s hagree hboard 2 inst exp (decide (s.reg rs1 = 0#64)) (s.pc + (imm +++ 0#1).signExtend 64)
      hexpand (by simpa [decide_eq_true_eq] using hexec0)
  have hagree'' : StateAgrees m' (cpuStep s inst) := by
    by_cases hcmp : s.reg rs1 = 0#64
    · simpa [inst, cpuStep, rs1, hcmp] using hagree'
    · simpa [inst, cpuStep, rs1, hcmp] using hagree'
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree''⟩

theorem step_c_jr {base : Addr} {m : SailMachine} {s : CPU} {off : Nat}
    (hboard : ScalarBoard m) (hagree : StateAgrees m s) (hplaced : RAMWindow base textSize)
    (hbase2 : base.toNat % 2 = 0) (hload : CodeLoaded base s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ codeSize) (hoff2 : off % 2 = 0)
    {hw : BitVec 16} (hhw : expectedHalfAt off = hw) (hrvc : isRVC hw = true)
    {rs1 : Reg} (hrs2 : (s.reg rs1).toNat % 2 = 0)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_JR (.Regidx rs1))) m) :
    let inst : instruction := .Make_instruction_C (.C_JR (.Regidx rs1))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees m' (cpuStep s inst) := by
  intro inst
  obtain ⟨hm2, hwin2, hwin4, hrv2, hrvc'⟩ :=
    rvc_fetch_pre hplaced hbase2 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx rs1, .Regidx 0#5))
  have hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    rfl
  have hboardNext := hboard.of_system (SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc)
  have hexec0 := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (hagree.regs.next _) hboardNext rs1 0#5
    (cpuAdvance s 2).pc (lookup_setNextPC m _) hrs2
  obtain ⟨m', hret, hboard', hagree'⟩ := retire_jump_expanded m s hagree hboard 2 inst exp _ hexpand hexec0
  exact ⟨m', stepScalar_rvc m m' s hagree hboard hm2 hwin2 hwin4 hw hrv2 hrvc' inst hdec hret, hboard', hagree'⟩

end Lantern.Proofs.RISCV64.lantern_base64url
end
