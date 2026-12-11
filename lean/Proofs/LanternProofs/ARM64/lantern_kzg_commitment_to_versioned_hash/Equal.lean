import LanternReference.KzgCommitmentToVersionedHash
import LanternModels.ARM64.lantern_kzg_commitment_to_versioned_hashImage
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.lantern_sha256_short.Equal

/-!
Formal ARM64 (`Armv8.0-A`, AAPCS64) equivalence and public-trace proof for
`lantern_kzg_commitment_to_versioned_hash` (`docs/reference/block-processing.md`,
Role L1, calls `lantern_sha256_short`).
-/
namespace Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_kzg_commitment_to_versioned_hash
open Lantern.Reference
open Lantern.Reference.KzgCommitmentToVersionedHash
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.KzgCommitmentToVersionedHash.spec
abbrev argsList := Lantern.Reference.KzgCommitmentToVersionedHash.argsList
abbrev ShaShortArgs := Lantern.Reference.Sha256Short.Args
abbrev shaShortSpec := Lantern.Reference.Sha256Short.spec

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 9012

abbrev mkEvent : Arm64.Instr → Arm64.State → Event :=
  Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent

def callerLinkedWords : List (BitVec 32) :=
  [words0[0]!, words0[1]!, words0[2]!, words0[3]!, words0[4]!,
   0x94000007#32, words0[6]!, words0[7]!, words0[8]!, words0[9]!,
   words0[10]!, words0[11]!]

def callerArr : Array (BitVec 32) := callerLinkedWords.toArray

abbrev shaLinkedWords : List (BitVec 32) :=
  Lantern.Proofs.ARM64.lantern_sha256_short.linkedWords

def linkedWords : List (BitVec 32) :=
  callerLinkedWords ++ shaLinkedWords

theorem callerLinkedWords_length : callerLinkedWords.length = 12 := rfl
theorem callerArr_size : callerArr.size = 12 := rfl
theorem linkedWords_length : linkedWords.length = 32 := rfl

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = 128 + 896 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls ∧
  e.calleeName (e.base + 48#64) = "lantern_sha256_short" ∧
  e.calleeName (e.base + 128#64) = "crypto_sha256" ∧
  (Crypto.ARM64.Imported.program (e.base + 128#64)).CodeLoaded e.state.mem

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Decoded Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset .sp 16#64)
private def i3 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 1#5) .LSL 0
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 1#5) 0x30#16 0
private def i5 : Arm64.Instr := .bl 28#64
private def i6 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 16#64)
private def i7 : Arm64.Instr := .moveWide .W32 .MOVZ (.gpr 9#5) 1#16 0
private def i8 : Arm64.Instr := .str .B8 (.gpr 9#5) (.Offset (.gpr 1#5) 0#64)
private def i9 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i10 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)
private def i11 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode callerArr[0] = some i0 := by decide
private theorem dec1 : decode callerArr[1] = some i1 := by decide
private theorem dec2 : decode callerArr[2] = some i2 := by decide
private theorem dec3 : decode callerArr[3] = some i3 := by decide
private theorem dec4 : decode callerArr[4] = some i4 := by decide
private theorem dec5 : decode callerArr[5] = some i5 := by decide
private theorem dec6 : decode callerArr[6] = some i6 := by decide
private theorem dec7 : decode callerArr[7] = some i7 := by decide
private theorem dec8 : decode callerArr[8] = some i8 := by decide
private theorem dec9 : decode callerArr[9] = some i9 := by decide
private theorem dec10 : decode callerArr[10] = some i10 := by decide
private theorem dec11 : decode callerArr[11] = some i11 := by decide

/-! ## Generic Arithmetic, Program & DWalk Helpers -/

private theorem bv_sub_toNat {a : BitVec 64} {k : Nat} (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have hlt := a.isLt
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat]; omega)]
  simp [BitVec.toNat_ofNat]; omega

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (hk : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem bv_sp_sub32_neg32 (sp0 : BitVec 64) :
    sp0 + 0xffffffffffffffe0#64 = sp0 - 32#64 := by bv_omega

private theorem bv_sp_sub32_8 (sp0 : BitVec 64) :
    (sp0 - 32#64) + 8#64 = sp0 - 24#64 := by bv_omega

private theorem bv_sp_sub32_16 (sp0 : BitVec 64) :
    (sp0 - 32#64) + 16#64 = sp0 - 16#64 := by bv_omega

private theorem bv_sp_sub32_add32 (sp0 : BitVec 64) :
    (sp0 - 32#64) + 32#64 = sp0 := by bv_omega

private theorem bv_pc_20_28_48 (b : BitVec 64) : b + 20#64 + 28#64 = b + 48#64 := by bv_omega
private theorem bv_pc_20_4_24 (b : BitVec 64) : b + 20#64 + 4#64 = b + 24#64 := by bv_omega
private theorem bv_pc_48_80_128 (b : BitVec 64) : b + 48#64 + 80#64 = b + 128#64 := by bv_omega
private theorem bv_sub_add_48 (p b : BitVec 64) : p - b = 48#64 + (p - (b + 48#64)) := by bv_omega
private theorem bv_pc_add (b : BitVec 64) (x y z : Nat) (h : x + y = z) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 z := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv_stk_diff (sp0 evlow : BitVec 64) :
    sp0 - evlow = 32#64 + ((sp0 - 32#64) - evlow) := by bv_omega

private theorem callerArr_toList : callerArr.toList = callerLinkedWords := rfl

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32)) (m : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded m ↔
      (Arm64.Program.ofWords base words).CodeLoaded m := by
  simp only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem codeLoaded_append_split (base : BitVec 64) (w1 w2 : List (BitVec 32))
    (hw2 : 0 < w2.length) (m : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base (w1 ++ w2) [] Arm64.noSyscalls).CodeLoaded m) :
    (Arm64.Program.ofWords base w1 [] Arm64.noSyscalls).CodeLoaded m ∧
    (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2 [] Arm64.noSyscalls).CodeLoaded m := by
  rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded] at hcl
  obtain ⟨halign, hfit, hbytes⟩ := hcl
  have hbase_app : (Arm64.Program.ofWords base (w1 ++ w2)).base = base := rfl
  rw [hbase_app] at halign hfit hbytes
  have hlen1 : (Arm64.Program.ofWords base w1).code.length = 4 * w1.length := ofWords_code_length base w1
  have hlen2 : (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code.length = 4 * w2.length :=
    ofWords_code_length _ w2
  have hlen12 : (Arm64.Program.ofWords base (w1 ++ w2)).code.length = 4 * w1.length + 4 * w2.length := by
    rw [ofWords_code_length, List.length_append]; omega
  have hcode_app : (Arm64.Program.ofWords base (w1 ++ w2)).code =
      (Arm64.Program.ofWords base w1).code ++ (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code := by
    simp [Arm64.Program.ofWords, List.flatMap_append]
  constructor
  · rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded]
    refine ⟨halign, ?_, fun i hi => ?_⟩
    · change base.toNat + (Arm64.Program.ofWords base w1).code.length ≤ 2 ^ 64
      rw [hlen1]; rw [hlen12] at hfit; omega
    · have hi' : i < (Arm64.Program.ofWords base (w1 ++ w2)).code.length := by
        rw [hlen1] at hi; rw [hlen12]; omega
      have hget : (Arm64.Program.ofWords base (w1 ++ w2)).code[i]'hi' =
          (Arm64.Program.ofWords base w1).code[i]'hi := by
        simp only [hcode_app, List.getElem_append_left hi]
      change m.read8 (base + BitVec.ofNat 64 i) = _ ∧ m.perm (base + BitVec.ofNat 64 i) = some Perm.rx ∧
        m.isLazyFree (base + BitVec.ofNat 64 i) = false
      rw [← hget]
      exact hbytes i hi'
  · rw [codeLoaded_ofWords_noSyscalls, Arm64.Program.CodeLoaded]
    have hbase2_nat : (base + BitVec.ofNat 64 (4 * w1.length)).toNat = base.toNat + 4 * w1.length :=
      bv_add_toNat (by rw [hlen12] at hfit; omega)
    have halign2 : (base + BitVec.ofNat 64 (4 * w1.length)).toNat % 4 = 0 := by rw [hbase2_nat]; omega
    refine ⟨halign2, ?_, fun i hi => ?_⟩
    · change (base + BitVec.ofNat 64 (4 * w1.length)).toNat +
          (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code.length ≤ 2 ^ 64
      rw [hlen2, hbase2_nat]; rw [hlen12] at hfit; omega
    · have hidx : 4 * w1.length + i < (Arm64.Program.ofWords base (w1 ++ w2)).code.length := by
        rw [hlen2] at hi; rw [hlen12]; omega
      have haddr : base + BitVec.ofNat 64 (4 * w1.length) + BitVec.ofNat 64 i =
          base + BitVec.ofNat 64 (4 * w1.length + i) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hget : (Arm64.Program.ofWords base (w1 ++ w2)).code[4 * w1.length + i]'hidx =
          (Arm64.Program.ofWords (base + BitVec.ofNat 64 (4 * w1.length)) w2).code[i]'hi := by
        simp only [hcode_app]
        have hge : (Arm64.Program.ofWords base w1).code.length ≤ 4 * w1.length + i := by rw [hlen1]; omega
        rw [List.getElem_append_right hge]
        congr 1; omega
      change m.read8 ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = _ ∧
        m.perm ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = some Perm.rx ∧
        m.isLazyFree ((base + BitVec.ofNat 64 (4 * w1.length)) + BitVec.ofNat 64 i) = false
      rw [haddr, ← hget]
      exact hbytes (4 * w1.length + i) hidx

private theorem fetch_caller (base : BitVec 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 12) (inst : Arm64.Instr)
    (hdec : decode callerArr[k.val] = some inst) :
    (Arm64.Program.ofWords base callerLinkedWords [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k.val)) =
      some inst := by
  have hcl' : (Arm64.Program.ofWords base callerArr.toList).CodeLoaded mem := by
    rw [callerArr_toList]; exact (codeLoaded_ofWords_noSyscalls base callerLinkedWords mem).mp hcl
  have hf := fetch_word_at base callerArr mem hcl' k
  rw [callerArr_toList] at hf
  exact hf.trans hdec

private theorem fetchMem_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).fetchMem m pc =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem evalInst_ofWords_eq (b1 b2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls).evalInst inst s =
      (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls).evalInst inst s := rfl

private theorem dwalk_ofWords_lift {b1 b2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords b1 w1 [] Arm64.noSyscalls) mkEv d s t evs) :
    DWalk (Arm64.Program.ofWords b2 w2 [] Arm64.noSyscalls) mkEv d s t evs := by
  induction hw with
  | @last s i run fetched isret alive =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [evalInst_ofWords_eq b1 b2 w1 w2] at alive ⊢
    exact .last run fetched isret alive
  | @step d s t i evs run fetched inner rest ih =>
    rw [fetchMem_ofWords_eq b1 b2 w1 w2] at fetched
    rw [← evalInst_ofWords_eq b2 b1 w2 w1 i s] at ih
    exact .step run fetched inner ih

private theorem dwalk_shift_bind {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {d k : Nat} {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv d s m evs1) (w2 : DWalk prog mkEv k m f evs2) :
    DWalk prog mkEv (d + k + 1) s f (evs1 ++ evs2) := by
  induction w1 with
  | @last s i run fetched isret alive =>
    rw [List.singleton_append]
    have hdepth : depthAfter i (0 + k + 1) = k := by
      have hnc : isCall i = false := by cases i <;> simp_all [isReturn, isCall]
      simp [depthAfter, isret, hnc]
    exact .step run fetched (by omega) (by rw [hdepth]; exact w2)
  | @step d s mid i evs run fetched inner rest ih =>
    rw [List.cons_append]
    have hdepth : depthAfter i (d + k + 1) = depthAfter i d + k + 1 := by
      have hsh := depthAfter_shift i d (k + 1) inner
      omega
    exact .step run fetched (by omega) (by rw [hdepth]; exact ih w2)

private theorem dwalk_bind0 {prog : Arm64.Program} {mkEv : Arm64.Instr → Arm64.State → Event}
    {s m f : Arm64.State} {evs1 evs2 : List Event}
    (w1 : DWalk prog mkEv 0 s m evs1) (w2 : DWalk prog mkEv 0 m f evs2) :
    DWalk prog mkEv 1 s f (evs1 ++ evs2) :=
  dwalk_shift_bind w1 w2

/-! ## Perm & LazyFree Preservation Under `Arm64.noSyscalls` -/

private theorem perm_write16 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16) :
    (m.write16 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write16, perm_write8]

private theorem isLazyFree_write16_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16)
    (h : m.isLazyFree p = false) : (m.write16 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write16]; exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)

private theorem perm_write32 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write32, perm_write8]

private theorem isLazyFree_write32_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write32]
  repeat (first | apply isLazyFree_write8_false | exact h)

private theorem perm_write128 (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128) :
    (m.write128 a v).perm p = m.perm p := by
  simp only [Arm64.Memory.write128, perm_write64]

private theorem isLazyFree_write128_false (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 128)
    (h : m.isLazyFree p = false) : (m.write128 a v).isLazyFree p = false := by
  simp only [Arm64.Memory.write128]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ h)

private theorem perm_writeSized (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64) (v : BitVec 64) :
    (m.writeSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _

private theorem isLazyFree_writeSized_false (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64)
    (v : BitVec 64) (h : m.isLazyFree p = false) : (m.writeSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h

private theorem perm_writeSimdSized (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64) (v : BitVec 128) :
    (m.writeSimdSized sz a v).perm p = m.perm p := by
  cases sz
  · exact perm_write8 _ _ _ _
  · exact perm_write16 _ _ _ _
  · exact perm_write32 _ _ _ _
  · exact perm_write64 _ _ _ _
  · exact perm_write128 _ _ _ _

private theorem isLazyFree_writeSimdSized_false (m : Arm64.Memory) (sz : Arm64.SimdMemSize) (a p : BitVec 64)
    (v : BitVec 128) (h : m.isLazyFree p = false) : (m.writeSimdSized sz a v).isLazyFree p = false := by
  cases sz
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false _ _ _ _ h
  · exact isLazyFree_write32_false _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h
  · exact isLazyFree_write128_false _ _ _ _ h

private theorem perm_simdStoreRegs (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory) :
    (Arm64.simdStoreRegs sz rd n vt ea m).perm p = m.perm p := by
  induction n generalizing vt ea m with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    rw [ih, perm_writeSimdSized]

private theorem isLazyFree_simdStoreRegs_false (sz : Arm64.SimdMemSize) (rd : BitVec 5 → BitVec 128)
    (n : Nat) (vt : BitVec 5) (ea p : BitVec 64) (m : Arm64.Memory)
    (h : m.isLazyFree p = false) :
    (Arm64.simdStoreRegs sz rd n vt ea m).isLazyFree p = false := by
  induction n generalizing vt ea m with
  | zero => exact h
  | succ k ih =>
    simp only [Arm64.simdStoreRegs]
    exact ih _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ h)

private theorem mem_evalSvc_noSyscalls (s : Arm64.State) :
    (Arm64.evalSvc Arm64.noSyscalls s).mem = s.mem := by
  simp only [Arm64.evalSvc, Arm64.noSyscalls, Arm64.State.setStatus, ite_self]

private theorem mem_optPState (s : Arm64.State) (optPs : Option Arm64.PState) :
    (match optPs with | some ps => s.setPState ps | none => s).mem = s.mem := by
  cases optPs <;> rfl

private theorem mem_addSubImm (w op rd rn imm12 s12 s) :
    (Arm64.execAddSubImm w op rd rn imm12 s12 s).mem = s.mem := by
  simp only [Arm64.execAddSubImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalAddSub w op (s.readReg w rn) _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_logicalImm (w op rd rn mask s) :
    (Arm64.execLogicalImm w op rd rn mask s).mem = s.mem := by
  simp only [Arm64.execLogicalImm, Arm64.State.advancePC, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.setPState]
  rcases Arm64.evalLogical w op (s.readReg w rn) mask s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_moveWide (w op rd imm16 hw s) :
    (Arm64.execMoveWide w op rd imm16 hw s).mem = s.mem := by
  unfold Arm64.execMoveWide; cases op <;> rfl
private theorem mem_bitfield (w op rd rn immr imms s) :
    (Arm64.execBitfield w op rd rn immr imms s).mem = s.mem := by
  simp only [Arm64.execBitfield, Arm64.State.advancePC]; rfl
private theorem mem_logicalShift (w op rd rn rm sh amt s) :
    (Arm64.execLogicalShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execLogicalShift, Arm64.State.advancePC]
  rcases Arm64.evalLogical w op _ _ s.pstate with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubShift (w op rd rn rm sh amt s) :
    (Arm64.execAddSubShift w op rd rn rm sh amt s).mem = s.mem := by
  simp only [Arm64.execAddSubShift, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubExt (w op rd rn rm ext amt s) :
    (Arm64.execAddSubExt w op rd rn rm ext amt s).mem = s.mem := by
  simp only [Arm64.execAddSubExt, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ none with ⟨_, _ | _⟩ <;> rfl
private theorem mem_addSubCarry (w op rd rn rm s) :
    (Arm64.execAddSubCarry w op rd rn rm s).mem = s.mem := by
  simp only [Arm64.execAddSubCarry, Arm64.State.advancePC]
  rcases Arm64.evalAddSub w op _ _ (some s.pstate.c) with ⟨_, _ | _⟩ <;> rfl
private theorem mem_condCompare (w isSub isImm rn iv rm nzcv cond s) :
    (Arm64.execCondCompare w isSub isImm rn iv rm nzcv cond s).mem = s.mem := by
  unfold Arm64.execCondCompare
  by_cases hc : Arm64.ConditionHolds cond s.pstate = true
  · simp only [hc, ↓reduceIte, Arm64.State.advancePC]
    rcases Arm64.evalAddSub w _ _ _ none with ⟨_, _ | _⟩ <;> rfl
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_condSelect (w op rd rn rm cond s) :
    (Arm64.execCondSelect w op rd rn rm cond s).mem = s.mem := rfl
private theorem mem_dataProc1 (w op rd rn s) :
    (Arm64.execDataProc1 w op rd rn s).mem = s.mem := by
  unfold Arm64.execDataProc1; cases op <;> simp only [Arm64.State.advancePC]
  all_goals rfl
private theorem mem_dataProc2 (w op rd rn rm s) :
    (Arm64.execDataProc2 w op rd rn rm s).mem = s.mem := rfl
private theorem mem_dataProc3 (w op rd rn rm ra s) :
    (Arm64.execDataProc3 w op rd rn rm ra s).mem = s.mem := rfl
private theorem mem_applySimdResult (s rd res) :
    (Arm64.applySimdResult s rd res).mem = s.mem := by
  unfold Arm64.applySimdResult; cases res <;> rfl
private theorem mem_ldr (w sz sg rt addr s) :
    (Arm64.execLdr w sz sg rt addr s).mem = s.mem := by
  unfold Arm64.execLdr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canRead (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, Arm64.State.advancePC]
      rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;> rfl
private theorem mem_ldrLit (w sz sg rt off s) :
    (Arm64.execLdrLit w sz sg rt off s).mem = s.mem := by
  unfold Arm64.execLdrLit
  by_cases h : (!s.mem.canRead (s.pc + off) sz.bytes) = true
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; rfl
private theorem mem_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_writeReg32 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 32) :
    (s.writeReg32 r v).mem = s.mem := by
  cases r <;> rfl

private theorem mem_ite {c : Bool} {t e : Arm64.State} {m : Arm64.Memory}
    (ht : t.mem = m) (he : e.mem = m) : (if c = true then t else e).mem = m := by
  cases c <;> simp [ht, he]

private theorem mem_writeReg (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg w r v).mem = s.mem := by
  cases w <;> cases r <;> rfl

private theorem mem_ldp (w sg rt1 rt2 addr s) :
    (Arm64.execLdp w sg rt1 rt2 addr s).mem = s.mem := by
  unfold Arm64.execLdp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> cases sg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;>
      first
      | rfl
      | (rcases (Arm64.evalAddrMode s addr).2 with _ | ⟨_, _⟩ <;>
          simp only [Arm64.State.advancePC, mem_writeReg, mem_writeReg64])

private theorem perm_lazy_of_mem_eq {s' s : Arm64.State} (h : s'.mem = s.mem) :
    (∀ p, s'.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → s'.mem.isLazyFree p = false) :=
  ⟨fun p => by rw [h], fun p hp => by rw [h]; exact hp⟩

private theorem mem_applySimdSatResult (s rd res sat) :
    (Arm64.applySimdSatResult s rd res sat).mem = s.mem := by
  unfold Arm64.applySimdSatResult; cases res <;> cases sat <;> rfl

private theorem mem_simdLoadRegs (sz : Arm64.SimdMemSize) (m : Arm64.Memory)
    (n : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : Arm64.State) :
    (Arm64.simdLoadRegs sz m n vt ea s).mem = s.mem := by
  induction n generalizing vt ea s with
  | zero => rfl
  | succ k ih => simp only [Arm64.simdLoadRegs]; rw [ih]; rfl

private theorem perm_execStr (sz rt addr s p) :
    (Arm64.execStr sz rt addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized]

private theorem lazy_execStr (sz rt addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStr sz rt addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStr
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!s.mem.canWrite (Arm64.evalAddrMode s addr).1 sz.bytes) = true
    · simp only [h2, ↓reduceIte]; exact hp
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64]
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp
      · exact isLazyFree_writeSized_false _ _ _ _ _ hp

private theorem perm_execStp (w rt1 rt2 addr s p) :
    (Arm64.execStp w rt1 rt2 addr s).mem.perm p = s.mem.perm p := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | rfl | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64, perm_writeSized])

private theorem lazy_execStp (w rt1 rt2 addr s p) (hp : s.mem.isLazyFree p = false) :
    (Arm64.execStp w rt1 rt2 addr s).mem.isLazyFree p = false := by
  unfold Arm64.execStp
  by_cases h1 : (!Arm64.checkAddrSPAligned s addr) = true
  · simp only [h1, ↓reduceIte]; exact hp
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    cases w <;> dsimp only <;> split <;>
      first | exact hp | (cases (Arm64.evalAddrMode s addr).2 <;>
        simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.writeReg64] <;>
        exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp))

private theorem execInst_noSyscalls_perm_lazy (inst : Arm64.Instr) (s : Arm64.State) :
    (∀ p, (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false →
      (Arm64.execInstWithSvc (Arm64.evalSvc Arm64.noSyscalls) inst s).mem.isLazyFree p = false) := by
  have hmem_core : ∀ (f : Arm64.State), f.mem = s.mem →
      (∀ p, f.mem.perm p = s.mem.perm p) ∧ (∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false) :=
    fun _ => perm_lazy_of_mem_eq
  cases inst with
  | ldr w sz sg rt a => exact perm_lazy_of_mem_eq (mem_ldr w sz sg rt a s)
  | ldrLit w sg rt off => exact perm_lazy_of_mem_eq (mem_ldrLit w _ sg rt off s)
  | str sz rt a => exact ⟨fun p => perm_execStr sz rt a s p, fun p hp => lazy_execStr sz rt a s p hp⟩
  | ldp w sg rt1 rt2 a => exact perm_lazy_of_mem_eq (mem_ldp w sg rt1 rt2 a s)
  | stp w rt1 rt2 a => exact ⟨fun p => perm_execStp w rt1 rt2 a s p, fun p hp => lazy_execStp w rt1 rt2 a s p hp⟩
  | ldnp sz rn rt rt2 off => exact perm_lazy_of_mem_eq (mem_ldp _ false rt rt2 (.Offset rn off) s)
  | stnp sz rn rt rt2 off => exact ⟨fun p => perm_execStp _ rt rt2 (.Offset rn off) s p,
      fun p hp => lazy_execStp _ rt rt2 (.Offset rn off) s p hp⟩
  | addSubImm w op rd rn i12 s12 => exact perm_lazy_of_mem_eq (mem_addSubImm w op rd rn i12 s12 s)
  | logicalImm w op rd rn m => exact perm_lazy_of_mem_eq (mem_logicalImm w op rd rn m s)
  | moveWide w op rd i16 hw => exact perm_lazy_of_mem_eq (mem_moveWide w op rd i16 hw s)
  | bitfield w op rd rn ir is => exact perm_lazy_of_mem_eq (mem_bitfield w op rd rn ir is s)
  | logicalShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_logicalShift w op rd rn rm sh a s)
  | addSubShift w op rd rn rm sh a => exact perm_lazy_of_mem_eq (mem_addSubShift w op rd rn rm sh a s)
  | addSubExt w op rd rn rm ex a => exact perm_lazy_of_mem_eq (mem_addSubExt w op rd rn rm ex a s)
  | addSubCarry w op rd rn rm => exact perm_lazy_of_mem_eq (mem_addSubCarry w op rd rn rm s)
  | condCompareReg w b rn rm nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b false rn 0#64 rm nz c s)
  | condCompareImm w b rn i5 nz c => exact perm_lazy_of_mem_eq (mem_condCompare w b true rn _ .xzr nz c s)
  | condSelect w op rd rn rm c => exact perm_lazy_of_mem_eq (mem_condSelect w op rd rn rm c s)
  | dataProc1 w op rd rn => exact perm_lazy_of_mem_eq (mem_dataProc1 w op rd rn s)
  | dataProc2 w op rd rn rm => exact perm_lazy_of_mem_eq (mem_dataProc2 w op rd rn rm s)
  | dataProc3 w op rd rn rm ra => exact perm_lazy_of_mem_eq (mem_dataProc3 w op rd rn rm ra s)
  | cryptoSha2Reg op rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | cryptoSha3Reg op rm rn rd => exact perm_lazy_of_mem_eq (mem_applySimdResult s rd _)
  | system isHalt imm =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    split; · split <;> rfl
    · split; · exact mem_evalSvc_noSyscalls s
      · rfl
  | ldarStlr sz isLoad rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases isLoad <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg]
  | stxr sz _rel rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | stpSimd sz vt1 vt2 a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · cases sz <;> dsimp only <;> split <;>
        first
        | exact hmem_core _ rfl
        | (rcases (Arm64.evalAddrMode s a).2 with _ | ⟨_, _⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩
           · exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem, perm_writeSimdSized],
                    fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                                   exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)⟩)
  | strSimd sz vt a =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · cases (Arm64.evalAddrMode s a).2 <;> constructor
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
        · intro p; exact perm_writeSimdSized _ _ _ _ _
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ hp
  | st1SinglePost q rm opc sB sz rn vt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · by_cases hc0 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc0, ↓reduceIte]
          split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_write8 _ _ _ _
            · intro p hp; exact isLazyFree_write8_false _ _ _ _ hp
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
          by_cases hc1 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc1, ↓reduceIte]
            split; · exact hmem_core _ rfl
            · constructor
              · intro p; exact perm_write16 _ _ _ _
              · intro p hp; exact isLazyFree_write16_false _ _ _ _ hp
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hc2 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc2, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write32 _ _ _ _
                · intro p hp; exact isLazyFree_write32_false _ _ _ _ hp
            · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
              split; · exact hmem_core _ rfl
              · constructor
                · intro p; exact perm_write64 _ _ _ _
                · intro p hp; exact isLazyFree_write64_false _ _ _ _ hp
  | stxp sz _rel rs rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              rw [perm_writeSized, perm_writeSized]
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
              exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)
  | cas sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ hp⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | casp sz _a _r rs rs2 rn rt rt2 =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · cases sz <;> dsimp only <;> split <;>
            first
            | exact ⟨fun p => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]; rw [perm_writeSized, perm_writeSized],
                     fun p hp => by simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
                                    exact isLazyFree_writeSized_false _ _ _ _ _ (isLazyFree_writeSized_false _ _ _ _ _ hp)⟩
            | (apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg])
  | atomicRmw op sz _a _r rs rn rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact perm_writeSized _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg, Arm64.State.setMem]
            exact isLazyFree_writeSized_false _ _ _ _ _ hp
  | ldapurStlur sz opc rn rt off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · split
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_writeSized _ _ _ _ _
            · intro p hp; exact isLazyFree_writeSized_false _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · split
            · exact hmem_core _ rfl
            · split <;> exact hmem_core _ rfl
  | stnpSimd sz vt1 vt2 rn off =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · split; · exact hmem_core _ rfl
      · constructor
        · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem, perm_writeSimdSized]
        · intro p hp; exact isLazyFree_writeSimdSized_false _ _ _ _ _ (isLazyFree_writeSimdSized_false _ _ _ _ _ hp)
  | simdLdSt1Single isLoad q postIdx rm opc sB sz rn vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : (!Arm64.validSimdLdSt1Single opc sB sz) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        by_cases hc1 : (opc.extractLsb' 1 2 == 0#2) = true
        · simp only [hc1, ↓reduceIte]
          cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · constructor
              · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact perm_writeSized _ _ _ _ _
              · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                exact isLazyFree_writeSized_false _ _ _ _ _ hp
          · split; · exact hmem_core _ rfl
            · exact hmem_core _ rfl
          · split; · exact hmem_core _ rfl
            · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
          by_cases hc2 : (opc.extractLsb' 1 2 == 1#2) = true
          · simp only [hc2, ↓reduceIte]
            cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · constructor
                · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact perm_writeSized _ _ _ _ _
                · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                  exact isLazyFree_writeSized_false _ _ _ _ _ hp
            · split; · exact hmem_core _ rfl
              · exact hmem_core _ rfl
            · split; · exact hmem_core _ rfl
              · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
          · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
            by_cases hc3 : (sz.extractLsb' 0 1 == 0#1) = true
            · simp only [hc3, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
            · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
              cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, Arm64.State.setMem]; exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · constructor
                  · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact perm_writeSized _ _ _ _ _
                  · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
                    exact isLazyFree_writeSized_false _ _ _ _ _ hp
              · split; · exact hmem_core _ rfl
                · exact hmem_core _ rfl
              · split; · exact hmem_core _ rfl
                · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; rfl
  | simdLdSt1Multi isLoad q _sz nregs rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
    · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
    · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
      cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · constructor
          · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact perm_simdStoreRegs _ _ _ _ _ _ _
          · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
            exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_simdLoadRegs]
      · split; · exact hmem_core _ rfl
        · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64, mem_simdLoadRegs]
  | simdLdStMulti isLoad q sz selem rn postIdx rm vt =>
    dsimp only [Arm64.execInstWithSvc]
    by_cases hv : ((sz == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
    · simp only [hv, ↓reduceIte]; exact ⟨fun _ => trivial, fun _ hp => hp⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      by_cases hsp : (!Arm64.checkRegSPAligned s rn) = true
      · simp only [hsp, ↓reduceIte]; exact hmem_core _ rfl
      · simp only [hsp, Bool.false_eq_true, ↓reduceIte]
        cases isLoad <;> cases postIdx <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · constructor
            · intro p; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact perm_simdStoreRegs _ _ _ _ _ _ _
            · intro p hp; simp only [Arm64.State.advancePC, mem_writeReg64, Arm64.State.setMem]
              exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC]; repeat (first | rfl | split)
        · split; · exact hmem_core _ rfl
          · apply hmem_core; simp only [Arm64.State.advancePC, mem_writeReg64]; repeat (first | rfl | split)
  | dcZva rt =>
    simp only [Arm64.execInstWithSvc]
    split; · exact hmem_core _ rfl
    · constructor
      · intro p; exact perm_simdStoreRegs _ _ _ _ _ _ _
      · intro p hp; exact isLazyFree_simdStoreRegs_false _ _ _ _ _ _ _ hp
  | _ =>
    apply hmem_core; dsimp only [Arm64.execInstWithSvc]
    repeat (first
      | rfl
      | apply mem_ite
      | rw [Arm64.State.advancePC]
      | rw [mem_applySimdSatResult]
      | rw [mem_applySimdResult]
      | split)

private theorem dwalk_noSyscalls_perm_lazy {base : BitVec 64} {words : List (BitVec 32)}
    {mkEv : Arm64.Instr → Arm64.State → Event} {d : Nat} {s t : Arm64.State} {evs : List Event}
    (hw : DWalk (Arm64.Program.ofWords base words [] Arm64.noSyscalls) mkEv d s t evs) :
    (∀ p, t.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → t.mem.isLazyFree p = false) := by
  induction hw with
  | @last s i _ _ _ _ =>
    exact execInst_noSyscalls_perm_lazy i s
  | @step _ s _ i _ _ _ _ _ ih =>
    have hstep := execInst_noSyscalls_perm_lazy i s
    exact ⟨fun p => (ih.1 p).trans (hstep.1 p), fun p hp => ih.2 p (hstep.2 p hp)⟩

/-! ## Step Helpers for Caller Instructions -/

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_writeReg64_sp (s : Arm64.State) (r : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem readReg64_setMem (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem mem_setPC (s : Arm64.State) (pc : BitVec 64) :
    (s.setPC pc).mem = s.mem := rfl

private theorem mem_advancePC (s : Arm64.State) :
    s.advancePC.mem = s.mem := rfl

private theorem allPerm_eq {m1 m2 : Arm64.Memory} (hp : ∀ q, m2.perm q = m1.perm q)
    (pred : Option Perm → Bool) (a : BitVec 64) (n : Nat) :
    m2.allPerm pred a n = m1.allPerm pred a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.allPerm, hp a, ih (a + 1#64)]

private theorem allNoLazyFree_mono {m1 m2 : Arm64.Memory}
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.allNoLazyFree a n = true) :
    m2.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    exact ⟨hl a h.1, ih (a + 1#64) h.2⟩

private theorem canRead_of_perm_mono {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q)
    (hl : ∀ q, m1.isLazyFree q = false → m2.isLazyFree q = false)
    (a : BitVec 64) (n : Nat) (h : m1.canRead a n = true) :
    m2.canRead a n = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at h ⊢
  exact ⟨(allPerm_eq hp _ a n).trans h.1, allNoLazyFree_mono hl a n h.2⟩

private theorem canWrite_of_perm_eq {m1 m2 : Arm64.Memory}
    (hp : ∀ q, m2.perm q = m1.perm q) (a : BitVec 64) (n : Nat) :
    m2.canWrite a n = m1.canWrite a n := by
  simp only [Arm64.Memory.canWrite, allPerm_eq hp]

private theorem exec_stp_pre_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcw0 : s.mem.canWrite (s.sp + off) 8 = true)
    (hcw1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp off)) s =
      ((s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 (.gpr 29#5))).write64
        (s.sp + off + 8#64) (s.readReg64 (.gpr 30#5)))).writeReg64 .sp (s.sp + off)).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp off) = (s.sp + off, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw0, hcw1, Bool.and_self, Arm64.Memory.writeSized]

private theorem exec_add_add_0 (svc : Arm64.State → Arm64.State) (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.addSubImm .W64 .ADD rd rn 0#12 false) s =
      (s.writeReg64 rd (s.readReg64 rn)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_str_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.str .X64 (.gpr rt) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_orr_mov_64 (svc : Arm64.State → Arm64.State) (rd rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, State.writeReg, State.readReg]

private theorem exec_movz_64 (svc : Arm64.State → Arm64.State) (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_movz_32 (svc : Arm64.State → Arm64.State) (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc svc (.moveWide .W32 .MOVZ rd imm16 0) s =
      (s.writeReg32 rd (imm16.zeroExtend 32)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg, Arm64.State.writeReg32]

private theorem exec_ldr_sp_x64 (svc : Arm64.State → Arm64.State) (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true) (hcr : s.mem.canRead (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc svc (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.sp + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, State.writeReg]

private theorem exec_strb_gpr (svc : Arm64.State → Arm64.State) (rt rn : BitVec 5) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn)) 1 = true) :
    Arm64.execInstWithSvc svc (.str .B8 (.gpr rt) (.Offset (.gpr rn) 0#64)) s =
      (s.setMem (s.mem.write8 (s.readReg64 (.gpr rn)) ((s.readReg64 (.gpr rt)).truncate 8))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) 0#64) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) 0#64) = (s.readReg64 (.gpr rn) + 0#64, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, BitVec.add_zero, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_ldp_post_29_30 (svc : Arm64.State → Arm64.State) (s : Arm64.State) (off : BitVec 64)
    (hsp : s.spAligned = true)
    (hcr0 : s.mem.canRead s.sp 8 = true)
    (hcr1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc svc (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp off)) s =
      ((((s.writeReg64 (.gpr 29#5) (s.mem.read64 s.sp)).writeReg64 (.gpr 30#5)
        (s.mem.read64 (s.sp + 8#64))).writeReg64 .sp (s.sp + off)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp off) = true := by
    simpa [Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg] using hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp off) = (s.sp, some (.sp, s.sp + off)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr0, hcr1, Bool.and_self, Arm64.Memory.readSized, State.writeReg]
  rfl

/-! ## Core Symbolic Execution & Composition -/

private def mkShaEnv (e : Contract.Env) (s6 : Arm64.State) : Contract.Env :=
  { state := s6
    prog := Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords [] Arm64.noSyscalls
    base := e.base + 48#64
    textBytes := 80 + 896
    calleeName := e.calleeName
    mkEvent := mkEvent
    stackBytes := 560
    entryOffset := 0 }

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (hcells : ∀ i, i < prog.code.length → m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i))
    (hperm : ∀ p, m2.perm p = m1.perm p)
    (hlazy : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hcl ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hcl
  refine ⟨hal, hfit, fun i hi => ?_⟩
  obtain ⟨hr, hp, hl⟩ := hbytes i hi
  exact ⟨(hcells i hi).trans hr, (hperm _).trans hp, hlazy _ hl⟩

private theorem read64_of_read8_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  unfold Arm64.Memory.read64
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem bv_pack8_eq (v : BitVec 64) :
    (v >>> 56).truncate 8 ++ (v >>> 48).truncate 8 ++ (v >>> 40).truncate 8 ++
      (v >>> 32).truncate 8 ++ (v >>> 24).truncate 8 ++ (v >>> 16).truncate 8 ++
      (v >>> 8).truncate 8 ++ (v >>> 0).truncate 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append]
  by_cases h0 : k < 8
  · simp [h0]
  · rw [ite_eq_right (fun h => absurd h h0)]
    by_cases h1 : k < 16
    · rw [ite_eq_left (by omega)]
      simp [show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]
    · rw [ite_eq_right (by omega)]
      by_cases h2 : k < 24
      · rw [ite_eq_left (by omega)]
        simp [show k - 8 - 8 < 8 by omega, show 16 + (k - 8 - 8) = k by omega]
      · rw [ite_eq_right (by omega)]
        by_cases h3 : k < 32
        · rw [ite_eq_left (by omega)]
          simp [show k - 8 - 8 - 8 < 8 by omega, show 24 + (k - 8 - 8 - 8) = k by omega]
        · rw [ite_eq_right (by omega)]
          by_cases h4 : k < 40
          · rw [ite_eq_left (by omega)]
            simp [show k - 8 - 8 - 8 - 8 < 8 by omega, show 32 + (k - 8 - 8 - 8 - 8) = k by omega]
          · rw [ite_eq_right (by omega)]
            by_cases h5 : k < 48
            · rw [ite_eq_left (by omega)]
              simp [show k - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 40 + (k - 8 - 8 - 8 - 8 - 8) = k by omega]
            · rw [ite_eq_right (by omega)]
              by_cases h6 : k < 56
              · rw [ite_eq_left (by omega)]
                simp [show k - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 48 + (k - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]
              · rw [ite_eq_right (by omega)]
                simp [show k - 8 - 8 - 8 - 8 - 8 - 8 - 8 < 8 by omega, show 56 + (k - 8 - 8 - 8 - 8 - 8 - 8 - 8) = k by omega]

private theorem read64_write64_self (m : Arm64.Memory) (a : Nat) (hfit : Fits a 8) (v : BitVec 64) :
    (m.write64 (addr a) v).read64 (addr a) = v := by
  unfold Arm64.Memory.read64
  have hb : ∀ i < 8, (m.write64 (addr a) v).read8 (addr a + BitVec.ofNat 64 i) =
      (v >>> (8 * i)).truncate 8 := by
    intro i hi
    have heq : addr a + BitVec.ofNat 64 i = addr (a + i) := by
      apply BitVec.eq_of_toNat_eq
      unfold Fits at hfit
      simp [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [heq, read8_write64_byte m a hfit v i hi]
    rfl
  rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
      hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]
  exact bv_pack8_eq v

private theorem read64_write64_at_self (m : Arm64.Memory) (a : BitVec 64) (hfit : Fits a.toNat 8) (v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]
  exact read64_write64_self m a.toNat hfit v

private theorem read8_write64_outside_at (m : Arm64.Memory) (a v p : BitVec 64)
    (hfit : Fits a.toNat 8) (hp : ¬Within a.toNat 8 p) :
    (m.write64 a v).read8 p = m.read8 p := by
  have ha : addr a.toNat = a := by apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [← ha]
  exact read8_write64_outside m a.toNat hfit v p hp

private theorem filter_stack_range_eq_nil (e : Contract.Env) (b : BitVec 64) (n : Nat)
    (h : ∀ j < n, stack e (b + BitVec.ofNat 64 j)) :
    ((List.range n).map (fun j => b + BitVec.ofNat 64 j)).filter
      (fun p => !decide (stack e p) && !decide (image e p)) = [] := by
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  rcases hp with ⟨j, hj, rfl⟩
  simp [h j hj]

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : spec.entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 592 (spec.readable m a) (spec.writable m a) e m) :
    ∃ evs f,
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      ∃ s6 : Arm64.State, ∃ fSha : Arm64.State, ∃ evsSha : List Event,
        let eSha := mkShaEnv e s6
        Lantern.ARM64.lantern_sha256_short.machine.admissible eSha s6.mem.read8 ⟨a.kzg_commitment, 48, a.out⟩ ∧
        shaShortSpec.entry s6.mem.read8 ⟨a.kzg_commitment, 48, a.out⟩ ∧
        DWalk eSha.prog eSha.mkEvent 0 eSha.state fSha evsSha ∧
        s6.pc = e.base + 48#64 ∧
        s6.sp = e.state.sp - 32#64 ∧
        (∀ k, (k < 8 ∨ k = 30) →
          s6.readReg64 (argReg k) =
            if k = 0 then addr a.kzg_commitment
            else if k = 1 then 48#64
            else if k = 2 then addr a.out
            else if k = 30 then e.base + 24#64
            else e.state.readReg64 (argReg k)) ∧
        (∀ p, shaShortSpec.readable s6.mem.read8 ⟨a.kzg_commitment, 48, a.out⟩ p → s6.mem.read8 p = m p) ∧
        (project e f evs).reads =
          (project eSha fSha evsSha).reads.filter (fun p => !decide (stack e p) && !decide (image e p)) ∧
        (project e f evs).writes =
          (project eSha fSha evsSha).writes.filter (fun p => !decide (stack e p) && !decide (image e p)) ++
          [addr a.out] ∧
        (project e f evs).calls = "lantern_sha256_short" :: (project eSha fSha evsSha).calls ∧
        (project e f evs).effects = [] ∧
        (project e f evs).steps = 12 + (project eSha fSha evsSha).steps := by
  rcases hfix with ⟨htext, hentOff, hmk, hprog, hcn1, hcn2, hcryLoad⟩
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by rw [hadm.pc, hentOff]; simp
  have hmem0 := hadm.memory
  have hcl0 := hadm.loaded
  have hplaced := hadm.placed
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 592 := hadm.stackBytes
  have hroom : 592 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstkApart := hadm.stackApart
  have hdatApart := hadm.dataApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  have hwrtPerm := hadm.writePerm
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.kzg_commitment :=
    hadm.argRegs 0 (by dsimp only [argsList]; exact Nat.zero_lt_succ 1)
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.out :=
    hadm.argRegs 1 (by dsimp only [argsList]; exact Nat.one_lt_succ_succ 0)
  let sp0 := e.state.sp
  have hsp0_room : 592 ≤ sp0.toNat := hroom
  have hsp0_align : sp0.toNat % 16 = 0 := halign
  let sp1 := sp0 - 32#64
  have hsp0_lt := sp0.isLt
  have hsp1_nat : sp1.toNat = sp0.toNat - 32 := bv_sub_toNat (by omega)
  have hsp0_aligned : e.state.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp0.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact halign
  have hsp1_aligned_bool : (sp1 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp1.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsp1_nat]; omega

  have hcl_split := codeLoaded_append_split e.base callerLinkedWords shaLinkedWords (by decide) e.state.mem (hprog ▸ hcl0)
  have hcl_caller0 : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem :=
    hcl_split.1
  have hcl_sha0 : (Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    simpa [callerLinkedWords_length] using hcl_split.2

  have hstk_in : ∀ (off : Nat), off < 32 → stack e (sp1 + BitVec.ofNat 64 off) := by
    intro off hoff
    unfold stack; rw [hsb]
    change sp0.toNat - 592 ≤ (sp1 + BitVec.ofNat 64 off).toNat ∧
      (sp1 + BitVec.ofNat 64 off).toNat < sp0.toNat
    have hadd : (sp1 + BitVec.ofNat 64 off).toNat = sp0.toNat - 32 + off := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]
    omega
  have hstk_32 : ∀ p, Within sp1.toNat 32 p → stack e p := by
    intro p ⟨hp1, hp2⟩; unfold stack; rw [hsb]
    change sp0.toNat - 592 ≤ p.toNat ∧ p.toNat < sp0.toNat
    rw [hsp1_nat] at hp1 hp2; omega
  have hcw_sp1_0 : e.state.mem.canWrite sp1 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hstkPerm _ (by simpa using hstk_in j (by omega))).2
  have hcw_sp1_8 : e.state.mem.canWrite (sp1 + 8#64) 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hstkPerm _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega))).2
  have hcw_sp1_16 : e.state.mem.canWrite (sp1 + 16#64) 8 = true :=
    canWrite8_of_canWrite1 _ _ fun j hj => (hstkPerm _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (16 + j) (by omega))).2

  have hfetch_caller_e : ∀ (s : Arm64.State) (k : Fin 12) (inst : Arm64.Instr),
      (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s.mem →
      s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      decode callerArr[k.val] = some inst →
      e.prog.fetchMem s.mem s.pc = some inst := by
    intro s k inst hcl hpc hdec
    rw [hprog, fetchMem_ofWords_eq e.base e.base linkedWords callerLinkedWords, hpc]
    exact fetch_caller e.base s.mem hcl k inst hdec

  have hcode_in_img : ∀ (len : Nat) (hle : len ≤ e.textBytes) (p : BitVec 64),
      Within e.base.toNat len p → image e p := by
    intro len hle p ⟨hp1, hp2⟩; unfold image Within; exact ⟨hp1, by omega⟩

  -- Step 0: i0 (stp x29, x30, [sp, #-32]!)
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_caller_e e.state ⟨0, by decide⟩ i0 hcl_caller0 (by rw [hpc0]; simp) dec0
  obtain ⟨s1, hs1_def⟩ : ∃ s1, s1 = e.prog.evalInst i0 e.state := ⟨_, rfl⟩
  have hs1_eq : s1 = ((e.state.setMem ((e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)))).writeReg64 .sp sp1).advancePC := by
    rw [hs1_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i0, bv_sp_sub32_neg32, sp0, sp1] using
      exec_stp_pre_29_30 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        e.state 0xffffffffffffffe0#64 hsp0_aligned
        (by simpa [sp0, sp1, bv_sp_sub32_neg32] using hcw_sp1_0)
        (by simpa [sp0, sp1, bv_sp_sub32_neg32] using hcw_sp1_8)
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq]; simp [State.advancePC, hpc0]
  have hs1_sp : s1.sp = sp1 := by rw [hs1_eq]; rfl
  have hs1_spAl : s1.spAligned = true := by
    rw [hs1_eq]; unfold State.advancePC State.writeReg64 State.spAligned; exact hsp1_aligned_bool
  have hs1_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem, perm_write64]
  have hs1_lazy : ∀ p, e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_eq]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_cells_out : ∀ p, ¬Within sp1.toNat 32 p → s1.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    have hfit0 : Fits sp1.toNat 8 := by rw [hsp1_nat]; unfold Fits; omega
    have hnw8 : ¬Within (sp1 + 8#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢
      rw [bv_add_toNat (by rw [hsp1_nat]; omega)] at hw; omega
    have hnw0 : ¬Within sp1.toNat 8 p := fun hw => hp ⟨hw.1, by unfold Within at hw; omega⟩
    exact (read8_write64_outside_at _ _ _ _ hfit8 hnw8).trans
      (read8_write64_outside_at _ _ _ _ hfit0 hnw0)
  have hs1_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s1.mem :=
    codeLoaded_of_mem_eq hcl_caller0
      (fun i hi => hs1_cells_out _ (fun hw => (hstkApart _ (hstk_32 _ hw)).1
        (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩)))
      hs1_perm hs1_lazy

  -- Step 1: i1 (mov x29, sp)
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 :=
    hfetch_caller_e s1 ⟨1, by decide⟩ i1 hs1_caller_load hs1_pc dec1
  obtain ⟨s2, hs2_def⟩ : ∃ s2, s2 = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    rw [hs2_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i1, State.readReg64, hs1_sp] using
      exec_add_add_0 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        (.gpr 29#5) .sp s1
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq]; simp [State.advancePC, hs1_pc]; exact bv_pc_add _ 4 4 8 rfl
  have hs2_sp : s2.sp = sp1 := by rw [hs2_eq]; exact hs1_sp
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq]; rfl
  have hs2_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s2.mem := by
    rw [hs2_mem]; exact hs1_caller_load

  -- Step 2: i2 (str x1, [sp, #16])
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 :=
    hfetch_caller_e s2 ⟨2, by decide⟩ i2 hs2_caller_load hs2_pc dec2
  have hs2_cw16 : s2.mem.canWrite (s2.sp + 16#64) 8 = true := by
    rw [hs2_mem, hs2_sp, canWrite_of_perm_eq hs1_perm]; exact hcw_sp1_16
  obtain ⟨s3, hs3_def⟩ : ∃ s3, s3 = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs3_eq : s3 = (s2.setMem (s2.mem.write64 (sp1 + 16#64) (addr a.out))).advancePC := by
    rw [hs3_def, hprog]; unfold Arm64.Program.evalInst
    have hs2_x1 : s2.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]; exact hx1
    simpa [i2, hs2_sp, hs2_x1] using
      exec_str_sp_x64 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        1#5 16#64 s2 (by rw [hs2_eq]; exact hs1_spAl) hs2_cw16
  have hs3_run : s3.status = .Running := by rw [hs3_eq]; exact hs2_run
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hs3_eq]; simp [State.advancePC, hs2_pc]; exact bv_pc_add _ 8 4 12 rfl
  have hs3_sp : s3.sp = sp1 := by rw [hs3_eq]; exact hs2_sp
  have hs3_perm : ∀ p, s3.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, perm_write64, hs2_mem]; exact hs1_perm p
  have hs3_lazy : ∀ p, e.state.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [hs3_eq]; exact isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp)
  have hs3_cells_out : ∀ p, ¬Within sp1.toNat 32 p → s3.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    rw [hs3_eq]; simp only [State.advancePC, State.setMem, hs2_mem]
    have hfit16 : Fits (sp1 + 16#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    have hnw16 : ¬Within (sp1 + 16#64).toNat 8 p := by
      intro hw; apply hp; unfold Within at hw ⊢
      rw [bv_add_toNat (by rw [hsp1_nat]; omega)] at hw; omega
    exact (read8_write64_outside_at _ _ _ _ hfit16 hnw16).trans (hs1_cells_out p hp)
  have hs3_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s3.mem :=
    codeLoaded_of_mem_eq hcl_caller0
      (fun i hi => hs3_cells_out _ (fun hw => (hstkApart _ (hstk_32 _ hw)).1
        (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩)))
      hs3_perm hs3_lazy

  -- Step 3: i3 (mov x2, x1)
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 :=
    hfetch_caller_e s3 ⟨3, by decide⟩ i3 hs3_caller_load hs3_pc dec3
  obtain ⟨s4, hs4_def⟩ : ∃ s4, s4 = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs4_eq : s4 = (s3.writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    rw [hs4_def, hprog]; unfold Arm64.Program.evalInst
    have hs3_x1 : s3.readReg64 (.gpr 1#5) = addr a.out := by
      rw [hs3_eq, readReg64_advancePC, readReg64_setMem]
      rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]; exact hx1
    simpa [i3, hs3_x1] using
      exec_orr_mov_64 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        (.gpr 2#5) (.gpr 1#5) s3
  have hs4_run : s4.status = .Running := by rw [hs4_eq]; exact hs3_run
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hs4_eq]; simp [State.advancePC, hs3_pc]; exact bv_pc_add _ 12 4 16 rfl
  have hs4_sp : s4.sp = sp1 := by rw [hs4_eq]; exact hs3_sp
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_eq]; rfl
  have hs4_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s4.mem := by
    rw [hs4_mem]; exact hs3_caller_load

  -- Step 4: i4 (mov x1, #0x30)
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 :=
    hfetch_caller_e s4 ⟨4, by decide⟩ i4 hs4_caller_load hs4_pc dec4
  obtain ⟨s5, hs5_def⟩ : ∃ s5, s5 = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs5_eq : s5 = (s4.writeReg64 (.gpr 1#5) 48#64).advancePC := by
    rw [hs5_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i4] using
      exec_movz_64 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        (.gpr 1#5) 0x30#16 s4
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_pc : s5.pc = e.base + 20#64 := by rw [hs5_eq]; simp [State.advancePC, hs4_pc]; exact bv_pc_add _ 16 4 20 rfl
  have hs5_sp : s5.sp = sp1 := by rw [hs5_eq]; exact hs4_sp
  have hs5_mem : s5.mem = s4.mem := by rw [hs5_eq]; rfl
  have hs5_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s5.mem := by
    rw [hs5_mem]; exact hs4_caller_load

  -- Step 5: i5 (bl #28) -> enters lantern_sha256_short at e.base + 48#64
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 :=
    hfetch_caller_e s5 ⟨5, by decide⟩ i5 hs5_caller_load hs5_pc dec5
  obtain ⟨s6, hs6_def⟩ : ∃ s6, s6 = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs6_eq : s6 = (s5.writeReg64 .lr (e.base + 24#64)).setPC (e.base + 48#64) := by
    rw [hs6_def, hprog]; unfold Arm64.Program.evalInst Arm64.execInstWithSvc
    simp only [i5, hs5_pc, bv_pc_20_28_48, bv_pc_20_4_24]
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_pc : s6.pc = e.base + 48#64 := by rw [hs6_eq]; rfl
  have hs6_sp : s6.sp = sp1 := by rw [hs6_eq]; exact hs5_sp
  have hs6_mem : s6.mem = s3.mem := by rw [hs6_eq, mem_setPC]; change s5.mem = s3.mem; rw [hs5_mem, hs4_mem]
  have hs6_perm : ∀ p, s6.mem.perm p = e.state.mem.perm p := by rw [hs6_mem]; exact hs3_perm
  have hs6_lazy : ∀ p, e.state.mem.isLazyFree p = false → s6.mem.isLazyFree p = false := by
    rw [hs6_mem]; exact hs3_lazy
  have hs6_cells_out : ∀ p, ¬Within sp1.toNat 32 p → s6.mem.read8 p = e.state.mem.read8 p := by
    rw [hs6_mem]; exact hs3_cells_out
  have hs6_regs : ∀ k, (k < 8 ∨ k = 30) →
      s6.readReg64 (argReg k) =
        if k = 0 then addr a.kzg_commitment
        else if k = 1 then 48#64
        else if k = 2 then addr a.out
        else if k = 30 then e.base + 24#64
        else e.state.readReg64 (argReg k) := by
    intro k hk
    rcases hk with hk | rfl
    · have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < 8)) with rfl | rfl | rfl | ⟨hk3, hk8⟩
      · simp [argReg]
        rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs3_eq, readReg64_advancePC, readReg64_setMem]
        rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
        exact hx0
      · simp [argReg]
        rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide)]
      · simp [argReg]
        rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
        rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_same _ 2#5 (by decide)]
      · have hk1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hk2 : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hk29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        simp [argReg, show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 30 by omega]
        rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ hk30]
        rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk1]
        rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk2]
        rw [hs3_eq, readReg64_advancePC, readReg64_setMem]
        rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk29]
        rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    · simp [argReg, show (30 : Nat) ≠ 0 by decide, show (30 : Nat) ≠ 1 by decide, show (30 : Nat) ≠ 2 by decide]
      rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_same _ 30#5 (by decide)]

  have hs6_s0 : s6.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [hs6_mem, hs3_eq]; simp only [State.advancePC, State.setMem]
    have hfit0 : Fits sp1.toNat 8 := by rw [hsp1_nat]; unfold Fits; omega
    have hfit16 : Fits (sp1 + 16#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    apply Eq.trans (read64_of_read8_eq _ s1.mem sp1 (fun j hj => by
      rw [hs2_mem]; apply read8_write64_outside_at _ _ _ _ hfit16
      intro hw; unfold Within at hw
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), bv_add_toNat (by rw [hsp1_nat]; omega)] at hw; omega))
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    apply Eq.trans (read64_of_read8_eq _ (e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))) sp1 (fun j hj => by
      apply read8_write64_outside_at _ _ _ _ hfit8
      intro hw; unfold Within at hw
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), bv_add_toNat (by rw [hsp1_nat]; omega)] at hw; omega))
    exact read64_write64_at_self _ sp1 hfit0 _
  have hs6_s1 : s6.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs6_mem, hs3_eq]; simp only [State.advancePC, State.setMem]
    have hfit16 : Fits (sp1 + 16#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    have hfit8 : Fits (sp1 + 8#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    apply Eq.trans (read64_of_read8_eq _ s1.mem (sp1 + 8#64) (fun j hj => by
      rw [hs2_mem]; apply read8_write64_outside_at _ _ _ _ hfit16
      intro hw; unfold Within at hw
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, bv_add_toNat (by rw [hsp1_nat]; omega),
          bv_add_toNat (by rw [hsp1_nat]; omega)] at hw; omega))
    rw [hs1_eq]; simp only [State.advancePC, State.writeReg64, State.setMem]
    exact read64_write64_at_self _ (sp1 + 8#64) hfit8 _
  have hs6_s2 : s6.mem.read64 (sp1 + 16#64) = addr a.out := by
    rw [hs6_mem, hs3_eq]; simp only [State.advancePC, State.setMem]
    have hfit16 : Fits (sp1 + 16#64).toNat 8 := by
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; unfold Fits; omega
    exact read64_write64_at_self _ (sp1 + 16#64) hfit16 _

  -- Construct Env for callee `lantern_sha256_short`
  let shaArgs : ShaShortArgs := ⟨a.kzg_commitment, 48, a.out⟩
  let eSha := mkShaEnv e s6
  have heSha_stk_sub : ∀ p, stack eSha p → stack e p := by
    intro p hp; unfold stack at hp ⊢
    dsimp only [eSha, mkShaEnv] at hp
    rw [hs6_sp, hsp1_nat] at hp
    rw [hsb]
    change sp0.toNat - 592 ≤ p.toNat ∧ p.toNat < sp0.toNat
    exact ⟨Nat.le_trans (by omega) hp.1, Nat.lt_of_lt_of_le hp.2 (by omega)⟩
  have heSha_img_sub : ∀ p, image eSha p → image e p := by
    intro p hp; unfold image Within at hp ⊢
    dsimp only [eSha, mkShaEnv] at hp
    have hb48 : (e.base + 48#64).toNat = e.base.toNat + 48 := bv_add_toNat (by rw [htext] at hplaced; omega)
    rw [hb48] at hp; rw [htext]; omega
  have hs6_sha_load : (Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords [] Arm64.noSyscalls).CodeLoaded s6.mem :=
    codeLoaded_of_mem_eq hcl_sha0
      (fun i hi => hs6_cells_out _ (fun hw => (hstkApart _ (hstk_32 _ hw)).1 (heSha_img_sub _ (by
        unfold image Within; dsimp only [eSha, mkShaEnv]
        have hlen : (Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords [] Arm64.noSyscalls).code.length = 80 := by
          change (Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords).code.length = 80
          rw [ofWords_code_length]; rfl
        have hb48 : (e.base + 48#64).toNat = e.base.toNat + 48 := bv_add_toNat (by rw [htext] at hplaced; omega)
        have hfit : (e.base + 48#64).toNat + i < 2 ^ 64 := by
          rw [hlen] at hi; rw [hb48]; rw [htext] at hplaced; omega
        rw [show (Arm64.Program.ofWords (e.base + 48#64) shaLinkedWords [] Arm64.noSyscalls).base = e.base + 48#64 from rfl,
          bv_add_toNat hfit]
        rw [hlen] at hi; omega))))
      hs6_perm hs6_lazy
  have hs6_cry_load : (Crypto.ARM64.Imported.program (eSha.base + 80#64)).CodeLoaded s6.mem := by
    rw [show eSha.base + 80#64 = e.base + 128#64 from bv_pc_48_80_128 e.base]
    refine codeLoaded_of_mem_eq hcryLoad (fun i hi => hs6_cells_out _ (fun hw => (hstkApart _ (hstk_32 _ hw)).1 ?_))
      hs6_perm hs6_lazy
    have hlen : (Crypto.ARM64.Imported.program (e.base + 128#64)).code.length = 896 :=
      Crypto.ARM64.Imported.program_code_length _
    have hbase : (Crypto.ARM64.Imported.program (e.base + 128#64)).base = e.base + 128#64 := rfl
    unfold image Within; rw [hbase]
    have hb128 : (e.base + 128#64).toNat = e.base.toNat + 128 := bv_add_toNat (by rw [htext] at hplaced; omega)
    have hfit : (e.base + 128#64).toNat + i < 2 ^ 64 := by
      rw [hlen] at hi; rw [hb128]; rw [htext] at hplaced; omega
    rw [bv_add_toNat hfit, htext]; rw [hlen] at hi; rw [hb128]; omega

  have hShaEnt : shaShortSpec.entry s6.mem.read8 shaArgs := sha256Short_entry s6.mem.read8 a hent
  have hShaAdm : Lantern.ARM64.lantern_sha256_short.machine.admissible eSha s6.mem.read8 shaArgs := by
    refine ⟨⟨rfl, rfl, rfl, rfl, ?_, hs6_cry_load⟩, ?_⟩
    · simpa [eSha, mkShaEnv, bv_pc_48_80_128] using hcn2
    refine
      { loaded := hs6_sha_load
        placed := by
          dsimp only [eSha, mkShaEnv]
          rw [bv_add_toNat (by rw [htext] at hplaced; omega)]; rw [htext] at hplaced; omega
        running := hs6_run
        pc := by simpa [eSha, mkShaEnv] using hs6_pc
        memory := fun _ => rfl
        argCount := by simp [Lantern.Reference.Sha256Short.argsList]
        argRegs := fun i hi => by
          have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by
            change i < [a.kzg_commitment, 48, a.out].length at hi
            simp only [List.length_cons, List.length_nil] at hi; omega
          rcases hi3 with rfl | rfl | rfl
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList] using hs6_regs 0 (by decide)
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList] using hs6_regs 1 (by decide)
          · simpa [eSha, mkShaEnv, shaArgs, Lantern.Reference.Sha256Short.argsList] using hs6_regs 2 (by decide)
        argFit := fun x hx => by
          simp only [Lantern.Reference.Sha256Short.argsList, shaArgs, List.mem_cons,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · have hf := hent.1; unfold Fits at hf; omega
          · decide
          · have hf := hent.2.2.1; unfold Fits at hf; omega
        spAligned := by
          dsimp only [eSha, mkShaEnv]
          rw [hs6_sp, hsp1_nat]; omega
        stackBytes := rfl
        stackRoom := by
          dsimp only [eSha, mkShaEnv, shaArgs, Sha256Short.spec]
          rw [hs6_sp, hsp1_nat]; omega
        stackApart := fun p hp =>
          ⟨fun hi => (hstkApart p (heSha_stk_sub p hp)).1 (heSha_img_sub p hi),
           (hstkApart p (heSha_stk_sub p hp)).2.1,
           (hstkApart p (heSha_stk_sub p hp)).2.2⟩
        dataApart := fun p hw hi => hdatApart p hw (heSha_img_sub p hi)
        stackPerm := fun p hp => by
          dsimp only [eSha, mkShaEnv]
          exact ⟨canRead_of_perm_mono hs6_perm hs6_lazy p 1 (hstkPerm p (heSha_stk_sub p hp)).1,
            by rw [canWrite_of_perm_eq hs6_perm]; exact (hstkPerm p (heSha_stk_sub p hp)).2⟩
        readPerm := fun p hp => by
          dsimp only [eSha, mkShaEnv]
          exact canRead_of_perm_mono hs6_perm hs6_lazy p 1 (hreadPerm p hp)
        writePerm := fun p hp => by
          dsimp only [eSha, mkShaEnv]
          exact ⟨canRead_of_perm_mono hs6_perm hs6_lazy p 1 (hwrtPerm p hp).1,
            by rw [canWrite_of_perm_eq hs6_perm]; exact (hwrtPerm p hp).2⟩ }

  -- Invoke callee `lantern_sha256_short.equal`
  obtain ⟨⟨fSha, runSha, evsSha, hwSha, rfl⟩, hAllSha⟩ :=
    Lantern.ARM64.lantern_sha256_short.equal eSha s6.mem.read8 shaArgs hShaEnt hShaAdm
  obtain ⟨hGuarSha, hRetSha⟩ := hAllSha fSha (project eSha fSha evsSha) ⟨evsSha, hwSha, rfl⟩
  change Arm64.State at fSha
  have hwSha_lifted : DWalk e.prog e.mkEvent 0 s6 fSha evsSha := by
    rw [hprog, hmk]
    have hwSha' : DWalk eSha.prog mkEvent 0 eSha.state fSha evsSha := by
      rwa [show mkEvent = Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent from rfl]
    exact dwalk_ofWords_lift (b1 := e.base + 48#64) (w1 := shaLinkedWords) hwSha'
  obtain ⟨hfsha_perm_s6, hfsha_lazy_s6⟩ := dwalk_noSyscalls_perm_lazy hwSha
  have hfsha_perm : ∀ p, fSha.mem.perm p = e.state.mem.perm p := fun p => (hfsha_perm_s6 p).trans (hs6_perm p)
  have hfsha_lazy : ∀ p, e.state.mem.isLazyFree p = false → fSha.mem.isLazyFree p = false := fun p hp =>
    hfsha_lazy_s6 p (hs6_lazy p hp)
  have hfsha_run : fSha.status = .Running := hwSha.alive
  have hfsha_pc : fSha.pc = e.base + 24#64 := by
    have hpc := hRetSha.1
    dsimp only [Contract.ret, eSha, mkShaEnv] at hpc
    rw [hpc]
    simpa using hs6_regs 30 (Or.inr rfl)
  have hfsha_sp : fSha.sp = sp1 := by simpa [eSha, mkShaEnv, hs6_sp] using hRetSha.2.1
  have hfsha_spAl : fSha.spAligned = true := by
    unfold State.spAligned; rw [hfsha_sp]; exact hsp1_aligned_bool
  have hfsha_mem_out_sha : ∀ p, ¬Within a.out 32 p → ¬stack eSha p → fSha.mem.read8 p = s6.mem.read8 p :=
    fun p hnw hns => hGuarSha.unchanged p hnw (fun h => h) hns
  have hfsha_mem_out : ∀ p, ¬Within a.out 32 p → ¬stack e p → fSha.mem.read8 p = e.state.mem.read8 p :=
    fun p hnw hns => (hfsha_mem_out_sha p hnw (fun hs => hns (heSha_stk_sub p hs))).trans (hs6_cells_out p (fun hw => hns (hstk_32 p hw)))
  have hfsha_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded fSha.mem :=
    codeLoaded_of_mem_eq hcl_caller0
      (fun i hi => hfsha_mem_out _
        (fun hw => hdatApart _ hw (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩))
        (fun hs => (hstkApart _ hs).1 (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩)))
      hfsha_perm hfsha_lazy

  have hfsha_sp_slot_eq : ∀ (off : Nat) (j : Nat), off + j < 32 →
      fSha.mem.read8 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
        s6.mem.read8 (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off j hoffj
    have h_eq : sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j = sp1 + BitVec.ofNat 64 (off + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h_nat : (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat = sp0.toNat - 32 + off + j := by
      rw [h_eq, bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
    apply hfsha_mem_out_sha
    · intro hw
      apply (hstkApart _ (hstk_in (off + j) hoffj)).2.2
      rwa [h_eq] at hw
    · intro hst
      unfold stack at hst; dsimp only [eSha, mkShaEnv] at hst
      rw [hs6_sp, h_nat, hsp1_nat] at hst; omega
  have hfsha_s0 : fSha.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [← hs6_s0]; apply read64_of_read8_eq; intro j hj
    simpa [BitVec.add_zero] using hfsha_sp_slot_eq 0 j (by omega)
  have hfsha_s1 : fSha.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [← hs6_s1]; apply read64_of_read8_eq; intro j hj
    exact hfsha_sp_slot_eq 8 j (by omega)
  have hfsha_s2 : fSha.mem.read64 (sp1 + 16#64) = addr a.out := by
    rw [← hs6_s2]; apply read64_of_read8_eq; intro j hj
    exact hfsha_sp_slot_eq 16 j (by omega)

  have hfsha_cr_0 : fSha.mem.canRead sp1 8 = true :=
    canRead_of_perm_mono hfsha_perm hfsha_lazy sp1 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by simpa using hstk_in j (by omega))).1)
  have hfsha_cr_8 : fSha.mem.canRead (sp1 + 8#64) 8 = true :=
    canRead_of_perm_mono hfsha_perm hfsha_lazy (sp1 + 8#64) 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega))).1)
  have hfsha_cr_16 : fSha.mem.canRead (sp1 + 16#64) 8 = true :=
    canRead_of_perm_mono hfsha_perm hfsha_lazy (sp1 + 16#64) 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (16 + j) (by omega))).1)

  -- Step 6: i6 (ldr x1, [sp, #16])
  have hf6 : e.prog.fetchMem fSha.mem fSha.pc = some i6 :=
    hfetch_caller_e fSha ⟨6, by decide⟩ i6 hfsha_caller_load hfsha_pc dec6
  obtain ⟨s7, hs7_def⟩ : ∃ s7, s7 = e.prog.evalInst i6 fSha := ⟨_, rfl⟩
  have hs7_eq : s7 = (fSha.writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    rw [hs7_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i6, hfsha_sp, hfsha_s2] using
      exec_ldr_sp_x64 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        1#5 16#64 fSha hfsha_spAl (by rw [hfsha_sp]; exact hfsha_cr_16)
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hfsha_run
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hs7_eq]; simp only [State.advancePC, State.writeReg64, hfsha_pc, BitVec.add_assoc]; rfl
  have hs7_sp : s7.sp = sp1 := by rw [hs7_eq]; exact hfsha_sp
  have hs7_mem : s7.mem = fSha.mem := by rw [hs7_eq]; rfl
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_same _ 1#5 (by decide)]
  have hs7_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s7.mem := by
    rw [hs7_mem]; exact hfsha_caller_load

  -- Step 7: i7 (mov w9, #1)
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 :=
    hfetch_caller_e s7 ⟨7, by decide⟩ i7 hs7_caller_load hs7_pc dec7
  obtain ⟨s8, hs8_def⟩ : ∃ s8, s8 = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hs8_eq : s8 = (s7.writeReg32 (.gpr 9#5) 1#32).advancePC := by
    rw [hs8_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i7] using
      exec_movz_32 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        (.gpr 9#5) 1#16 s7
  have hs8_run : s8.status = .Running := by rw [hs8_eq]; exact hs7_run
  have hs8_pc : s8.pc = e.base + 32#64 := by rw [hs8_eq]; simp only [State.advancePC, State.writeReg32, State.writeReg64, hs7_pc, BitVec.add_assoc]; rfl
  have hs8_sp : s8.sp = sp1 := by rw [hs8_eq]; exact hs7_sp
  have hs8_mem : s8.mem = fSha.mem := by rw [hs8_eq]; exact hs7_mem
  have hs8_x1 : s8.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs8_eq, readReg64_advancePC]; change (s7.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs7_x1
  have hs8_x9_trunc : (s8.readReg64 (.gpr 9#5)).truncate 8 = 0x01#8 := by
    rw [hs8_eq, readReg64_advancePC]; change ((s7.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 9#5)).truncate 8 = 0x01#8
    rw [writeReg64_readReg64_same _ 9#5 (by decide)]; rfl
  have hs8_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s8.mem := by
    rw [hs8_mem]; exact hfsha_caller_load

  -- Step 8: i8 (strb w9, [x1])
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 :=
    hfetch_caller_e s8 ⟨8, by decide⟩ i8 hs8_caller_load hs8_pc dec8
  have hs8_cw_out : s8.mem.canWrite (s8.readReg64 (.gpr 1#5)) 1 = true := by
    rw [hs8_mem, hs8_x1, canWrite_of_perm_eq hfsha_perm]
    exact (hwrtPerm (addr a.out) (by
      change Within a.out 32 (addr a.out)
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)).2
  obtain ⟨s9, hs9_def⟩ : ∃ s9, s9 = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hs9_eq : s9 = (s8.setMem (fSha.mem.write8 (addr a.out) 0x01#8)).advancePC := by
    rw [hs9_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i8, hs8_mem, hs8_x1, hs8_x9_trunc] using
      exec_strb_gpr (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        9#5 1#5 s8 hs8_cw_out
  have hs9_run : s9.status = .Running := by rw [hs9_eq]; exact hs8_run
  have hs9_pc : s9.pc = e.base + 36#64 := by rw [hs9_eq]; simp [State.advancePC, hs8_pc]; exact bv_pc_add _ 32 4 36 rfl
  have hs9_sp : s9.sp = sp1 := by rw [hs9_eq]; exact hs8_sp
  have hs9_perm : ∀ p, s9.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs9_eq]; simp only [State.advancePC, State.setMem, perm_write8]; exact hfsha_perm p
  have hs9_lazy : ∀ p, e.state.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [hs9_eq]; exact isLazyFree_write8_false _ _ _ _ (hfsha_lazy p hp)
  have hs9_mem_out_eq : ∀ p, ¬Within a.out 32 p → ¬stack e p → s9.mem.read8 p = e.state.mem.read8 p := by
    intro p hnw hns
    rw [hs9_eq]; simp only [State.advancePC, State.setMem]
    have hne : p ≠ addr a.out := fun heq => hnw (by
      rw [heq]
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    rw [read8_write8_ne _ _ hne]
    exact hfsha_mem_out p hnw hns
  have hs9_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s9.mem :=
    codeLoaded_of_mem_eq hcl_caller0
      (fun i hi => hs9_mem_out_eq _
        (fun hw => hdatApart _ hw (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩))
        (fun hs => (hstkApart _ hs).1 (hcode_in_img 48 (by rw [htext]; omega) _ ⟨by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]; omega, by
          have hfit : e.base.toNat + i < 2 ^ 64 := by
            change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
            rw [ofWords_code_length, callerLinkedWords_length] at hi; rw [htext] at hplaced; omega
          rw [show (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).base = e.base from rfl, bv_add_toNat hfit]
          change i < (Arm64.Program.ofWords e.base callerLinkedWords).code.length at hi
          rw [ofWords_code_length, callerLinkedWords_length] at hi; omega⟩)))
      hs9_perm hs9_lazy

  -- Step 9: i9 (mov x0, #0)
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 :=
    hfetch_caller_e s9 ⟨9, by decide⟩ i9 hs9_caller_load hs9_pc dec9
  obtain ⟨s10, hs10_def⟩ : ∃ s10, s10 = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs10_eq : s10 = (s9.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs10_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i9] using
      exec_movz_64 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        (.gpr 0#5) 0#16 s9
  have hs10_run : s10.status = .Running := by rw [hs10_eq]; exact hs9_run
  have hs10_pc : s10.pc = e.base + 40#64 := by rw [hs10_eq]; simp [State.advancePC, hs9_pc]; exact bv_pc_add _ 36 4 40 rfl
  have hs10_sp : s10.sp = sp1 := by rw [hs10_eq]; exact hs9_sp
  have hs10_spAl : s10.spAligned = true := by
    unfold State.spAligned; rw [hs10_sp]; exact hsp1_aligned_bool
  have hs10_mem : s10.mem = s9.mem := by rw [hs10_eq]; rfl
  have hs10_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s10.mem := by
    rw [hs10_mem]; exact hs9_caller_load

  -- Step 10: i10 (ldp x29, x30, [sp], #32)
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 :=
    hfetch_caller_e s10 ⟨10, by decide⟩ i10 hs10_caller_load hs10_pc dec10
  have hs9_s0 : s9.mem.read64 sp1 = e.state.readReg64 (.gpr 29#5) := by
    rw [← hfsha_s0]; apply read64_of_read8_eq; intro j hj
    rw [hs9_eq]; simp only [State.advancePC, State.setMem]
    have hne : sp1 + BitVec.ofNat 64 j ≠ addr a.out := fun heq => by
      apply (hstkApart _ (hstk_in j (by omega))).2.2
      rw [heq]; change Within a.out 32 (addr a.out)
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact read8_write8_ne _ _ hne
  have hs9_s1 : s9.mem.read64 (sp1 + 8#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [← hfsha_s1]; apply read64_of_read8_eq; intro j hj
    rw [hs9_eq]; simp only [State.advancePC, State.setMem]
    have hne : sp1 + 8#64 + BitVec.ofNat 64 j ≠ addr a.out := fun heq => by
      have h_eq : sp1 + 8#64 + BitVec.ofNat 64 j = sp1 + BitVec.ofNat 64 (8 + j) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply (hstkApart _ (h_eq ▸ hstk_in (8 + j) (by omega))).2.2
      rw [heq]; change Within a.out 32 (addr a.out)
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    exact read8_write8_ne _ _ hne
  have hs10_cr0 : s10.mem.canRead s10.sp 8 = true := by
    rw [hs10_mem, hs10_sp]; exact canRead_of_perm_mono hs9_perm hs9_lazy sp1 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by simpa using hstk_in j (by omega))).1)
  have hs10_cr1 : s10.mem.canRead (s10.sp + 8#64) 8 = true := by
    rw [hs10_mem, hs10_sp]; exact canRead_of_perm_mono hs9_perm hs9_lazy (sp1 + 8#64) 8
      (canRead8_of_canRead1 _ _ fun j hj => (hstkPerm _ (by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega))).1)
  obtain ⟨s11, hs11_def⟩ : ∃ s11, s11 = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs11_eq : s11 = (((s10.writeReg64 (.gpr 29#5) (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5)
      (e.state.readReg64 (.gpr 30#5))).writeReg64 .sp sp0).advancePC := by
    rw [hs11_def, hprog]; unfold Arm64.Program.evalInst
    simpa [i10, hs10_sp, hs10_mem, hs9_s0, hs9_s1, sp1, sp0, bv_sp_sub32_add32] using
      exec_ldp_post_29_30 (Arm64.evalSvc (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).svc)
        s10 32#64 hs10_spAl hs10_cr0 hs10_cr1
  have hs11_run : s11.status = .Running := by rw [hs11_eq]; exact hs10_run
  have hs11_pc : s11.pc = e.base + 44#64 := by rw [hs11_eq]; simp [State.advancePC, hs10_pc]; exact bv_pc_add _ 40 4 44 rfl
  have hs11_sp : s11.sp = sp0 := by rw [hs11_eq]; rfl
  have hs11_mem : s11.mem = s9.mem := by rw [hs11_eq]; exact hs10_mem
  have hs11_caller_load : (Arm64.Program.ofWords e.base callerLinkedWords [] Arm64.noSyscalls).CodeLoaded s11.mem := by
    rw [hs11_mem]; exact hs9_caller_load

  -- Step 11: i11 (ret x30)
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 :=
    hfetch_caller_e s11 ⟨11, by decide⟩ i11 hs11_caller_load hs11_pc dec11
  obtain ⟨f, hf_def⟩ : ∃ f, f = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hf_eq : f = s11.setPC (e.state.readReg64 (.gpr 30#5)) := by
    rw [hf_def, hprog]; unfold Arm64.Program.evalInst Arm64.execInstWithSvc
    have hs11_x30 : s11.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs11_eq, readReg64_advancePC, readReg64_writeReg64_sp,
        writeReg64_readReg64_same _ 30#5 (by decide)]
    simp only [i11, hs11_x30]
  have hf_run : f.status = .Running := by rw [hf_eq]; exact hs11_run
  have hf_pc : f.pc = Contract.ret e := by
    rw [hf_eq]; change e.state.readReg64 (.gpr 30#5) = e.state.readReg64 (argReg 30); rfl
  have hf_sp : f.sp = e.state.sp := by rw [hf_eq]; exact hs11_sp
  have hf_mem : f.mem = s9.mem := by rw [hf_eq]; exact hs11_mem
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    rw [show argReg 0 = .gpr 0#5 from rfl]
    rw [hf_eq, readReg64_setPC, hs11_eq, readReg64_advancePC, readReg64_writeReg64_sp]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_same _ 0#5 (by decide)]
  have hf_nv : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    rcases (by omega : k = 29 ∨ (19 ≤ k ∧ k ≤ 28)) with rfl | ⟨hk1', hk2'⟩
    · rw [show argReg 29 = .gpr 29#5 from rfl]
      rw [hf_eq, readReg64_setPC, hs11_eq, readReg64_advancePC, readReg64_writeReg64_sp,
        writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ 29#5 (by decide)]
    · have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk9 : BitVec.ofNat 5 k ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk1' : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk2' : BitVec.ofNat 5 k ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hsha_nv := hRetSha.2.2.1 k hk1 (by omega)
      change fSha.readReg64 (argReg k) = s6.readReg64 (argReg k) at hsha_nv
      dsimp only [argReg] at hsha_nv ⊢
      rw [hf_eq, readReg64_setPC, hs11_eq, readReg64_advancePC, readReg64_writeReg64_sp,
        writeReg64_readReg64_diff _ _ _ _ hk30, writeReg64_readReg64_diff _ _ _ _ hk29]
      rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk0]
      rw [hs9_eq, readReg64_advancePC, readReg64_setMem]
      rw [hs8_eq, readReg64_advancePC]
      change (s7.writeReg64 (.gpr 9#5) _).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
      rw [writeReg64_readReg64_diff _ _ _ _ hk9, hs7_eq, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hk1']
      rw [hsha_nv]
      rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ hk30]
      rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk1']
      rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk2']
      rw [hs3_eq, readReg64_advancePC, readReg64_setMem]
      rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hk29]
      rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
  have hf_x18 : f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have hsha_x18 := hRetSha.2.2.2
    change fSha.readReg64 (argReg 18) = s6.readReg64 (argReg 18) at hsha_x18
    rw [show argReg 18 = .gpr 18#5 from rfl] at hsha_x18 ⊢
    rw [hf_eq, readReg64_setPC, hs11_eq, readReg64_advancePC, readReg64_writeReg64_sp,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs10_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs9_eq, readReg64_advancePC, readReg64_setMem, hs8_eq, readReg64_advancePC]
    change (s7.writeReg64 (.gpr 9#5) _).readReg64 (.gpr 18#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs7_eq, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hsha_x18]
    rw [hs6_eq, readReg64_setPC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs5_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs4_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs3_eq, readReg64_advancePC, readReg64_setMem]
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]

  -- Assemble DWalk
  let preEvs := [mkEvent i0 e.state, mkEvent i1 s1, mkEvent i2 s2, mkEvent i3 s3, mkEvent i4 s4, mkEvent i5 s5]
  let postEvs := [mkEvent i6 fSha, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9, mkEvent i10 s10, mkEvent i11 s11]
  let evs := preEvs ++ (evsSha ++ postEvs)
  have hwPost : DWalk e.prog e.mkEvent 0 fSha f postEvs := by
    rw [hmk]
    have h11 : DWalk e.prog mkEvent 0 s11 f [mkEvent i11 s11] := by
      have h11_raw : DWalk e.prog mkEvent 0 s11 (e.prog.evalInst i11 s11) [mkEvent i11 s11] :=
        .last hs11_run hf11 (by simp [i11, isReturn]) (hf_def ▸ hf_run)
      exact hf_def ▸ h11_raw
    have h10 : DWalk e.prog mkEvent 0 s10 f [mkEvent i10 s10, mkEvent i11 s11] := by
      refine dwalk_flat_step hs10_run hf10 (by decide) (by decide) ?_
      rw [← hs11_def]; exact h11
    have h9 : DWalk e.prog mkEvent 0 s9 f [mkEvent i9 s9, mkEvent i10 s10, mkEvent i11 s11] := by
      refine dwalk_flat_step hs9_run hf9 (by decide) (by decide) ?_
      rw [← hs10_def]; exact h10
    have h8 : DWalk e.prog mkEvent 0 s8 f [mkEvent i8 s8, mkEvent i9 s9, mkEvent i10 s10, mkEvent i11 s11] := by
      refine dwalk_flat_step hs8_run hf8 (by decide) (by decide) ?_
      rw [← hs9_def]; exact h9
    have h7 : DWalk e.prog mkEvent 0 s7 f [mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9, mkEvent i10 s10, mkEvent i11 s11] := by
      refine dwalk_flat_step hs7_run hf7 (by decide) (by decide) ?_
      rw [← hs8_def]; exact h8
    refine dwalk_flat_step hfsha_run hf6 (by decide) (by decide) ?_
    rw [← hs7_def]; exact h7
  have hwCallPlusPost : DWalk e.prog e.mkEvent 1 s6 f (evsSha ++ postEvs) :=
    dwalk_bind0 hwSha_lifted hwPost
  have hwAll : DWalk e.prog e.mkEvent 0 e.state f evs := by
    rw [hmk]
    have hwCallPlusPost' : DWalk e.prog mkEvent 1 s6 f (evsSha ++ postEvs) := by rwa [← hmk]
    have h5 : DWalk e.prog mkEvent 0 s5 f (mkEvent i5 s5 :: (evsSha ++ postEvs)) := by
      refine .step hs5_run hf5 (by simp [i5, isReturn]) ?_
      have hda : depthAfter i5 0 = 1 := rfl
      rw [hda, ← hs6_def]; exact hwCallPlusPost'
    have h4 : DWalk e.prog mkEvent 0 s4 f (mkEvent i4 s4 :: mkEvent i5 s5 :: (evsSha ++ postEvs)) := by
      refine dwalk_flat_step hs4_run hf4 (by decide) (by decide) ?_
      rw [← hs5_def]; exact h5
    have h3 : DWalk e.prog mkEvent 0 s3 f (mkEvent i3 s3 :: mkEvent i4 s4 :: mkEvent i5 s5 :: (evsSha ++ postEvs)) := by
      refine dwalk_flat_step hs3_run hf3 (by decide) (by decide) ?_
      rw [← hs4_def]; exact h4
    have h2 : DWalk e.prog mkEvent 0 s2 f (mkEvent i2 s2 :: mkEvent i3 s3 :: mkEvent i4 s4 :: mkEvent i5 s5 :: (evsSha ++ postEvs)) := by
      refine dwalk_flat_step hs2_run hf2 (by decide) (by decide) ?_
      rw [← hs3_def]; exact h3
    have h1 : DWalk e.prog mkEvent 0 s1 f (mkEvent i1 s1 :: mkEvent i2 s2 :: mkEvent i3 s3 :: mkEvent i4 s4 :: mkEvent i5 s5 :: (evsSha ++ postEvs)) := by
      refine dwalk_flat_step hs1_run hf1 (by decide) (by decide) ?_
      rw [← hs2_def]; exact h2
    refine dwalk_flat_step hrun0 hf0 (by decide) (by decide) ?_
    rw [← hs1_def]; exact h1

  -- Result proof (`HoldsBytes ... versionedHashBytes`)
  have hf_mem_byte0 : f.mem.read8 (addr a.out) = 0x01#8 := by
    rw [hf_mem, hs9_eq]; simp [Arm64.State.advancePC, Arm64.State.setMem]
  have hf_mem_rest : ∀ i, 1 ≤ i → i < 32 → f.mem.read8 (addr (a.out + i)) = fSha.mem.read8 (addr (a.out + i)) := by
    intro i hi1 hi2
    rw [hf_mem, hs9_eq]; simp only [State.advancePC, State.setMem]
    have hne : addr (a.out + i) ≠ addr a.out := by
      intro h; have := congrArg BitVec.toNat h
      have hf := hent.2.2.1; unfold Fits at hf
      simp only [addr, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
    exact read8_write8_ne _ _ hne
  have hs6_read_kzg : ∀ p, shaShortSpec.readable s6.mem.read8 shaArgs p → s6.mem.read8 p = m p := by
    intro p hp
    have hns : ¬Within sp1.toNat 32 p := fun hw => (hstkApart p (hstk_32 p hw)).2.1 hp
    rw [hs6_cells_out p hns, hmem0 p]
  have hsha_digest_eq : Sha256Short.sha256Digest s6.mem.read8 shaArgs =
      Sha256Short.sha256Digest m ⟨a.kzg_commitment, 48, a.out⟩ := by
    unfold Sha256Short.sha256Digest
    congr 2
    unfold bytesAt
    apply congrArg ByteArray.mk; apply congrArg List.toArray; apply List.ext_getElem
    · dsimp only [shaArgs]; simp [List.length_map, List.length_range]
    · intro i hi1 _
      have hi48 : i < 48 := by simpa [shaArgs] using hi1
      simp only [List.getElem_map, List.getElem_range]
      unfold byteAt; apply UInt8.eq_of_toBitVec_eq
      exact hs6_read_kzg _ (by
        change Within a.kzg_commitment 48 (addr (a.kzg_commitment + i))
        unfold Within; have := hent.1; unfold Fits at *
        rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  have hvh_holds : HoldsBytes f.mem.read8 a.out (versionedHashBytes m a) := by
    apply holdsBytes_versionedHash_of_sha256_patch m fSha.mem.read8 f.mem.read8 a
    · rw [← hsha_digest_eq]; exact hGuarSha.result.2
    · exact hf_mem_byte0
    · exact hf_mem_rest

  -- Trace projection proofs
  have h_dataBytes_app : ∀ (b : Bool) (l1 l2 : List Event),
      Contract.dataBytes e b (l1 ++ l2) = Contract.dataBytes e b l1 ++ Contract.dataBytes e b l2 := by
    intro b l1 l2; unfold Contract.dataBytes; simp [List.flatMap_append, List.filter_append]
  have hrd_pre : Contract.dataBytes e false preEvs = [] := by
    simp [Contract.dataBytes, preEvs, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent,
      i0, i1, i2, i3, i4, i5, dataAccesses, Arm64.evalAddrMode]
  have hwr_pre : Contract.dataBytes e true preEvs = [] := by
    have ha0 : Contract.dataBytes e true [mkEvent i0 e.state] = [] := by
      dsimp only [Contract.dataBytes]
      simp only [Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i0, dataAccesses, Arm64.evalAddrMode,
        Arm64.State.readReg64, Arm64.MemWidth.bytes, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, DataAccess.addresses, List.filter_append]
      rw [show (e.state.sp + 0xffffffffffffffe0#64) = sp1 from bv_sp_sub32_neg32 e.state.sp]
      change (List.filter (fun p => !decide (stack e p) && !decide (image e p))
          ((List.range 8).map fun j => sp1 + BitVec.ofNat 64 j) ++
        List.filter (fun p => !decide (stack e p) && !decide (image e p))
          ((List.range 8).map fun j => sp1 + 8#64 + BitVec.ofNat 64 j)) = []
      rw [filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_in j (by omega))]
      have hsub8 : ∀ j < 8, stack e (sp1 + 8#64 + BitVec.ofNat 64 j) := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega)
      rw [filter_stack_range_eq_nil e (sp1 + 8#64) 8 hsub8]
      rfl
    have ha2 : Contract.dataBytes e true [mkEvent i2 s2] = [] := by
      dsimp only [Contract.dataBytes]
      simp only [Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i2, dataAccesses, Arm64.evalAddrMode,
        Arm64.State.readReg64, hs2_sp, Arm64.MemWidth.bytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte, DataAccess.addresses]
      exact filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (16 + j) (by omega))
    have ha_rest : Contract.dataBytes e true [mkEvent i1 s1] = [] ∧
        Contract.dataBytes e true [mkEvent i3 s3] = [] ∧
        Contract.dataBytes e true [mkEvent i4 s4] = [] ∧
        Contract.dataBytes e true [mkEvent i5 s5] = [] := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Contract.dataBytes, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i1, i3, i4, i5, dataAccesses]
    change Contract.dataBytes e true ([mkEvent i0 e.state] ++ [mkEvent i1 s1] ++ [mkEvent i2 s2] ++
      [mkEvent i3 s3] ++ [mkEvent i4 s4] ++ [mkEvent i5 s5]) = []
    rw [h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app,
      ha0, ha2, ha_rest.1, ha_rest.2.1, ha_rest.2.2.1, ha_rest.2.2.2]
    rfl
  have hrd_post : Contract.dataBytes e false postEvs = [] := by
    have hb0 : Contract.dataBytes e false [mkEvent i6 fSha] = [] := by
      dsimp only [Contract.dataBytes]
      simp only [Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i6, dataAccesses, Arm64.evalAddrMode,
        Arm64.State.readReg64, hfsha_sp, Arm64.MemWidth.bytes, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.filter_cons, List.filter_nil, beq_self_eq_true, ↓reduceIte, DataAccess.addresses]
      exact filter_stack_range_eq_nil e (sp1 + 16#64) 8 (fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (16 + j) (by omega))
    have hb4 : Contract.dataBytes e false [mkEvent i10 s10] = [] := by
      dsimp only [Contract.dataBytes]
      simp only [Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i10, dataAccesses, Arm64.evalAddrMode,
        Arm64.State.readReg64, hs10_sp, Arm64.MemWidth.bytes, Bool.false_eq_true, ↓reduceIte,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_cons, List.filter_nil,
        beq_self_eq_true, DataAccess.addresses, List.filter_append]
      rw [filter_stack_range_eq_nil e sp1 8 (fun j hj => hstk_in j (by omega))]
      have hsub8 : ∀ j < 8, stack e (sp1 + 8#64 + BitVec.ofNat 64 j) := fun j hj => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hstk_in (8 + j) (by omega)
      rw [filter_stack_range_eq_nil e (sp1 + 8#64) 8 hsub8]
      rfl
    have hb_rest : Contract.dataBytes e false [mkEvent i7 s7] = [] ∧
        Contract.dataBytes e false [mkEvent i8 s8] = [] ∧
        Contract.dataBytes e false [mkEvent i9 s9] = [] ∧
        Contract.dataBytes e false [mkEvent i11 s11] = [] := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [Contract.dataBytes, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i7, i8, i9, i11, dataAccesses]
    change Contract.dataBytes e false ([mkEvent i6 fSha] ++ [mkEvent i7 s7] ++ [mkEvent i8 s8] ++
      [mkEvent i9 s9] ++ [mkEvent i10 s10] ++ [mkEvent i11 s11]) = []
    rw [h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app,
      hb0, hb4, hb_rest.1, hb_rest.2.1, hb_rest.2.2.1, hb_rest.2.2.2]
    rfl
  have hwr_post : Contract.dataBytes e true postEvs = [addr a.out] := by
    have hns_out : ¬stack e (addr a.out) := fun hs => (hstkApart _ hs).2.2 (by
      change Within a.out 32 (addr a.out)
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hnc_out : ¬image e (addr a.out) := hdatApart _ (by
      change Within a.out 32 (addr a.out)
      unfold Within; have hf := hent.2.2.1; unfold Fits at hf
      rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
    have hc_rest : Contract.dataBytes e true [mkEvent i6 fSha] = [] ∧
        Contract.dataBytes e true [mkEvent i7 s7] = [] ∧
        Contract.dataBytes e true [mkEvent i9 s9] = [] ∧
        Contract.dataBytes e true [mkEvent i10 s10] = [] ∧
        Contract.dataBytes e true [mkEvent i11 s11] = [] := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [Contract.dataBytes, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i6, i7, i9, i10, i11, dataAccesses]
    have hc2 : Contract.dataBytes e true [mkEvent i8 s8] = [addr a.out] := by
      dsimp only [Contract.dataBytes]
      simp [Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i8, dataAccesses, Arm64.evalAddrMode,
        hs8_x1, Arm64.MemWidth.bytes, DataAccess.addresses, hns_out, hnc_out]
    change Contract.dataBytes e true ([mkEvent i6 fSha] ++ [mkEvent i7 s7] ++ [mkEvent i8 s8] ++
      [mkEvent i9 s9] ++ [mkEvent i10 s10] ++ [mkEvent i11 s11]) = [addr a.out]
    rw [h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app, h_dataBytes_app,
      hc_rest.1, hc_rest.2.1, hc2, hc_rest.2.2.1, hc_rest.2.2.2.1, hc_rest.2.2.2.2]
    rfl
  have hfilter_sha (b : Bool) :
      Contract.dataBytes e b evsSha =
        (Contract.dataBytes eSha b evsSha).filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [Contract.dataBytes]
    rw [List.filter_filter]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hse : stack e p <;> by_cases hie : image e p
    · simp [hse, hie]
    · simp [hse, hie]
    · simp [hse, hie]
    · simp [hse, hie, mt (heSha_stk_sub p) hse, mt (heSha_img_sub p) hie]
  have hreads_eq : (project e f evs).reads =
      (project eSha fSha evsSha).reads.filter (fun p => !decide (stack e p) && !decide (image e p)) := by
    dsimp only [project]
    rw [show evs = preEvs ++ evsSha ++ postEvs from rfl, h_dataBytes_app, h_dataBytes_app,
      hrd_pre, hrd_post, List.nil_append, List.append_nil]
    exact hfilter_sha false
  have hwrites_eq : (project e f evs).writes =
      (project eSha fSha evsSha).writes.filter (fun p => !decide (stack e p) && !decide (image e p)) ++
      [addr a.out] := by
    dsimp only [project]
    rw [show evs = preEvs ++ evsSha ++ postEvs from rfl, h_dataBytes_app, h_dataBytes_app,
      hwr_pre, List.nil_append, hwr_post]
    exact congrArg (· ++ [addr a.out]) (hfilter_sha true)

  have hcalls_app : ∀ l1 l2 : List Event, Contract.calls e (l1 ++ l2) = Contract.calls e l1 ++ Contract.calls e l2 := by
    intro l1 l2; unfold Contract.calls; exact List.filterMap_append
  have hcalls_pre : Contract.calls e preEvs = ["lantern_sha256_short"] := by
    have htarget : s5.pc + 28#64 = e.base + 48#64 := by rw [hs5_pc]; exact bv_pc_20_28_48 e.base
    simp [Contract.calls, preEvs, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i0, i1, i2, i3, i4, i5, htarget, hcn1]
  have hcalls_post : Contract.calls e postEvs = [] := by
    simp [Contract.calls, postEvs, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent, i6, i7, i8, i9, i10, i11]
  have hcalls_sha : Contract.calls e evsSha = Contract.calls eSha evsSha := rfl
  have hcalls_eq : (project e f evs).calls = "lantern_sha256_short" :: (project eSha fSha evsSha).calls := by
    dsimp only [project]
    rw [show evs = preEvs ++ evsSha ++ postEvs from rfl, hcalls_app, hcalls_app,
      hcalls_pre, hcalls_post, List.append_nil, hcalls_sha]
    rfl
  have hsteps_eq : (project e f evs).steps = 12 + (project eSha fSha evsSha).steps := by
    dsimp only [project, evs, preEvs, postEvs]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  have hstack_le : (project e f evs).stack ≤ 592 := by
    dsimp only [project]
    apply stackUse_le_of_all
    intro ev hev
    simp only [evs, List.mem_append] at hev
    rcases hev with h1 | (h2 | h3)
    · simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
      have hle : (e.state.sp - sp1).toNat ≤ 592 := by
        change (sp0 - sp1).toNat ≤ 592
        rw [BitVec.toNat_sub, hsp1_nat]
        omega
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs1_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs2_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs3_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs4_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs5_sp]; exact hle
    · have hesha_sp : eSha.state.sp = sp1 := hs6_sp
      have hsha_stk : (sp1 - ev.low).toNat ≤ 560 := by
        have h1 := hGuarSha.stack
        dsimp only [project, stackUse, shaShortSpec] at h1
        have hmem_fold : ∀ (l : List Event) (init : Nat),
            ev ∈ l → (eSha.state.sp - ev.low).toNat ≤ (l.map fun ev => (eSha.state.sp - ev.low).toNat).foldl max init := by
          intro l init hevl
          induction l generalizing init with
          | nil => cases hevl
          | cons hd tl ih =>
            simp only [List.map_cons, List.foldl_cons]
            rcases List.mem_cons.mp hevl with rfl | htl
            · have hge : ∀ (ys : List Nat) (a0 : Nat), a0 ≤ ys.foldl max a0 := by
                intro ys; induction ys with
                | nil => intro a0; exact le_refl a0
                | cons _ _ ihy => intro a0; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihy _)
              exact le_trans (le_max_right _ _) (hge _ (max init (eSha.state.sp - ev.low).toNat))
            · exact ih _ htl
        rw [← hesha_sp]
        exact le_trans (hmem_fold evsSha 0 h2) h1
      have hdiff : e.state.sp - ev.low = 32#64 + (sp1 - ev.low) := bv_stk_diff e.state.sp ev.low
      rw [hdiff, BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · have hle : (e.state.sp - sp1).toNat ≤ 592 := by
        change (sp0 - sp1).toNat ≤ 592
        rw [BitVec.toNat_sub, hsp1_nat]
        omega
      simp only [postEvs, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hfsha_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs7_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs8_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs9_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs10_sp]; exact hle
      · dsimp only [mkEvent, Lantern.Proofs.ARM64.lantern_sha256_short.mkEvent]; rw [hs11_sp]; simp [sp0]

  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) :=
    { result := ⟨by dsimp only [project]; rw [hf_x0]; rfl, hvh_holds⟩
      writes := fun p hp => by
        rw [hwrites_eq, List.mem_append, List.mem_filter, List.mem_singleton] at hp
        rcases hp with ⟨hp, _⟩ | rfl
        · exact Or.inl (by rcases hGuarSha.writes p hp with hw | hrf; exact hw; cases hrf)
        · exact Or.inl (by
            change Within a.out 32 (addr a.out)
            unfold Within; have hf := hent.2.2.1; unfold Fits at hf
            rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      reads := fun p hp => by
        rw [hreads_eq, List.mem_filter] at hp
        rcases hGuarSha.reads p hp.1 with hr | hw | hrf
        · exact Or.inl hr
        · exact Or.inr (Or.inl hw)
        · cases hrf
      unchanged := fun p hnw _ hns => by
        change f.mem.read8 p = m p
        rw [hf_mem, hs9_mem_out_eq p hnw hns, hmem0 p]
      rollback := fun _ p hp => by cases hp
      noFailedEffects := fun _ => rfl
      calls := fun c hc => by
        rw [hcalls_eq, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · decide
        · have hc_sha := hGuarSha.calls c hc'
          dsimp only [shaShortSpec, Lantern.Reference.Sha256Short.spec] at hc_sha
          rcases List.mem_singleton.mp hc_sha with rfl
          decide
      stack := hstack_le
      steps := by
        rw [hsteps_eq]
        have hstep_sha : (project eSha fSha evsSha).steps ≤
            Lantern.ARM64.lantern_sha256_short.stepBound s6.mem.read8 shaArgs := hGuarSha.steps
        change (project eSha fSha evsSha).steps ≤ 9000 at hstep_sha
        dsimp only [stepBound]; omega
      effects := rfl }
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_nv, hf_x18⟩
  exact ⟨evs, f, hwAll, hguar, hret, s6, fSha, evsSha,
    hShaAdm, hShaEnt, hwSha, hs6_pc, hs6_sp, hs6_regs, hs6_read_kzg,
    hreads_eq, hwrites_eq, hcalls_eq, rfl, hsteps_eq⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨evs, f, hw, hguar, hret, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hw, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hpubMem hex1 hex2
  change Contract.Env at e1 e2
  obtain ⟨evs1, f1', hw1, _, _, s6_1, fSha1, evsSha1,
      hShaAdm1, hShaEnt1, hwSha1, hs1_pc, hs1_sp, hs1_regs, hs1_mem,
      hrd1, hwr1, hcl1, heff1, hstp1⟩ := eval_fn e1 m1 a hent1 hfix1 hadm1
  obtain ⟨evs2, f2', hw2, _, _, s6_2, fSha2, evsSha2,
      hShaAdm2, hShaEnt2, hwSha2, hs2_pc, hs2_sp, hs2_regs, hs2_mem,
      hrd2, hwr2, hcl2, heff2, hstp2⟩ := eval_fn e2 m2 a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', rfl⟩
  rcases hex2 with ⟨evs2', hw2', rfl⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rcases hpub with ⟨hbase, htext, _, hsb, _, hsp, harg⟩
  let shaArgs : ShaShortArgs := ⟨a.kzg_commitment, 48, a.out⟩
  have hShaPub : Lantern.Proofs.ARM64.Contract.SamePublic (mkShaEnv e1 s6_1) (mkShaEnv e2 s6_2) := by
    refine ⟨?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · dsimp only [mkShaEnv]; rw [hbase]
    · dsimp only [mkShaEnv]; rw [hs1_pc, hs2_pc, hbase]
    · dsimp only [mkShaEnv]; rw [hs1_sp, hs2_sp, hsp]
    · intro k hk
      dsimp only [mkShaEnv]
      rw [hs1_regs k hk, hs2_regs k hk]
      rcases hk with hk | rfl
      · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < 8)) with rfl | rfl | rfl | ⟨_, _⟩
        · rfl
        · rfl
        · rfl
        · simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 30 by omega]
          exact harg k (Or.inl (by omega))
      · simp [hbase]
  have hShaPubMem : ∀ p, shaShortSpec.readable s6_1.mem.read8 shaArgs p →
      ¬shaShortSpec.secret s6_1.mem.read8 shaArgs p →
      s6_1.mem.read8 p = s6_2.mem.read8 p := by
    intro p hp hns
    rw [hs1_mem p hp, hs2_mem p hp]
    exact _hpubMem p hp hns
  have hShaPT := Lantern.ARM64.lantern_sha256_short.publicTrace
    (mkShaEnv e1 s6_1) (mkShaEnv e2 s6_2) s6_1.mem.read8 s6_2.mem.read8 shaArgs
    fSha1 fSha2 (project (mkShaEnv e1 s6_1) fSha1 evsSha1) (project (mkShaEnv e2 s6_2) fSha2 evsSha2)
    hShaEnt1 hShaEnt2 hShaAdm1 hShaAdm2 hShaPub hShaPubMem
    ⟨evsSha1, hwSha1, rfl⟩ ⟨evsSha2, hwSha2, rfl⟩
  rcases hShaPT with ⟨hSrd, hSwr, hScl, _, hSst⟩
  have hpred_eq : ∀ p,
      (!decide (stack e1 p) && !decide (image e1 p)) =
      (!decide (stack e2 p) && !decide (image e2 p)) := by
    intro p
    have hstk_iff : stack e1 p ↔ stack e2 p := by unfold stack; rw [hsp, hsb]
    have himg_iff : image e1 p ↔ image e2 p := by unfold image Within; rw [hbase, htext]
    have hds : decide (stack e1 p) = decide (stack e2 p) := by rw [decide_eq_decide]; exact hstk_iff
    have hdi : decide (image e1 p) = decide (image e2 p) := by rw [decide_eq_decide]; exact himg_iff
    rw [hds, hdi]
  have hfilter_eq : ∀ (l1 l2 : List Lantern.Reference.Address), l1 = l2 →
      l1.filter (fun p => !decide (stack e1 p) && !decide (image e1 p)) =
      l2.filter (fun p => !decide (stack e2 p) && !decide (image e2 p)) := by
    intro l1 l2 h12; subst h12
    exact congrArg (fun f => List.filter f l1) (funext hpred_eq)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hrd1, hrd2]; exact hfilter_eq _ _ hSrd
  · rw [hwr1, hwr2, hfilter_eq _ _ hSwr]
  · rw [hcl1, hcl2, hScl]
  · rw [heff1, heff2]
  · rw [hstp1, hstp2, hSst]

/-! ## Non-Vacuity Witness -/

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wCryBase : BitVec 64 := wBase + 128#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x300000⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase linkedWords [] Arm64.noSyscalls
private def wCryProg : Arm64.Program := Crypto.ARM64.Imported.program wCryBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 128 then
        some (some Perm.rx, wProg.code[p.toNat - wBase.toNat]!)
      else if wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896 then
        some (some Perm.rx, wCryProg.code[p.toNat - wCryBase.toNat]!)
      else if wSp.toNat - 592 ≤ p.toNat ∧ p.toNat < wSp.toNat then
        some (some Perm.rw, 0#8)
      else if 0x200000 ≤ p.toNat ∧ p.toNat < 0x200030 then
        some (some Perm.rw, 0#8)
      else if 0x300000 ≤ p.toNat ∧ p.toNat < 0x300020 then
        some (some Perm.rw, 0#8)
      else none }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := (RegFile.empty.write 0#5 (addr wArgs.kzg_commitment)).write 1#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 128 + 896
    calleeName := fun p =>
      if p = wBase + 48#64 then "lantern_sha256_short"
      else if p = wCryBase then "crypto_sha256"
      else ""
    mkEvent := mkEvent
    stackBytes := 592
    entryOffset := 0 }

private theorem mem_loaded_rx_of_cells (m : Arm64.Memory) (a : BitVec 64) (b : BitVec 8)
    (h : m.cells a = some (some Arm64.Perm.rx, b)) :
    m.read8 a = b ∧ m.perm a = some Arm64.Perm.rx ∧ m.isLazyFree a = false := by
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hal : prog.base.toNat % 4 = 0) (hlen : prog.code.length = n) (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n →
      m.cells (prog.base + BitVec.ofNat 64 i) = some (some Arm64.Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hal, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have h1 := hcells i (by rwa [← hlen])
  rw [getElem!_pos prog.code i hi] at h1
  exact mem_loaded_rx_of_cells m (prog.base + BitVec.ofNat 64 i) prog.code[i] h1

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hlen : wProg.code.length = 128 := by
    change (Arm64.Program.ofWords wBase linkedWords).code.length = 128
    rw [ofWords_code_length, linkedWords_length]
  have hbase : wProg.base = wBase := rfl
  refine codeLoaded_of_cells_fn wProg wMem 128 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wBase.toNat = 0x100000 from rfl]; omega)]
  have hc1 : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
      (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 128 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wProg.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_left hc1, hidx]

private theorem wCryProg_loaded : wCryProg.CodeLoaded wMem := by
  have hlen : wCryProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  have hbase : wCryProg.base = wCryBase := rfl
  have hcry_nat : wCryBase.toNat = 0x100080 := rfl
  have hbase_nat : wBase.toNat = 0x100000 := rfl
  refine codeLoaded_of_cells_fn wCryProg wMem 896 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wCryProg.base + BitVec.ofNat 64 i).toNat = wCryBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [hcry_nat]; omega)]
  have hnot1 : ¬(wBase.toNat ≤ (wCryProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCryProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 128) := by
    rw [hp, hcry_nat, hbase_nat]; omega
  have hc2 : wCryBase.toNat ≤ (wCryProg.base + BitVec.ofNat 64 i).toNat ∧
      (wCryProg.base + BitVec.ofNat 64 i).toNat < wCryBase.toNat + 896 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wCryProg.base + BitVec.ofNat 64 i).toNat - wCryBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_right hnot1, ite_eq_left hc2, hidx]

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, by decide, by decide, wCryProg_loaded⟩, ?_⟩
    refine
      { loaded := wProg_loaded
        placed := by decide
        running := rfl
        pc := rfl
        memory := fun _ => rfl
        argCount := by decide
        argRegs := by
          intro i hi
          match i with
          | 0 | 1 => decide +revert
          | _ + 2 => change _ < 2 at hi; omega
        argFit := by decide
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
      change wSp.toNat - 592 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (128 + 896) at hc
        rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
      · intro hr; change Within wArgs.kzg_commitment 48 p at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (128 + 896) at hc
      rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 592 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 128) := by
        rw [show wBase.toNat = 0x100000 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100080 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩
    · intro p hp
      change Within wArgs.kzg_commitment 48 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 128) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100080 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 592 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      rfl
    · intro p hp
      change Within wArgs.out 32 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 128) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wCryBase.toNat ≤ p.toNat ∧ p.toNat < wCryBase.toNat + 896) := by
        rw [show wCryBase.toNat = 0x100080 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 592 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hnot4 : ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200030) := by omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_right hnot4, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash

namespace Lantern.ARM64.lantern_kzg_commitment_to_versioned_hash

abbrev machine : Lantern.Contract.Machine Lantern.Reference.KzgCommitmentToVersionedHash.Args :=
  Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.KzgCommitmentToVersionedHash.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash.stepBound

theorem equal :
    Lantern.Reference.KzgCommitmentToVersionedHash.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash.equal

theorem publicTrace :
    Lantern.Reference.KzgCommitmentToVersionedHash.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.KzgCommitmentToVersionedHash.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_kzg_commitment_to_versioned_hash.nonVacuity

end Lantern.ARM64.lantern_kzg_commitment_to_versioned_hash
