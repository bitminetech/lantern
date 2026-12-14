import LanternModels.RISCV64.lantern_kzg_commitment_to_versioned_hashImage
import LanternProofs.RISCV64.lantern_sha256_short.Equal

/-!
Relocate the backward AUIPC/JALR pair in the KZG versioned hash body.
RISC-V Linux links with relaxation disabled, so the two call instructions
retain their original width.
-/
noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_kzg_commitment_to_versioned_hash

open LeanRV64D LeanRV64D.Functions
open Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Models.RISCV64.lantern_kzg_commitment_to_versioned_hash
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem
open LeanRV64D
open LeanRV64D.Functions
open Lantern.Reference.Sha256Short

open Lantern.RISCV64.lantern_sha256_short in
/-- The verified wrapper and the crypto body share the caller's loaded span.
The wrapper is at the low address of that span, before the KZG caller. -/
def shortEnv (e : Env) (m : SailMachine) (s : CPU) : Env :=
  { e with
    cpu := s
    sail := m
    entryOffset := 0
    bound := 624
    calleeName := fun a => if a == shaAddress e then "crypto_sha256" else ""
    view := StateAgrees ramWindowPred m s
    board := ScalarBoard m
    placed := RAMWindow e.base e.textBytes
    imageRead := CodeLoaded e.base e.textBytes s.mem
    canRead := ramWindowPred
    canWrite := ramWindowPred
    execRun := SailWalk e.textBytes e.base (shaAddress e) }

open Lantern.RISCV64.lantern_sha256_short in
/-- Invoke the verified wrapper contract in the same Sail machine and memory. -/
theorem runShort (e : Env) (start : SailMachine) (s : CPU)
    (m : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256Short.Args)
    (entry : spec.entry m a)
    (layout : fixEnv (shortEnv e start s))
    (adm : Admissible (argsList a) 624 (spec.readable m a) (spec.writable m a)
      (shortEnv e start s) m) :
    ∃ (f : Final) (events : List Event),
      SailWalk e.textBytes e.base (shaAddress e) start s f.sail f.cpu events ∧
      spec.Guarantees .riscv64 stepBound (stack (shortEnv e start s)) m a
        (project (shortEnv e start s) f.cpu events) ∧
      Returned (shortEnv e start s) f := by
  have admissible : machine.admissible (shortEnv e start s) m a := ⟨layout, adm⟩
  obtain ⟨⟨f, run, events, walked, proj⟩, guarantees⟩ :=
    equal (shortEnv e start s) m a entry admissible
  have post := guarantees f run ⟨events, walked, proj⟩
  rw [proj] at post
  exact ⟨f, events, walked, post.1, post.2⟩


def upper (disp : BitVec 64) : BitVec 20 :=
  (disp + 2048#64).extractLsb' 12 20

def lower (disp : BitVec 64) : BitVec 12 :=
  disp.setWidth 12

def auipc (disp : BitVec 64) : BitVec 32 :=
  upper disp ++ 0x097#12

def jalr (disp : BitVec 64) : BitVec 32 :=
  lower disp ++ 0x080e7#20

def computedDisp (disp : BitVec 64) : BitVec 64 :=
  ((upper disp).signExtend 64 <<< 12) + (lower disp).signExtend 64

/-- JALR clears the low address bit. Every linked short SHA entry is aligned. -/
theorem shortTarget (site short : BitVec 64)
    (aligned : short.getLsbD 0 = false)
    (encodes : computedDisp (short - site) = short - site) :
    (site + computedDisp (short - site)) &&& 0xfffffffffffffffe#64 = short := by
  rw [encodes]
  have h : site + (short - site) = short := by bv_omega
  rw [h]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  rw [BitVec.getLsbD_and]
  cases i with
  | zero =>
    change (short.getLsbD 0 && false) = short.getLsbD 0
    rw [aligned]; rfl
  | succ i =>
    have hMask : (0xfffffffffffffffe#64).getLsbD (i + 1) = true := by
      have hWord : (0xfffffffffffffffe#64) = BitVec.allOnes 63 ++ 0#1 := rfl
      rw [hWord, BitVec.getLsbD_append]
      simp only [show ¬ i + 1 < 1 by omega, ↓reduceIte]
      have hIndex : i + 1 - 1 = i := by omega
      rw [hIndex, BitVec.getLsbD_allOnes]
      exact decide_eq_true (by omega)
    rw [hMask, Bool.and_true]

private def patch32 (bs : List (BitVec 8)) (off : Nat) (w : BitVec 32) : List (BitVec 8) :=
  (((bs.set off (w.extractLsb' 0 8)).set (off + 1) (w.extractLsb' 8 8)).set
    (off + 2) (w.extractLsb' 16 8)).set (off + 3) (w.extractLsb' 24 8)

private def rawCodeBytes : List (BitVec 8) :=
  bytes0.data.toList.map UInt8.toBitVec

set_option maxRecDepth 4000 in
private theorem rawCodeBytes_length : rawCodeBytes.length = 40 := rfl

def linkedBytes (disp : BitVec 64) : List (BitVec 8) :=
  let b := patch32 rawCodeBytes 0x10 (auipc disp)
  patch32 b 0x14 (jalr disp)

theorem linkedBytes_length (disp : BitVec 64) : (linkedBytes disp).length = 40 := by
  simp only [linkedBytes, patch32, List.length_set, rawCodeBytes_length]

/-- Outside the two linker-patched words, the linked bytes are the object bytes. -/
theorem callerStaticByte (disp : BitVec 64) (j : Nat)
    (outside : j < 16 ∨ 24 ≤ j) :
    (linkedBytes disp)[j]! = rawCodeBytes[j]! := by
  simp only [linkedBytes, patch32, List.getElem!_eq_getElem?_getD,
    List.getElem?_set, List.length_set, rawCodeBytes_length]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem objectByte (i : Nat) : rawCodeBytes[i]! = (bytes0.data.toList.map UInt8.toBitVec)[i]! := rfl

def CallerLoaded (caller short : BitVec 64) (m : Lantern.Reference.Memory) : Prop :=
  let disp := short - (caller + 0x10#64)
  ∀ j, j < 40 → m (caller + BitVec.ofNat 64 j) = (linkedBytes disp)[j]!

private def linkedWord (disp : BitVec 64) (off : Nat) : BitVec 32 :=
  let bytes := linkedBytes disp
  ((bytes[off + 3]! ++ bytes[off + 2]!) ++ bytes[off + 1]!) ++ bytes[off]!

set_option maxRecDepth 8192 in
private theorem linkedWordAuipc (disp : BitVec 64) : linkedWord disp 0x10 = auipc disp := by
  simp (config := {decide := true}) only [linkedWord, linkedBytes, patch32,
    List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

set_option maxRecDepth 8192 in
private theorem linkedWordJalr (disp : BitVec 64) : linkedWord disp 0x14 = jalr disp := by
  simp (config := {decide := true}) only [linkedWord, linkedBytes, patch32,
    List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
    rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

def displacement (caller short : Addr) : BitVec 64 :=
  short - (caller + 0x10#64)

theorem callerFetchCallWords (caller short : Addr) (s : CPU)
    (loaded : CallerLoaded caller short s.mem) :
    readValue s.mem (caller + 0x10#64) 4 = auipc (displacement caller short) ∧
    readValue s.mem (caller + 0x14#64) 4 = jalr (displacement caller short) := by
  have readWord (off : Nat) (h : off + 3 < 40) :
      readValue s.mem (caller + BitVec.ofNat 64 off) 4 =
        linkedWord (displacement caller short) off :=
    readValue_code_4 s caller 40 (fun j => (linkedBytes (displacement caller short))[j]!)
      off h loaded
  exact ⟨(readWord 0x10 (by decide)).trans (linkedWordAuipc _),
    (readWord 0x14 (by decide)).trans (linkedWordJalr _)⟩

set_option maxRecDepth 8192 in
theorem callerFetchCallFullWidth (caller short : Addr) (s : CPU)
    (loaded : CallerLoaded caller short s.mem) :
    isRVC (readValue s.mem (caller + 0x10#64) 2) = false ∧
    isRVC (readValue s.mem (caller + 0x14#64) 2) = false := by
  have readHalf (off : Nat) (h : off + 1 < 40) :
      readValue s.mem (caller + BitVec.ofNat 64 off) 2 =
        (linkedBytes (displacement caller short))[off + 1]! ++
          (linkedBytes (displacement caller short))[off]! :=
    readValue_code_2 s caller 40 (fun j => (linkedBytes (displacement caller short))[j]!)
      off h loaded
  constructor
  · rw [readHalf 0x10 (by decide)]
    simp (config := {decide := true}) only [linkedBytes, patch32,
      List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
      rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
    change Bool.not (((auipc (displacement caller short)).extractLsb' 8 8 ++
      (auipc (displacement caller short)).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    unfold auipc
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  · rw [readHalf 0x14 (by decide)]
    simp (config := {decide := true}) only [linkedBytes, patch32,
      List.getElem!_eq_getElem?_getD, List.getElem?_set, List.length_set,
      rawCodeBytes_length, Option.getD_some, Nat.reduceAdd, ↓reduceIte]
    change Bool.not (((jalr (displacement caller short)).extractLsb' 8 8 ++
      (jalr (displacement caller short)).extractLsb' 0 8).extractLsb' 0 2 == 3#2) = false
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide),
      BitVec.extractLsb'_extractLsb'_of_le (by decide)]
    unfold jalr
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide

private theorem reg_dec (w : BitVec 5) (s : SailMachine) :
    (encdec_reg_backwards w).run s = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) s := rfl

private theorem run_currentlyEnabled_pause (s : SailMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp [currentlyEnabled, hartSupports]

private theorem run_currentlyEnabled_zicfilp (s : SailMachine)
    (hp : s.regs.get? .cur_privilege = some .Machine) (hs : s.regs.get? .mseccfg = some 0) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s := by
  have hcsr : (currentlyEnabled .Ext_Zicsr).run s = .ok true s := by
    rw [currentlyEnabled.eq_def]; simp [hartSupports]
  have hlpe : (get_xLPE .Machine).run s = .ok false s := by
    rw [get_xLPE.eq_def]
    simp only [run_bind, run_readRegister s hs, run_pure]
    rfl
  rw [currentlyEnabled.eq_def]
  simp [hcsr, hlpe, run_readRegister s hp, hartSupports, run_andM]

private theorem extract_ne {w n : Nat} {x y : BitVec w}
    (hne : x.extractLsb' 0 n ≠ y.extractLsb' 0 n) : x ≠ y :=
  fun he => hne (congrArg (BitVec.extractLsb' 0 n) he)

private theorem lowField_ne {w hi n : Nat} {x : BitVec hi} {y : BitVec w}
    (total : Nat) (hn : n ≤ total) (hw : n ≤ w) {k : BitVec total}
    (hne : y.extractLsb' 0 n ≠ k.extractLsb' 0 n) :
    (x ++ y).extractLsb' 0 total ≠ k := by
  apply extract_ne (n := n)
  rw [BitVec.extractLsb'_extractLsb'_of_le (by omega),
      BitVec.extractLsb'_append_eq_of_add_le (by omega)]
  exact hne


set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decode_AUIPC (s : SailMachine) (board : ScalarBoard s) (imm : BitVec 20) :
    (ext_decode (imm ++ 0x097#12)).run s =
      .ok (.Make_instruction_U (.UTYPE (imm, .Regidx 1#5, .AUIPC))) s := by
  let w := (imm ++ 0x097#12)
  have n15 : w.extractLsb' 0 15 ≠ 0b110000000010011#15 :=
    lowField_ne 15 (n := 12) (by decide) (by decide) (by decide)
  have n20 : w.extractLsb' 0 20 ≠ 0x00033#20 :=
    lowField_ne 20 (n := 12) (by decide) (by decide) (by decide)
  have n32 : w ≠ 0x0100000f#32 := by
    apply extract_ne (n := 12)
    change (imm ++ 0x097#12).extractLsb' 0 12 ≠ _
    rw [BitVec.extractLsb'_append_eq_right]
    decide
  have h1 :
      (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        encdec_reg_backwards_matches (Sail.BitVec.extractLsb w 19 15) &&
        (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = false := by
    change (_ && (w.extractLsb' 0 15 == _)) = false
    rw [beq_eq_false_iff_ne.mpr n15, Bool.and_false]
  have h2 :
      (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        ((Sail.BitVec.extractLsb w 31 25 == 0#7) &&
          (Sail.BitVec.extractLsb w 19 0 == 0x00033#20))) = false := by
    change (_ && (_ && (w.extractLsb' 0 20 == _))) = false
    rw [beq_eq_false_iff_ne.mpr n20, Bool.and_false, Bool.and_false]
  have pause : (w == 0x0100000f#32) = false := beq_eq_false_iff_ne.mpr n32
  have hop : Sail.BitVec.extractLsb w 6 0 = 0x17#7 := by
    change (imm ++ 0x097#12).extractLsb' 0 7 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hrd : Sail.BitVec.extractLsb w 11 7 = 1#5 := by
    change (imm ++ 0x097#12).extractLsb' 7 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have himm : Sail.BitVec.extractLsb w 31 12 = imm :=
    BitVec.extractLsb'_append_eq_left
  change (encdec_backwards w).run s = _
  unfold encdec_backwards
  simp (config := {decide := true, maxSteps := 200000}) only
    [↓h1, ↓h2, ↓pause, ↓hop, ↓hrd, ↓himm,
     ↓run_bind, ↓run_pure, ↓run_andM, ↓run_andM_pure, ↓run_orM, ↓run_orM_pure, ↓run_map,
     ↓reduceIte, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
     run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s board.privilege board.security,
     encdec_uop_backwards_matches, encdec_reg_backwards_matches, encdec_uop_backwards,
     reg_dec, Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.xlen]
  rfl


set_option maxRecDepth 16384 in
set_option linter.unusedSimpArgs false in
private theorem decode_JALR (s : SailMachine) (board : ScalarBoard s) (imm : BitVec 12) :
    (ext_decode (imm ++ 0x080e7#20)).run s =
      .ok (.Make_instruction_J (.JALR (imm, .Regidx 1#5, .Regidx 1#5))) s := by
  let w := (imm ++ 0x080e7#20)
  have n15 : w.extractLsb' 0 15 ≠ 0b110000000010011#15 :=
    lowField_ne 15 (n := 12) (by decide) (by decide) (by decide)
  have n20 : w.extractLsb' 0 20 ≠ 0x00033#20 :=
    lowField_ne 20 (n := 12) (by decide) (by decide) (by decide)
  have n32 : w ≠ 0x0100000f#32 := by
    apply extract_ne (n := 20)
    change (imm ++ 0x080e7#20).extractLsb' 0 20 ≠ _
    rw [BitVec.extractLsb'_append_eq_right]
    decide
  have h1 :
      (encdec_cbop_zicbop_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        encdec_reg_backwards_matches (Sail.BitVec.extractLsb w 19 15) &&
        (Sail.BitVec.extractLsb w 14 0 == 0b110000000010011#15)) = false := by
    change (_ && (w.extractLsb' 0 15 == _)) = false
    rw [beq_eq_false_iff_ne.mpr n15, Bool.and_false]
  have h2 :
      (encdec_ntl_backwards_matches (Sail.BitVec.extractLsb w 24 20) &&
        ((Sail.BitVec.extractLsb w 31 25 == 0#7) &&
          (Sail.BitVec.extractLsb w 19 0 == 0x00033#20))) = false := by
    change (_ && (_ && (w.extractLsb' 0 20 == _))) = false
    rw [beq_eq_false_iff_ne.mpr n20, Bool.and_false, Bool.and_false]
  have pause : (w == 0x0100000f#32) = false := beq_eq_false_iff_ne.mpr n32
  have hop : Sail.BitVec.extractLsb w 6 0 = 0x67#7 := by
    change (imm ++ 0x080e7#20).extractLsb' 0 7 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hrd : Sail.BitVec.extractLsb w 11 7 = 1#5 := by
    change (imm ++ 0x080e7#20).extractLsb' 7 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have himm : Sail.BitVec.extractLsb w 31 20 = imm :=
    BitVec.extractLsb'_append_eq_left
  have hrs : Sail.BitVec.extractLsb w 19 15 = 1#5 := by
    change (imm ++ 0x080e7#20).extractLsb' 15 5 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  have hf : Sail.BitVec.extractLsb w 14 12 = 0#3 := by
    change (imm ++ 0x080e7#20).extractLsb' 12 3 = _
    rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
    decide
  change (encdec_backwards w).run s = _
  unfold encdec_backwards
  simp (config := {decide := true, maxSteps := 200000}) only
    [↓h1, ↓h2, ↓pause, ↓hop, ↓hrd, ↓himm, ↓hrs, ↓hf,
     ↓run_bind, ↓run_pure, ↓run_andM, ↓run_andM_pure, ↓run_orM, ↓run_orM_pure, ↓run_map,
     ↓reduceIte, Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and,
     run_currentlyEnabled_pause s, run_currentlyEnabled_zicfilp s board.privilege board.security,
     encdec_uop_backwards_matches, encdec_reg_backwards_matches, encdec_uop_backwards,
     reg_dec, Sail.BitVec.extractLsb, BitVec.extractLsb, Functions.xlen]
  rfl

/-- Decode both caller call words using the pinned Sail decoder. -/
theorem callWordsDecode (disp : BitVec 64) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode (auipc disp)).run m =
        .ok (.Make_instruction_U (.UTYPE (upper disp, .Regidx 1#5, .AUIPC))) m ∧
    (ext_decode (jalr disp)).run m =
        .ok (.Make_instruction_J (.JALR (lower disp, .Regidx 1#5, .Regidx 1#5))) m :=
  ⟨decode_AUIPC m board (upper disp), decode_JALR m board (lower disp)⟩

end Lantern.Proofs.RISCV64.lantern_kzg_commitment_to_versioned_hash
