import LanternModels.ARM64.lantern_get_seedImage
import LanternModels.ARM64.lantern_get_randao_mixImage
import LanternProofs.ARM64.lantern_sha256_short.Equal

/-! The linked seed caller, RANDAO helper, short SHA wrapper and scalar SHA leaf. -/
namespace Lantern.Proofs.ARM64.lantern_get_seed

open Arm64
open Lantern.Proofs.ARM64.Contract
open Lantern.Models (Preset)
open Lantern.Models.ARM64.lantern_get_seed

structure SeedEnv extends Env where
  shortOffset : Nat

instance : Coe SeedEnv Env := ⟨SeedEnv.toEnv⟩

def caller (e : SeedEnv) : BitVec 64 := e.base + BitVec.ofNat 64 e.entryOffset
def mix (e : SeedEnv) : BitVec 64 := e.base
def short (e : SeedEnv) : BitVec 64 := e.base + BitVec.ofNat 64 e.shortOffset
def cryptoOffset (e : SeedEnv) : Nat := e.textBytes - 896
def crypto (e : SeedEnv) : BitVec 64 := e.base + BitVec.ofNat 64 (cryptoOffset e)
def mixDisp (e : SeedEnv) : BitVec 64 := mix e - (caller e + 56#64)
def shortDisp (e : SeedEnv) : BitVec 64 := short e - (caller e + 80#64)
def mixImm (e : SeedEnv) : BitVec 26 := (mixDisp e).extractLsb' 2 26
def shortImm (e : SeedEnv) : BitVec 26 := (shortDisp e).extractLsb' 2 26

abbrev mixCall (e : SeedEnv) : Instr := .bl ((mixImm e).signExtend 64 <<< 2)
abbrev shortCall (e : SeedEnv) : Instr := .bl ((shortImm e).signExtend 64 <<< 2)

private def blWord (imm : BitVec 26) : BitVec 32 :=
  0x25#6 ++ imm

private theorem beq_false_of_bit {a b : BitVec 32} (i : Nat)
    (h : a.getLsbD i ≠ b.getLsbD i) : (a == b) = false := by
  cases heq : a == b
  · rfl
  · obtain rfl := beq_iff_eq.mp heq
    exact False.elim (h rfl)

theorem decodeBl (imm : BitVec 26) :
    decode (blWord imm) = some (.bl ((imm.signExtend 64) <<< 2)) := by
  let w := blWord imm
  change decode w = _
  have hPrefix (i : Nat) (hi : 26 ≤ i) : w.getLsbD i = (0x25#6).getLsbD (i - 26) := by
    simp only [w, blWord, BitVec.getLsbD_append, Nat.not_lt.mpr hi, ↓reduceIte]
  have h0 : (w == 0xd503201f#32) = false := by
    apply beq_false_of_bit 30
    rw [hPrefix 30 (by decide)]
    decide
  have h1 : ((w &&& 0xffe0001f#32) == 0xd4000001#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h2 : ((w &&& 0xffe0001f#32) == 0xd4200000#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h3 : ((w &&& 0xfffff01f#32) == 0xd503201f#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h4 : ((w &&& 0xffff0000#32) == 0#32) = false := by
    apply beq_false_of_bit 31
    rw [BitVec.getLsbD_and, hPrefix 31 (by decide)]
    decide
  have h5 : ((w &&& 0xffffffe0#32) == 0xd50b7420#32) = false := by
    apply beq_false_of_bit 30
    rw [BitVec.getLsbD_and, hPrefix 30 (by decide)]
    decide
  have h6 : ((w &&& 0x1f000000#32) == 0x10000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h7 : ((w &&& 0x1f800000#32) == 0x11000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h8 : ((w &&& 0x1f800000#32) == 0x12000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h9 : ((w &&& 0x1f800000#32) == 0x12800000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h10 : ((w &&& 0x1f800000#32) == 0x13000000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h11 : ((w &&& 0x7f800000#32) == 0x13800000#32) = false := by
    apply beq_false_of_bit 26
    rw [BitVec.getLsbD_and, hPrefix 26 (by decide)]
    decide
  have h12 : ((w &&& 0x7c000000#32) == 0x14000000#32) = true := by
    change (((0x25#6 ++ imm) &&& (0x1f#6 ++ 0#26)) == 0x14000000#32) = true
    rw [BitVec.and_append, BitVec.and_zero]
    decide
  have h13 : w.getLsbD 31 = true := hPrefix 31 (by decide)
  have h14 : w.extractLsb' 0 26 = imm := BitVec.extractLsb'_append_eq_right
  unfold decode
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.false_eq_true, Bool.false_and, ↓reduceIte]

def presetWords : Preset → Array (BitVec 32) | .mainnet => words0 | .minimal => words1

def callerLinkedWords (e : SeedEnv) (p : Preset) : List (BitVec 32) :=
  (((presetWords p).toList.set 14 (blWord (mixImm e))).set 20 (blWord (shortImm e)))

theorem callerLinkedWords_length (e : SeedEnv) (p : Preset) :
    (callerLinkedWords e p).length = 26 := by
  cases p <;> rfl

def mixWords : Preset → List (BitVec 32)
  | .mainnet => Lantern.Models.ARM64.lantern_get_randao_mix.words0.toList
  | .minimal => Lantern.Models.ARM64.lantern_get_randao_mix.words1.toList

theorem mixWords_length (p : Preset) :
    (mixWords p).length = match p with | .mainnet => 12 | .minimal => 11 := by
  cases p <;> rfl

def shortDistance (e : SeedEnv) : Nat := cryptoOffset e - e.shortOffset

def shaLinkedWords (e : SeedEnv) : List (BitVec 32) :=
  lantern_sha256_short.linkedWords (shortDistance e)

theorem shaLinkedWords_length (e : SeedEnv) : (shaLinkedWords e).length = 21 :=
  lantern_sha256_short.linkedWords_length _

def shortProg (e : SeedEnv) : Arm64.Program :=
  Arm64.Program.ofWords (short e) (shaLinkedWords e) [] Arm64.noSyscalls

def mkShaEnv (e : SeedEnv) (s : Arm64.State) : Env :=
  { state := s
    prog := shortProg e
    base := short e
    textBytes := e.textBytes - e.shortOffset
    calleeName := e.calleeName
    mkEvent := lantern_sha256_short.mkEvent
    stackBytes := 560
    entryOffset := 0 }

theorem mkShaEnv_shaOffset (e : SeedEnv) (s : Arm64.State) :
    lantern_sha256_short.shaOffset (mkShaEnv e s) = shortDistance e := by
  unfold lantern_sha256_short.shaOffset mkShaEnv shortDistance cryptoOffset
  simp; omega

abbrev linkedEvent := lantern_sha256_short.mkEvent

structure HasImage (e : SeedEnv) (p : Preset) : Prop where
  mixBeforeShort : 48 ≤ e.shortOffset
  shortBeforeSeed : e.shortOffset + 84 ≤ e.entryOffset
  seedBeforeCrypto : e.entryOffset + 104 + 896 ≤ e.textBytes
  mixSigned : (mixImm e).signExtend 64 <<< 2 = mixDisp e
  shortSigned : (shortImm e).signExtend 64 <<< 2 = shortDisp e
  event : e.mkEvent = linkedEvent
  program : e.prog = Arm64.Program.ofWords (caller e) (callerLinkedWords e p) [] Arm64.noSyscalls
  mixName : e.calleeName (mix e) = "lantern_get_randao_mix"
  shortName : e.calleeName (short e) = "lantern_sha256_short"
  cryptoName : e.calleeName (crypto e) = "crypto_sha256"
  mixLoaded : (Arm64.Program.ofWords (mix e) (mixWords p) [] Arm64.noSyscalls).CodeLoaded e.state.mem
  shortLoaded : (shortProg e).CodeLoaded e.state.mem
  cryptoLoaded : (Crypto.ARM64.Imported.program (crypto e)).CodeLoaded e.state.mem
  cryptoDecode : decode (lantern_sha256_short.linkedArr (shortDistance e))[17]! =
    some (.bl (BitVec.ofNat 64 (shortDistance e - 68)))

theorem HasImage.mixTarget {e : SeedEnv} {p : Preset} (h : HasImage e p) :
    caller e + 56#64 + ((mixImm e).signExtend 64 <<< 2) = mix e := by
  rw [h.mixSigned]
  unfold mixDisp
  bv_omega

theorem HasImage.shortTarget {e : SeedEnv} {p : Preset} (h : HasImage e p) :
    caller e + 80#64 + ((shortImm e).signExtend 64 <<< 2) = short e := by
  rw [h.shortSigned]
  unfold shortDisp
  bv_omega

theorem HasImage.cryptoDist {e : SeedEnv} {p : Preset} (h : HasImage e p) :
    e.shortOffset + shortDistance e = cryptoOffset e := by
  have := h.shortBeforeSeed
  have := h.seedBeforeCrypto
  unfold shortDistance cryptoOffset
  omega

theorem HasImage.cryptoAddress {e : SeedEnv} {p : Preset} (h : HasImage e p) (s : Arm64.State) :
    lantern_sha256_short.shaAddress (mkShaEnv e s) = crypto e := by
  unfold lantern_sha256_short.shaAddress
  rw [mkShaEnv_shaOffset]
  change e.base + BitVec.ofNat 64 e.shortOffset + BitVec.ofNat 64 (shortDistance e) = crypto e
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.cryptoDist]
  rfl

theorem HasImage.toShort {e : SeedEnv} {p : Preset} {s : Arm64.State} (h : HasImage e p)
    (loaded : (Crypto.ARM64.Imported.program (crypto e)).CodeLoaded s.mem) :
    lantern_sha256_short.fixEnv (mkShaEnv e s) := by
  unfold lantern_sha256_short.fixEnv
  rw [mkShaEnv_shaOffset, h.cryptoAddress]
  have hBefore := h.shortBeforeSeed
  have hAfter := h.seedBeforeCrypto
  exact ⟨by unfold shortDistance cryptoOffset; omega, rfl, rfl, rfl, h.cryptoName, loaded,
    h.cryptoDecode⟩

end Lantern.Proofs.ARM64.lantern_get_seed
