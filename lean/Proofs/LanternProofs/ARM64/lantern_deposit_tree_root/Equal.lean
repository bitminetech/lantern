import LanternModels.ARM64.lantern_deposit_tree_rootImage
import LanternModels.ARM64.lantern_e1_hash2Image
import LanternReference.DepositTreeRoot
import LanternReference.E1Hash2
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.CryptoCall
import Proofs.ARM64.ImportedSafeCall
import Proofs.ARM64.ImportedConfidentialCall

/-!
Formal ARM64 (`Armv8.0-A`, AAPCS64) equivalence and public-trace proof for
`lantern_deposit_tree_root` (`common` object, `mainnet` & `minimal` presets,
`docs/reference/eth1.md`, Role L0), composing `lantern_e1_hash2` with a disjoint stack output slot.
-/
namespace Lantern.Proofs.ARM64.lantern_deposit_tree_root

namespace E1Inner

set_option maxRecDepth 4096

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_e1_hash2
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.E1Hash2
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.CryptoCall

private theorem bytesAt_getElem (m : Lantern.Reference.Memory) (a n i : Nat) (hi : i < n) :
    (bytesAt m a n)[i]'(by rw [bytesAt_size]; exact hi) = byteAt m (a + i) := by
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (a + i)
  simp

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 9000

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

/-- The modeled span ends after SHA-256 and contains a direct forward BL to it. -/
def Linkable (textBytes : Nat) : Prop :=
  992 ≤ textBytes ∧ (textBytes - 980) % 4 = 0 ∧ textBytes - 980 < 2 ^ 27

def shaEntry (e : Contract.Env) : BitVec 64 :=
  e.base + BitVec.ofNat 64 (e.textBytes - 896)

def immediate (textBytes : Nat) : BitVec 26 :=
  BitVec.ofNat 26 ((textBytes - 980) / 4)

private def blWord (imm : BitVec 26) : BitVec 32 := 0x25#6 ++ imm

private theorem beq_false_of_bit {a b : BitVec 32} (i : Nat)
    (h : a.getLsbD i ≠ b.getLsbD i) : (a == b) = false := by
  cases heq : a == b
  · rfl
  · obtain rfl := beq_iff_eq.mp heq
    exact False.elim (h rfl)

private theorem decodeBl (imm : BitVec 26) :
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

private theorem immediateBytes (textBytes : Nat) (h : Linkable textBytes) :
    ((immediate textBytes).signExtend 64) <<< 2 = BitVec.ofNat 64 (textBytes - 980) := by
  have hpos : (textBytes - 980) / 4 < 2 ^ 25 := by have := h.2.2; omega
  have hnat : (immediate textBytes).toNat = (textBytes - 980) / 4 := by
    exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (immediate textBytes).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, hnat]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le (by decide), hnat,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  have hmod := h.2.1
  have hm : (textBytes - 980) / 4 * 2 ^ 2 = textBytes - 980 := by omega
  rw [hm]

private theorem blTarget (e : Contract.Env) (h : Linkable e.textBytes) :
    e.base + 84#64 + ((immediate e.textBytes).signExtend 64 <<< 2) = shaEntry e := by
  rw [immediateBytes _ h, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hl := h.1
  unfold shaEntry
  have heq : 84 + (e.textBytes - 980) = e.textBytes - 896 := by omega
  rw [heq]

def linkedWords (imm : BitVec 26) : List (BitVec 32) :=
  [words0[0]!, words0[1]!, words0[2]!, words0[3]!, words0[4]!,
   words0[5]!, words0[6]!, words0[7]!, words0[8]!, words0[9]!,
   words0[10]!, words0[11]!, words0[12]!, words0[13]!, words0[14]!,
   words0[15]!, words0[16]!, words0[17]!, words0[18]!, words0[19]!,
   words0[20]!, blWord imm, words0[22]!, words0[23]!]

def linkedArr (imm : BitVec 26) : Array (BitVec 32) := (linkedWords imm).toArray

theorem linkedWords_length (imm : BitVec 26) : (linkedWords imm).length = 24 := rfl
theorem linkedArr_size (imm : BitVec 26) : (linkedArr imm).size = 24 := rfl

def fixEnv (e : Contract.Env) : Prop :=
  Linkable e.textBytes ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls ∧
  let shaBase := shaEntry e
  e.calleeName shaBase = "crypto_sha256" ∧
  (Crypto.ARM64.Imported.program shaBase).CodeLoaded e.state.mem

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Decoded Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff90#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset .sp 0x10#64)
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x18#12 false
private def i4 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x58#16 0
private def i5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 11#5) 0x18#16 0
private def i6 : Arm64.Instr := .stp .W64 (.gpr 10#5) (.gpr 11#5) (.Offset (.gpr 9#5) 0#64)
private def i7 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x40#16 0
private def i8 : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 9#5) 0x10#64)
private def i9 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x30#12 false
private def i10 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 0#5) 0#64)
private def i11 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)
private def i12 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 0#5) 0x10#64)
private def i13 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0x10#64)
private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x50#12 false
private def i15 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 0#64)
private def i16 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0#64)
private def i17 : Arm64.Instr := .ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 1#5) 0x10#64)
private def i18 : Arm64.Instr := .stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr 9#5) 0x10#64)
private def i19 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x18#12 false
private def i20 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset .sp 0x10#64)
private def i21 (e : Contract.Env) : Arm64.Instr := .bl ((immediate e.textBytes).signExtend 64 <<< 2)
private def i22 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x70#64)
private def i23 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 (imm : BitVec 26) : decode ((linkedArr imm)[0]'(by rw [linkedArr_size]; omega)) = some i0 := by
  change decode words0[0]! = _
  decide
private theorem dec1 (imm : BitVec 26) : decode ((linkedArr imm)[1]'(by rw [linkedArr_size]; omega)) = some i1 := by
  change decode words0[1]! = _
  decide
private theorem dec2 (imm : BitVec 26) : decode ((linkedArr imm)[2]'(by rw [linkedArr_size]; omega)) = some i2 := by
  change decode words0[2]! = _
  decide
private theorem dec3 (imm : BitVec 26) : decode ((linkedArr imm)[3]'(by rw [linkedArr_size]; omega)) = some i3 := by
  change decode words0[3]! = _
  decide
private theorem dec4 (imm : BitVec 26) : decode ((linkedArr imm)[4]'(by rw [linkedArr_size]; omega)) = some i4 := by
  change decode words0[4]! = _
  decide
private theorem dec5 (imm : BitVec 26) : decode ((linkedArr imm)[5]'(by rw [linkedArr_size]; omega)) = some i5 := by
  change decode words0[5]! = _
  decide
private theorem dec6 (imm : BitVec 26) : decode ((linkedArr imm)[6]'(by rw [linkedArr_size]; omega)) = some i6 := by
  change decode words0[6]! = _
  decide
private theorem dec7 (imm : BitVec 26) : decode ((linkedArr imm)[7]'(by rw [linkedArr_size]; omega)) = some i7 := by
  change decode words0[7]! = _
  decide
private theorem dec8 (imm : BitVec 26) : decode ((linkedArr imm)[8]'(by rw [linkedArr_size]; omega)) = some i8 := by
  change decode words0[8]! = _
  decide
private theorem dec9 (imm : BitVec 26) : decode ((linkedArr imm)[9]'(by rw [linkedArr_size]; omega)) = some i9 := by
  change decode words0[9]! = _
  decide
private theorem dec10 (imm : BitVec 26) : decode ((linkedArr imm)[10]'(by rw [linkedArr_size]; omega)) = some i10 := by
  change decode words0[10]! = _
  decide
private theorem dec11 (imm : BitVec 26) : decode ((linkedArr imm)[11]'(by rw [linkedArr_size]; omega)) = some i11 := by
  change decode words0[11]! = _
  decide
private theorem dec12 (imm : BitVec 26) : decode ((linkedArr imm)[12]'(by rw [linkedArr_size]; omega)) = some i12 := by
  change decode words0[12]! = _
  decide
private theorem dec13 (imm : BitVec 26) : decode ((linkedArr imm)[13]'(by rw [linkedArr_size]; omega)) = some i13 := by
  change decode words0[13]! = _
  decide
private theorem dec14 (imm : BitVec 26) : decode ((linkedArr imm)[14]'(by rw [linkedArr_size]; omega)) = some i14 := by
  change decode words0[14]! = _
  decide
private theorem dec15 (imm : BitVec 26) : decode ((linkedArr imm)[15]'(by rw [linkedArr_size]; omega)) = some i15 := by
  change decode words0[15]! = _
  decide
private theorem dec16 (imm : BitVec 26) : decode ((linkedArr imm)[16]'(by rw [linkedArr_size]; omega)) = some i16 := by
  change decode words0[16]! = _
  decide
private theorem dec17 (imm : BitVec 26) : decode ((linkedArr imm)[17]'(by rw [linkedArr_size]; omega)) = some i17 := by
  change decode words0[17]! = _
  decide
private theorem dec18 (imm : BitVec 26) : decode ((linkedArr imm)[18]'(by rw [linkedArr_size]; omega)) = some i18 := by
  change decode words0[18]! = _
  decide
private theorem dec19 (imm : BitVec 26) : decode ((linkedArr imm)[19]'(by rw [linkedArr_size]; omega)) = some i19 := by
  change decode words0[19]! = _
  decide
private theorem dec20 (imm : BitVec 26) : decode ((linkedArr imm)[20]'(by rw [linkedArr_size]; omega)) = some i20 := by
  change decode words0[20]! = _
  decide
private theorem dec21 (e : Contract.Env) : decode ((linkedArr (immediate e.textBytes))[21]'(by rw [linkedArr_size]; omega)) = some (i21 e) :=
  decodeBl _
private theorem dec22 (imm : BitVec 26) : decode ((linkedArr imm)[22]'(by rw [linkedArr_size]; omega)) = some i22 := by
  change decode words0[22]! = _
  decide
private theorem dec23 (imm : BitVec 26) : decode ((linkedArr imm)[23]'(by rw [linkedArr_size]; omega)) = some i23 := by
  change decode words0[23]! = _
  decide

private theorem linkedArr_toList (imm : BitVec 26) : (linkedArr imm).toList = linkedWords imm := rfl

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32)) (m : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded m ↔
      (Arm64.Program.ofWords base words).CodeLoaded m := by
  simp only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem fetch_linked (imm : BitVec 26) (base : BitVec 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base (linkedWords imm) [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 24) (inst : Arm64.Instr)
    (hdec : decode ((linkedArr imm)[k.val]'(by rw [linkedArr_size]; omega)) = some inst) :
    (Arm64.Program.ofWords base (linkedWords imm) [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k.val)) =
      some inst := by
  have hcl' : (Arm64.Program.ofWords base (linkedArr imm).toList).CodeLoaded mem := by
    rw [linkedArr_toList]; exact (codeLoaded_ofWords_noSyscalls base (linkedWords imm) mem).mp hcl
  have hf := fetch_word_at base (linkedArr imm) mem hcl' k
  rw [linkedArr_toList] at hf
  exact hf.trans hdec

/-! ## Arithmetic, Stack & Memory Preservation Helpers -/

private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) :
    (s.setPC pc).readReg64 r = s.readReg64 r := rfl

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) :
    s.advancePC.readReg64 r = s.readReg64 r := rfl

private theorem readReg64_writeReg64_sp (s : Arm64.State) (r : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl

private theorem readReg64_setMem (s : Arm64.State) (m : Arm64.Memory) (r : Arm64.Reg) :
    (s.setMem m).readReg64 r = s.readReg64 r := rfl

private theorem bv_sub_toNat {a : BitVec 64} {k : Nat} (hk : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha := a.isLt
  have hk64 : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]
  have h1 : 2 ^ 64 - k + a.toNat = 2 ^ 64 + (a.toNat - k) := by omega
  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem bv_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

private theorem addr_add_nat_eq (a : Nat) (k : Nat) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp [addr, BitVec.toNat_add, Nat.mod_add_mod]

private theorem stack_of_sub_range (e : Contract.Env) (hbound : e.stackBytes = 528)
    (p : BitVec 64)
    (hlo : e.state.sp.toNat - 528 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat) :
    stack e p := by
  refine ⟨?_, hhi⟩
  rw [hbound]; exact hlo

private theorem shaBase_image (e : Contract.Env) (htext : Linkable e.textBytes)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) (p : BitVec 64)
    (hp : (Crypto.ARM64.Imported.callerImage (shaEntry e)).Contains p) :
    image e p := by
  have hs : (shaEntry e).toNat = e.base.toNat + (e.textBytes - 896) := by
    unfold shaEntry
    rw [bv_add_toNat (by omega)]
  have h1 := hp.1
  have h2 := hp.2
  dsimp only [Crypto.ARM64.Imported.callerImage] at h1 h2
  rw [hs] at h1 h2
  exact ⟨by omega, by have := htext.1; omega⟩

private theorem codeLoaded_of_mem_eq {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hcl : prog.CodeLoaded m1)
    (heq : ∀ i, i < prog.code.length →
      m2.cells (prog.base + BitVec.ofNat 64 i) = m1.cells (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hcl ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hcl
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have hc := heq i hi
  have h8 : m2.read8 (prog.base + BitVec.ofNat 64 i) = m1.read8 (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.read8, hc]
  have hp : m2.perm (prog.base + BitVec.ofNat 64 i) = m1.perm (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.perm, hc]
  have hl : m2.isLazyFree (prog.base + BitVec.ofNat 64 i) = m1.isLazyFree (prog.base + BitVec.ofNat 64 i) := by
    simp [Arm64.Memory.isLazyFree, hc]
  rw [h8, hp, hl]
  exact hbytes i hi

private theorem callerLoaded_of_stack_preserved (e : Contract.Env) (m : Arm64.Memory)
    (htext : Linkable e.textBytes) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 528) (_hroom : 528 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 112) 112 p → m.cells p = e.state.mem.cells p) :
    e.prog.CodeLoaded m := by
  rw [hbaseEq]
  apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
  intro i hi
  have hlen : (Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls).code.length = 96 := by
    change (Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes))).code.length = 96
    rw [ofWords_code_length, linkedWords_length]
  have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [bv_add_toNat (by have := htext.1; rw [hlen] at hi; omega)]
  have himg : image e (e.base + BitVec.ofNat 64 i) := by
    refine ⟨by rw [hp]; omega, by rw [hp]; have := htext.1; rw [hlen] at hi; omega⟩
  have hnotStk : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_w : (Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls).base = e.base := rfl
  rw [hbase_w]
  apply hcells
  intro hsub
  exact hnotStk (stack_of_sub_range e hsb _ (by have := hsub.1; omega) (by have := hsub.2; omega))

private theorem shaLoaded_of_stack_preserved (e : Contract.Env) (m : Arm64.Memory)
    (htext : Linkable e.textBytes) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hcl0 : (Crypto.ARM64.Imported.program (shaEntry e)).CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 528) (_hroom : 528 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 112) 112 p → m.cells p = e.state.mem.cells p) :
    (Crypto.ARM64.Imported.program (shaEntry e)).CodeLoaded m := by
  apply codeLoaded_of_mem_eq hcl0
  intro i hi
  have hlen : (Crypto.ARM64.Imported.program (shaEntry e)).code.length = 896 :=
    Crypto.ARM64.Imported.program_code_length _
  have hsNat : (shaEntry e).toNat = e.base.toNat + (e.textBytes - 896) := by
    unfold shaEntry
    rw [bv_add_toNat (by omega)]
  have hvalid : (Crypto.ARM64.Imported.callerImage (shaEntry e)).Valid := by
    show (shaEntry e).toNat + 896 ≤ 2 ^ 64
    rw [hsNat]; have := htext.1; omega
  have hc : (Crypto.ARM64.Imported.callerImage (shaEntry e)).Contains ((shaEntry e) + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ hvalid i (by rw [hlen] at hi; exact hi)
  have himg := shaBase_image e htext hplaced _ hc
  have hnotStk : ¬stack e ((shaEntry e) + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_s : (Crypto.ARM64.Imported.program (shaEntry e)).base = shaEntry e := rfl
  rw [hbase_s]
  apply hcells
  intro hsub
  exact hnotStk (stack_of_sub_range e hsb _ (by have := hsub.1; omega) (by have := hsub.2; omega))

private theorem write8_cells_ne (m : Arm64.Memory) {a p : BitVec 64} (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Arm64.Memory.write8, h]

private theorem cells_write64_outside (m : Arm64.Memory) (a v p : BitVec 64)
    (hne : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  simp only [Arm64.Memory.write64]
  rw [write8_cells_ne _ _ (hne 7 (by omega)),
    write8_cells_ne _ _ (hne 6 (by omega)),
    write8_cells_ne _ _ (hne 5 (by omega)),
    write8_cells_ne _ _ (hne 4 (by omega)),
    write8_cells_ne _ _ (hne 3 (by omega)),
    write8_cells_ne _ _ (hne 2 (by omega)),
    write8_cells_ne _ _ (hne 1 (by omega)),
    write8_cells_ne _ _ (hne 0 (by omega))]

private theorem read64_of_cells_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (heq : ∀ j < 8, m1.cells (a + BitVec.ofNat 64 j) = m2.cells (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  have h8 : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j) := fun j hj => by
    simp only [Arm64.Memory.read8, heq j hj]
  simp only [Arm64.Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, h8 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, h8 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, h8 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, h8 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, h8 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, h8 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, h8 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, h8 7 (by omega)]

private theorem getLsbD_append8_lo {w : Nat} (hi : BitVec w) (lo : BitVec 8) (i : Nat) (h : i < 8) :
    (hi ++ lo).getLsbD i = lo.getLsbD i := by
  simp [BitVec.getLsbD_append, h]

private theorem getLsbD_append8_hi {w : Nat} (hi : BitVec w) (lo : BitVec 8) (i : Nat) (h : 8 ≤ i) :
    (hi ++ lo).getLsbD i = hi.getLsbD (i - 8) := by
  have hnot : ¬(i < 8) := by omega
  simp [BitVec.getLsbD_append, hnot]

private theorem read8_write64_read64 (mDst mSrc : Arm64.Memory) (dst src : Nat)
    (hDst : Fits dst 8) (hSrc : Fits src 8) (j : Nat) (hj : j < 8) :
    (mDst.write64 (addr dst) (mSrc.read64 (addr src))).read8 (addr (dst + j)) =
      mSrc.read8 (addr (src + j)) := by
  rw [read8_write64_byte mDst dst hDst (mSrc.read64 (addr src)) j hj]
  have ha : ∀ k < 8, addr src + BitVec.ofNat 64 k = addr (src + k) := fun k hk =>
    addr_add_nat src k (by unfold Fits at hSrc; omega)
  simp only [Arm64.Memory.read64]
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega)]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (
    apply BitVec.eq_of_getElem_eq; intro k hk
    rw [BitVec.getElem_extractLsb']
    repeat first
      | rw [getLsbD_append8_lo _ _ _ (by omega)]
      | rw [getLsbD_append8_hi _ _ _ (by omega)]
    rw [BitVec.getLsbD_eq_getElem (by omega)]
    congr 1; omega)

private theorem cells_write64_not_within_112 (m1 m0 : Arm64.Memory) (sp0 v : BitVec 64)
    (off : Nat) (hoff : off + 8 ≤ 112) (hroom : 528 ≤ sp0.toNat)
    (hm : ∀ p, ¬Within (sp0.toNat - 112) 112 p → m1.cells p = m0.cells p) :
    ∀ p, ¬Within (sp0.toNat - 112) 112 p →
      (m1.write64 (sp0 - 112#64 + BitVec.ofNat 64 off) v).cells p = m0.cells p := by
  intro p hp
  have h112 : (sp0 - 112#64).toNat = sp0.toNat - 112 := bv_sub_toNat (by omega)
  have hoff_nat : (sp0 - 112#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 112 + off := by
    rw [bv_add_toNat (by rw [h112]; omega), h112]
  rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
    rw [heq]; unfold Within
    rw [bv_add_toNat (by rw [hoff_nat]; omega), hoff_nat]
    exact ⟨by omega, by omega⟩))]
  exact hm p hp

private theorem read64_write64_disj_112 (m : Arm64.Memory) (sp0 v : BitVec 64)
    (off1 off2 : Nat) (h1 : off1 + 8 ≤ 112) (h2 : off2 + 8 ≤ 112)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (hroom : 528 ≤ sp0.toNat) :
    (m.write64 (sp0 - 112#64 + BitVec.ofNat 64 off2) v).read64 (sp0 - 112#64 + BitVec.ofNat 64 off1) =
      m.read64 (sp0 - 112#64 + BitVec.ofNat 64 off1) := by
  have h112 : (sp0 - 112#64).toNat = sp0.toNat - 112 := bv_sub_toNat (by omega)
  have ho1 : (sp0 - 112#64 + BitVec.ofNat 64 off1).toNat = sp0.toNat - 112 + off1 := by
    rw [bv_add_toNat (by rw [h112]; omega), h112]
  have ho2 : (sp0 - 112#64 + BitVec.ofNat 64 off2).toNat = sp0.toNat - 112 + off2 := by
    rw [bv_add_toNat (by rw [h112]; omega), h112]
  apply read64_of_cells_eq; intro j hj
  apply cells_write64_outside; intro k hk heq
  have ht := congrArg BitVec.toNat heq
  rw [bv_add_toNat (by rw [ho1]; omega), ho1, bv_add_toNat (by rw [ho2]; omega), ho2] at ht
  omega

private theorem canRead1_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : m2.perm a = m1.perm a) (hl : m1.isLazyFree a = false → m2.isLazyFree a = false)
    (h : m1.canRead a 1 = true) :
    m2.canRead a 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_true, Bool.and_eq_true, Bool.not_eq_true', hp] at h ⊢
  exact ⟨h.1, hl h.2⟩

private theorem canWrite1_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : m2.perm a = m1.perm a) (h : m1.canWrite a 1 = true) :
    m2.canWrite a 1 = true := by
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hp] using h

private theorem stack_of_sp1_off (e : Contract.Env) (hsb : e.stackBytes = 528)
    (hroom : 528 ≤ e.state.sp.toNat) (off j : Nat) (hoff : off + j < 112) :
    stack e (e.state.sp - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have h112 : (e.state.sp - 112#64).toNat = e.state.sp.toNat - 112 := bv_sub_toNat (by omega)
  have hoff_nat : (e.state.sp - 112#64 + BitVec.ofNat 64 off).toNat = e.state.sp.toNat - 112 + off := by
    rw [bv_add_toNat (by rw [h112]; omega), h112]
  have htot : (e.state.sp - 112#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
      e.state.sp.toNat - 112 + off + j := by
    rw [bv_add_toNat (by rw [hoff_nat]; omega), hoff_nat]
  refine ⟨?_, by rw [htot]; omega⟩
  rw [hsb, htot]; omega

private theorem pc_advancePC (s : Arm64.State) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem sp_advancePC (s : Arm64.State) : s.advancePC.sp = s.sp := rfl
private theorem pc_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).pc = s.pc := rfl
private theorem pc_setMem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).pc = s.pc := rfl
private theorem mem_advancePC (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem mem_setPC (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
private theorem mem_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).mem = m := rfl
private theorem mem_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := rfl
private theorem sub_sub_self_112 (sp0 : BitVec 64) : sp0 - (sp0 - 112#64) = 112#64 := by bv_omega

private theorem exec_addSub_add_noflags (rd rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_movz_64 (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_stp_sp_pre_x64 (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 (.gpr rt1) (.gpr rt2) (.PreIndex .sp imm)) s =
      (((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 (.gpr rt1))).write64
        (s.sp + imm + 8#64) (s.readReg64 (.gpr rt2)))).writeReg64 .sp (s.sp + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp imm) = (s.sp + imm, some (.sp, s.sp + imm)) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stp_gpr_x64 (rn rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hcw1 : s.mem.canWrite (s.readReg64 (.gpr rn) + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.readReg64 (.gpr rn) + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) imm)) s =
      ((s.setMem ((s.mem.write64 (s.readReg64 (.gpr rn) + imm) (s.readReg64 (.gpr rt1))).write64
        (s.readReg64 (.gpr rn) + imm + 8#64) (s.readReg64 (.gpr rt2)))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) imm) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) imm) = (s.readReg64 (.gpr rn) + imm, none) := rfl
  have hcw : (s.mem.canWrite (s.readReg64 (.gpr rn) + imm) 8 && s.mem.canWrite (s.readReg64 (.gpr rn) + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_ldp_gpr_x64 (rn rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hcr1 : s.mem.canRead (s.readReg64 (.gpr rn) + imm) 8 = true)
    (hcr2 : s.mem.canRead (s.readReg64 (.gpr rn) + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.Offset (.gpr rn) imm)) s =
      (((s.writeReg64 (.gpr rt1) (s.mem.read64 (s.readReg64 (.gpr rn) + imm))).writeReg64
        (.gpr rt2) (s.mem.read64 (s.readReg64 (.gpr rn) + imm + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) imm) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) imm) = (s.readReg64 (.gpr rn) + imm, none) := rfl
  have hcr : (s.mem.canRead (s.readReg64 (.gpr rn) + imm) 8 && s.mem.canRead (s.readReg64 (.gpr rn) + imm + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem exec_str_sp_x64 (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw : s.mem.canWrite (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.str .X64 (.gpr rt) (.Offset .sp off)) s =
      (s.setMem (s.mem.write64 (s.sp + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_str_gpr_x64 (rn rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_ldr_sp_x64 (rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr : s.mem.canRead (s.sp + off) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldr .W64 .X64 false (.gpr rt) (.Offset .sp off)) s =
      (s.writeReg64 (.gpr rt) (s.mem.read64 (s.sp + off))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp off) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp off) = (s.sp + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem exec_ldp_sp_post_x64 (rt1 rt2 : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false (.gpr rt1) (.gpr rt2) (.PostIndex .sp imm)) s =
      ((((s.writeReg64 .sp (s.sp + imm)).writeReg64 (.gpr rt1) (s.mem.read64 s.sp)).writeReg64
        (.gpr rt2) (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp imm) = (s.sp, some (.sp, s.sp + imm)) := rfl
  have hcr : (s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem mem_loaded_rx_of_cells (m : Arm64.Memory) (a : BitVec 64) (b : BitVec 8)
    (h : m.cells a = some (some Arm64.Perm.rx, b)) :
    m.read8 a = b ∧ m.perm a = some Arm64.Perm.rx ∧ m.isLazyFree a = false := by
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (sym1 sym2 : List (String × BitVec 64)) (svc1 svc2 : Arm64.State → Arm64.State)
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1 sym1 svc1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2 sym2 svc2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem addr_sub_outside {p a : BitVec 64} {len : Nat}
    (ha : a.toNat + len ≤ 2 ^ 64) (hnot : ¬Within a.toNat len p) :
    len ≤ (p - a).toNat := by
  by_contra hlt
  have hlt' : (p - a).toNat < len := by omega
  rcases (by omega : a.toNat ≤ p.toNat ∨ p.toNat < a.toNat) with hle | hlt2
  · rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; exact hle)] at hlt'
    exact hnot ⟨hle, by omega⟩
  · have hsub2 : (p - a).toNat = 2 ^ 64 - a.toNat + p.toNat := by
      rw [BitVec.toNat_sub]; omega
    omega

/-! ## Bridging `runWordsObserved` and `DWalk` -/

private def toModelAccess (a : Crypto.ARM64.Imported.DataAccess) : Lantern.Models.ARM64.DataAccess :=
  ⟨a.write, a.address, a.bytes⟩

private theorem dataAccesses_map_eq (inst : Arm64.Instr) (s : Arm64.State)
    (hperm : Crypto.ARM64.Imported.permittedInstruction inst = true) :
    (Crypto.ARM64.Imported.dataAccesses inst s).map toModelAccess =
      Lantern.Models.ARM64.dataAccesses inst s := by
  cases inst with
  | ldp w signed _ _ _ =>
    cases signed <;> cases w <;> simp [Crypto.ARM64.Imported.dataAccesses, Lantern.Models.ARM64.dataAccesses,
      toModelAccess, Arm64.MemWidth.bytes]
  | stp w _ _ _ =>
    cases w <;> simp [Crypto.ARM64.Imported.dataAccesses, Lantern.Models.ARM64.dataAccesses,
      toModelAccess, Arm64.MemWidth.bytes]
  | ldpSimd _ _ _ _ | stpSimd _ _ _ _ =>
    simp [Crypto.ARM64.Imported.permittedInstruction] at hperm
  | _ => simp [Crypto.ARM64.Imported.dataAccesses, Lantern.Models.ARM64.dataAccesses, toModelAccess]

private def obsToEvent (o : Crypto.ARM64.Imported.InstructionObservation) : Event :=
  { pc := o.pc
    low := o.sp
    accesses := o.accesses.map toModelAccess
    target := none }

private theorem mkEvent_of_permitted (inst : Arm64.Instr) (s : Arm64.State)
    (hperm : Crypto.ARM64.Imported.permittedInstruction inst = true) :
    mkEvent inst s = obsToEvent (Crypto.ARM64.Imported.instructionObservation inst s) := by
  have ht : (match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none) = none := by
    cases inst <;> simp_all [Crypto.ARM64.Imported.permittedInstruction]
  simp only [mkEvent, obsToEvent, Crypto.ARM64.Imported.instructionObservation, ht, dataAccesses_map_eq inst s hperm]

private theorem dwalk_of_runWordsObserved (base : BitVec 64)
    (before : List (BitVec 32)) (returnWord : BitVec 32) (returnReg : Arm64.Reg)
    (s out : Arm64.State) (obs : List Crypto.ARM64.Imported.InstructionObservation)
    (decodedReturn : Arm64.decode returnWord = some (.ret returnReg))
    (noReturns : Crypto.ARM64.Imported.NoReturns before)
    (permitted : Crypto.ARM64.Imported.PermittedWords (before ++ [returnWord]))
    (loaded : (Crypto.ARM64.Imported.program base).CodeLoaded s.mem)
    (observed : Crypto.ARM64.Imported.runWordsObserved (before ++ [returnWord]) s = some (out, obs))
    (path : Crypto.ARM64.Imported.StaticPath base (before ++ [returnWord]) s)
    (running : out.status = .Running) :
    DWalk (Crypto.ARM64.Imported.program base) mkEvent 0 s out (obs.map obsToEvent) := by
  induction before generalizing s obs with
  | nil =>
    simp only [List.nil_append, Crypto.ARM64.Imported.runWordsObserved, decodedReturn,
      Bind.bind, Option.bind, pure, Pure.pure, Option.some.injEq, Prod.mk.injEq] at observed
    obtain ⟨outEq, obsEq⟩ := observed
    have parts : (Crypto.ARM64.Imported.program base).fetch s.pc = some (.ret returnReg) ∧ True := by
      simpa only [List.nil_append, Crypto.ARM64.Imported.StaticPath, decodedReturn] using path
    have allowed := permitted returnWord (by simp) (.ret returnReg) decodedReturn
    have afterRunning : (Arm64.execInstWithSvc Arm64.noSyscalls (.ret returnReg) s).status = .Running := by
      rw [outEq]; exact running
    have beforeRunning := Crypto.ARM64.Imported.permitted_running_before (.ret returnReg) allowed s afterRunning
    have hfetched := Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded parts.1
    have heval := Crypto.ARM64.Imported.evalInst_permitted base (.ret returnReg) allowed
    have hw := DWalk.last (prog := Crypto.ARM64.Imported.program base) (mkEv := mkEvent)
      beforeRunning hfetched rfl (by rw [heval]; exact afterRunning)
    rw [← obsEq, List.map_singleton, ← mkEvent_of_permitted (.ret returnReg) s allowed]
    simpa [heval, outEq] using hw
  | cons word rest ih =>
    cases decoded : Arm64.decode word with
    | none => simp [Crypto.ARM64.Imported.runWordsObserved, decoded] at observed
    | some instruction =>
      change Crypto.ARM64.Imported.runWordsObserved (word :: (rest ++ [returnWord])) s = some (out, obs) at observed
      simp only [Crypto.ARM64.Imported.runWordsObserved, decoded, Bind.bind, Option.bind,
        pure, Pure.pure] at observed
      cases hrest : Crypto.ARM64.Imported.runWordsObserved (rest ++ [returnWord])
          (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) with
      | none => simp [hrest] at observed
      | some res =>
        rcases res with ⟨out', tailObs⟩
        simp only [hrest, Option.some.injEq, Prod.mk.injEq] at observed
        obtain ⟨rfl, rfl⟩ := observed
        have parts : (Crypto.ARM64.Imported.program base).fetch s.pc = some instruction ∧
            Crypto.ARM64.Imported.StaticPath base (rest ++ [returnWord])
              (Arm64.execInstWithSvc Arm64.noSyscalls instruction s) := by
          simpa only [List.cons_append, Crypto.ARM64.Imported.StaticPath, decoded] using path
        have allowed := permitted word (by simp) instruction decoded
        have nextPermitted : Crypto.ARM64.Imported.PermittedWords (rest ++ [returnWord]) := permitted.tail
        have executed := Crypto.ARM64.Imported.paired_observed_raw _ _ _ _ hrest
        have nextRunning := Crypto.ARM64.Imported.runWords_running_before _ _ out' nextPermitted executed running
        have beforeRunning := Crypto.ARM64.Imported.permitted_running_before instruction allowed s nextRunning
        have notReturn : ∀ r, instruction ≠ .ret r := fun r eq =>
          noReturns word (by simp) r (by rw [decoded, eq])
        have hnr : Lantern.Models.ARM64.isReturn instruction = false := by
          cases instruction <;> simp_all [Lantern.Models.ARM64.isReturn]
        have hnc : Lantern.Models.ARM64.isCall instruction = false := permitted_not_call allowed
        have hdepth : depthAfter instruction 0 = 0 := depthAfter_flat 0 hnr hnc
        have hinner : ¬(Lantern.Models.ARM64.isReturn instruction = true ∧ 0 = 0) := by simp [hnr]
        have hfetched := Crypto.ARM64.Imported.loaded_fetch_of_fetch loaded parts.1
        have heval := Crypto.ARM64.Imported.evalInst_permitted base instruction allowed
        have ihWalk := ih _ _ noReturns.tail nextPermitted
          (Crypto.ARM64.Imported.permitted_codeLoaded instruction allowed s loaded) hrest parts.2
        have hstep : DWalk (Crypto.ARM64.Imported.program base) mkEvent 0 s out'
            (mkEvent instruction s :: tailObs.map obsToEvent) :=
          .step beforeRunning hfetched hinner (by rw [heval, hdepth]; exact ihWalk)
        rw [List.map_cons, ← mkEvent_of_permitted instruction s allowed]
        exact hstep

private theorem spAligned_of_mod16 {s : Arm64.State} (h : s.sp.toNat % 16 = 0) :
    s.spAligned = true := by
  unfold Arm64.State.spAligned
  apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
  change (s.sp.toNat &&& 15) = 0
  rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact h

private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  exact bytesAt_getElem m a n k hk

private theorem bv_sub_112_add (sp0 : BitVec 64) (off : Nat) (hoff : off ≤ 112) :
    sp0 - 112#64 + BitVec.ofNat 64 off = sp0 - BitVec.ofNat 64 (112 - off) := by
  apply BitVec.eq_of_toNat_eq
  bv_omega

private theorem bv_sub112_add112 (sp0 : BitVec 64) : sp0 - 112#64 + 112#64 = sp0 := by bv_omega

private structure PreState (e : Contract.Env) (sp0 : BitVec 64) (a : Args)
    (m : Lantern.Reference.Memory) (s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = e.base + 84#64
  sp : s.sp = sp0 - 112#64
  x0 : s.readReg64 .x0 = sp0 - 88#64
  x1 : s.readReg64 .x1 = addr a.out
  x29 : s.readReg64 (.gpr 29#5) = sp0 - 112#64
  x30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s.mem.cells p = e.state.mem.cells p
  s0 : s.mem.read64 (sp0 - 112#64) = e.state.readReg64 (.gpr 29#5)
  s1 : s.mem.read64 (sp0 - 104#64) = e.state.readReg64 (.gpr 30#5)
  hdrSz : s.mem.read64 (sp0 - 88#64) = 88#64
  hdrOff : s.mem.read64 (sp0 - 80#64) = 24#64
  hdrCnt : s.mem.read64 (sp0 - 72#64) = 64#64
  copiedLeft : ∀ j, j < 32 → s.mem.read8 (sp0 - 64#64 + BitVec.ofNat 64 j) = m (addr (a.left + j))
  copiedRight : ∀ j, j < 32 → s.mem.read8 (sp0 - 32#64 + BitVec.ofNat 64 j) = m (addr (a.right + j))

private def preEvents (e : Contract.Env) (sp0 : BitVec 64) (a : Args) : List Event :=
  let sp1 := sp0 - 112#64
  [ { pc := e.base, low := sp0, accesses := [⟨true, sp1, 8⟩, ⟨true, sp1 + 8#64, 8⟩], target := none },
    { pc := e.base + 4#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 8#64, low := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
    { pc := e.base + 12#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 16#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 20#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 24#64, low := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩, ⟨true, sp1 + 32#64, 8⟩], target := none },
    { pc := e.base + 28#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 32#64, low := sp1, accesses := [⟨true, sp1 + 40#64, 8⟩], target := none },
    { pc := e.base + 36#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 40#64, low := sp1, accesses := [⟨false, addr a.left, 8⟩, ⟨false, addr a.left + 8#64, 8⟩], target := none },
    { pc := e.base + 44#64, low := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩, ⟨true, sp1 + 56#64, 8⟩], target := none },
    { pc := e.base + 48#64, low := sp1, accesses := [⟨false, addr a.left + 16#64, 8⟩, ⟨false, addr a.left + 24#64, 8⟩], target := none },
    { pc := e.base + 52#64, low := sp1, accesses := [⟨true, sp1 + 64#64, 8⟩, ⟨true, sp1 + 72#64, 8⟩], target := none },
    { pc := e.base + 56#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 60#64, low := sp1, accesses := [⟨false, addr a.right, 8⟩, ⟨false, addr a.right + 8#64, 8⟩], target := none },
    { pc := e.base + 64#64, low := sp1, accesses := [⟨true, sp1 + 80#64, 8⟩, ⟨true, sp1 + 88#64, 8⟩], target := none },
    { pc := e.base + 68#64, low := sp1, accesses := [⟨false, addr a.right + 16#64, 8⟩, ⟨false, addr a.right + 24#64, 8⟩], target := none },
    { pc := e.base + 72#64, low := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩, ⟨true, sp1 + 104#64, 8⟩], target := none },
    { pc := e.base + 76#64, low := sp1, accesses := [], target := none },
    { pc := e.base + 80#64, low := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none } ]

private theorem preEvents_length (e : Contract.Env) (sp0 : BitVec 64) (a : Args) :
    (preEvents e sp0 a).length = 21 := rfl


private theorem sp_aligned_sub112 (s : Arm64.State) (h : s.sp.toNat % 16 = 0) :
    (s.sp - 112#64).toNat % 16 = 0 := by
  have hlt := s.sp.isLt
  bv_omega

private theorem read64_write64_eq (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    (m.write64 (addr a) v).read64 (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At (m.write64 (addr a) v) _ (fun _ => rfl) a, readLE_write64 m a v hfit]

private theorem read8_write64_disj_nat (m : Arm64.Memory) (dst p : Nat) (v : BitVec 64)
    (hDst : Fits dst 8) (hp : p < 2 ^ 64) (hdisj : p + 1 ≤ dst ∨ dst + 8 ≤ p) :
    (m.write64 (addr dst) v).read8 (addr p) = m.read8 (addr p) := by
  simp only [Arm64.Memory.read8]
  rw [cells_write64_outside m (addr dst) v (addr p) (fun j hj heq => by
    rw [addr_add_nat dst j (by unfold Fits at hDst; omega)] at heq
    have ht := congrArg BitVec.toNat heq
    simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
      Nat.mod_eq_of_lt (by unfold Fits at hDst; omega : dst + j < 2 ^ 64)] at ht
    omega)]

set_option maxHeartbeats 800000 in
private theorem eval_pre (e : Contract.Env) (sp0 : BitVec 64) (a : Args)
    (m : Lantern.Reference.Memory)
    (halign : sp0.toNat % 16 = 0) (hspEq : e.state.sp = sp0)
    (htext : Linkable e.textBytes) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (hLeftFit : Fits a.left 32) (hRightFit : Fits a.right 32)
    (hrun0 : e.state.status = .Running) (hpc0 : e.state.pc = e.base)
    (hx0_0 : e.state.readReg64 .x0 = addr a.left)
    (hx1_0 : e.state.readReg64 .x1 = addr a.right)
    (hx2_0 : e.state.readReg64 .x2 = addr a.out)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬readable m a p ∧ ¬writable m a p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, readable m a p → e.state.mem.canRead p 1 = true) :
    ∃ sEnd, PreState e sp0 a m sEnd ∧
      ∀ (fFinal : Arm64.State) (evsTail : List Event),
        DWalk e.prog mkEvent 0 sEnd fFinal evsTail →
        DWalk e.prog mkEvent 0 e.state fFinal (preEvents e sp0 a ++ evsTail) := by
  let sp1 := sp0 - 112#64
  have h112_nat : sp1.toNat = sp0.toNat - 112 := bv_sub_toNat (by omega)
  have hsp1_eq_addr : ∀ off, off ≤ 112 → sp1 + BitVec.ofNat 64 off = addr (sp0.toNat - 112 + off) := fun off hoff => by
    apply BitVec.eq_of_toNat_eq
    rw [bv_add_toNat (by rw [h112_nat]; omega), h112_nat, addr, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]
  have hsp_align_st : e.state.sp.toNat % 16 = 0 := hspEq.symm ▸ halign
  have hroom_st : 528 ≤ e.state.sp.toNat := hspEq.symm ▸ hroom
  have hsp1_aligned : sp1.toNat % 16 = 0 := by
    have h := sp_aligned_sub112 e.state hsp_align_st
    rwa [hspEq] at h
  have hcanW_off : ∀ (mCur : Arm64.Memory)
      (hperm : ∀ p, mCur.perm p = e.state.mem.perm p),
      ∀ off, off + 8 ≤ 112 → mCur.canWrite (sp1 + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm off hoff
    apply canWrite8_of_canWrite1; intro j hj
    have hstk' := stack_of_sp1_off e hsb hroom_st off j (by omega)
    have hstk : stack e (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by rwa [hspEq] at hstk'
    exact canWrite1_of_perm_eq _ (hperm _) (hstkPerm _ hstk).2
  have hcanR_off : ∀ (mCur : Arm64.Memory)
      (hperm : ∀ p, mCur.perm p = e.state.mem.perm p)
      (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mCur.isLazyFree p = false),
      ∀ off, off + 8 ≤ 112 → mCur.canRead (sp1 + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm hlazy off hoff
    apply canRead8_of_canRead1; intro j hj
    have hstk' := stack_of_sp1_off e hsb hroom_st off j (by omega)
    have hstk : stack e (sp1 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by rwa [hspEq] at hstk'
    exact canRead1_of_perm_eq _ (hperm _) (hlazy _) (hstkPerm _ hstk).1
  have hcanR_L : ∀ (mCur : Arm64.Memory)
      (hperm : ∀ p, mCur.perm p = e.state.mem.perm p)
      (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mCur.isLazyFree p = false),
      ∀ off, off + 8 ≤ 32 → mCur.canRead (addr a.left + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm hlazy off hoff
    apply canRead8_of_canRead1; intro j hj
    have hp : addr a.left + BitVec.ofNat 64 off + BitVec.ofNat 64 j = addr (a.left + (off + j)) := by
      rw [addr_add_nat a.left off (by unfold Fits at hLeftFit; omega),
        addr_add_nat (a.left + off) j (by unfold Fits at hLeftFit; omega), Nat.add_assoc]
    rw [hp]
    have hrd : readable m a (addr (a.left + (off + j))) := by
      left; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hLeftFit; omega)]
      exact ⟨by omega, by omega⟩
    exact canRead1_of_perm_eq _ (hperm _) (hlazy _) (hreadPerm _ hrd)
  have hcanR_R : ∀ (mCur : Arm64.Memory)
      (hperm : ∀ p, mCur.perm p = e.state.mem.perm p)
      (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mCur.isLazyFree p = false),
      ∀ off, off + 8 ≤ 32 → mCur.canRead (addr a.right + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm hlazy off hoff
    apply canRead8_of_canRead1; intro j hj
    have hp : addr a.right + BitVec.ofNat 64 off + BitVec.ofNat 64 j = addr (a.right + (off + j)) := by
      rw [addr_add_nat a.right off (by unfold Fits at hRightFit; omega),
        addr_add_nat (a.right + off) j (by unfold Fits at hRightFit; omega), Nat.add_assoc]
    rw [hp]
    have hrd : readable m a (addr (a.right + (off + j))) := by
      right; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hRightFit; omega)]
      exact ⟨by omega, by omega⟩
    exact canRead1_of_perm_eq _ (hperm _) (hlazy _) (hreadPerm _ hrd)
  have hmem_pres_L : ∀ (mCur : Arm64.Memory),
      (∀ p, ¬Within (sp0.toNat - 112) 112 p → mCur.cells p = e.state.mem.cells p) →
      ∀ off, off + 8 ≤ 32 → mCur.read64 (addr a.left + BitVec.ofNat 64 off) = e.state.mem.read64 (addr (a.left + off)) := by
    intro mCur hcells off hoff
    rw [addr_add_nat a.left off (by unfold Fits at hLeftFit; omega)]
    apply read64_of_cells_eq; intro j hj
    rw [addr_add_nat (a.left + off) j (by unfold Fits at hLeftFit; omega)]
    apply hcells
    intro ⟨h1, h2⟩
    have hrd : readable m a (addr (a.left + off + j)) := by
      left; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hLeftFit; omega)]
      exact ⟨by omega, by omega⟩
    exact (hstkApart _ (stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega))).2.1 hrd
  have hmem_pres_R : ∀ (mCur : Arm64.Memory),
      (∀ p, ¬Within (sp0.toNat - 112) 112 p → mCur.cells p = e.state.mem.cells p) →
      ∀ off, off + 8 ≤ 32 → mCur.read64 (addr a.right + BitVec.ofNat 64 off) = e.state.mem.read64 (addr (a.right + off)) := by
    intro mCur hcells off hoff
    rw [addr_add_nat a.right off (by unfold Fits at hRightFit; omega)]
    apply read64_of_cells_eq; intro j hj
    rw [addr_add_nat (a.right + off) j (by unfold Fits at hRightFit; omega)]
    apply hcells
    intro ⟨h1, h2⟩
    have hrd : readable m a (addr (a.right + off + j)) := by
      right; unfold Within; rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hRightFit; omega)]
      exact ⟨by omega, by omega⟩
    exact (hstkApart _ (stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega))).2.1 hrd
  have hfetch_k : ∀ (sCur : Arm64.State) (k : Fin 24) (inst : Arm64.Instr),
      decode ((linkedArr (immediate e.textBytes))[k.val]'(by rw [linkedArr_size]; omega)) = some inst →
      (∀ p, ¬Within (sp0.toNat - 112) 112 p → sCur.mem.cells p = e.state.mem.cells p) →
      sCur.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem sCur.mem sCur.pc = some inst := by
    intro sCur k inst hdec hcells hpc
    have hclCur := callerLoaded_of_stack_preserved e sCur.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom) (by rw [hspEq]; exact hcells)
    rw [hbaseEq, hpc]
    exact fetch_linked (immediate e.textBytes) e.base sCur.mem (by simpa [hbaseEq] using hclCur) k inst hdec
  -- Step 0: i0
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_k e.state ⟨0, by omega⟩ i0 (dec0 (immediate e.textBytes)) (fun _ _ => rfl) (by simp [hpc0])
  obtain ⟨s1, hs1_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i0 e.state := ⟨_, rfl⟩
  obtain ⟨m1, hm1⟩ : ∃ v, v = (e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64 (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)) := ⟨_, rfl⟩
  have hsp_sub112 : e.state.sp + 0xffffffffffffff90#64 = sp1 := by rw [hspEq]; dsimp [sp1]; bv_omega
  have hs1 : s1 = ((e.state.setMem m1).writeReg64 .sp sp1).advancePC := by
    have hspA : e.state.spAligned = true := by
      unfold Arm64.State.spAligned
      apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
      change (e.state.sp.toNat &&& 15) = 0
      rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hsp_align_st
    have hcw1 : e.state.mem.canWrite (e.state.sp + 0xffffffffffffff90#64) 8 = true := by
      rw [hsp_sub112]; simpa only [BitVec.add_zero] using hcanW_off e.state.mem (fun _ => rfl) 0 (by omega)
    have hcw2 : e.state.mem.canWrite (e.state.sp + 0xffffffffffffff90#64 + 8#64) 8 = true := by
      rw [hsp_sub112]; exact hcanW_off e.state.mem (fun _ => rfl) 8 (by omega)
    rw [hs1_raw]; dsimp only [i0]
    rw [exec_stp_sp_pre_x64 29#5 30#5 0xffffffffffffff90#64 e.state hspA hcw1 hcw2, hsp_sub112, ← hm1]
  have h1_run : s1.status = .Running := by rw [hs1]; exact hrun0
  have h1_pc : s1.pc = e.base + 4#64 := by rw [hs1, pc_advancePC]; simp [hpc0]
  have h1_sp : s1.sp = sp1 := by rw [hs1, sp_advancePC]; rfl
  have h1_mem : s1.mem = m1 := by rw [hs1]; rfl
  have h1_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h1_mem, hm1, perm_write64, perm_write64]
  have h1_lazy : ∀ p, e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [h1_mem, hm1]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have h1_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s1.mem.cells p = e.state.mem.cells p := by
    rw [h1_mem, hm1]
    exact cells_write64_not_within_112 _ _ sp0 _ 8 (by omega) hroom
      (by simpa only [BitVec.add_zero] using cells_write64_not_within_112 e.state.mem e.state.mem sp0 _ 0 (by omega) hroom (fun _ _ => rfl))
  have h0_ev : mkEvent i0 e.state =
      { pc := e.base, low := sp0, accesses := [⟨true, sp1, 8⟩, ⟨true, sp1 + 8#64, 8⟩], target := none } := by
    simp [mkEvent, i0, dataAccesses, Arm64.evalAddrMode, hpc0, hspEq, Arm64.MemWidth.bytes,
      show sp0 + 0xffffffffffffff90#64 = sp1 from by dsimp [sp1]; bv_omega]
  -- Step 1: i1
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := hfetch_k s1 ⟨1, by omega⟩ i1 (dec1 (immediate e.textBytes)) h1_cells h1_pc
  obtain ⟨s2, hs2_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i1 s1 := ⟨_, rfl⟩
  have hs2 : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    rw [hs2_raw]; dsimp only [i1]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h1_sp]
  have h2_run : s2.status = .Running := by rw [hs2]; exact h1_run
  have h2_pc : s2.pc = e.base + 8#64 := by rw [hs2, pc_advancePC, pc_writeReg64, h1_pc]; rw [BitVec.add_assoc]; rfl
  have h2_sp : s2.sp = sp1 := by rw [hs2]; exact h1_sp
  have h2_mem : s2.mem = m1 := by rw [hs2]; exact h1_mem
  have h1_ev : mkEvent i1 s1 = { pc := e.base + 4#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i1, dataAccesses, h1_pc, h1_sp]
  -- Step 2: i2
  have hf2 : e.prog.fetchMem s2.mem s2.pc = some i2 :=
    hfetch_k s2 ⟨2, by omega⟩ i2 (dec2 (immediate e.textBytes)) (h2_mem ▸ h1_mem ▸ h1_cells) h2_pc
  obtain ⟨s3, hs3_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i2 s2 := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ v, v = m1.write64 (sp1 + 16#64) (addr a.out) := ⟨_, rfl⟩
  have h2_x2 : s2.readReg64 (.gpr 2#5) = addr a.out := by
    rw [hs2, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs1, readReg64_advancePC,
      readReg64_writeReg64_sp]; exact hx2_0
  have hs3 : s3 = (s2.setMem m2).advancePC := by
    have hspA : s2.spAligned = true := spAligned_of_mod16 (h2_sp ▸ hsp1_aligned)
    have hcw : s2.mem.canWrite (s2.sp + 0x10#64) 8 = true := by
      rw [h2_sp, h2_mem, ← h1_mem]; exact hcanW_off s1.mem h1_perm 16 (by omega)
    rw [hs3_raw]; dsimp only [i2]
    rw [exec_str_sp_x64 2#5 0x10#64 s2 hspA hcw, h2_sp, h2_mem, h2_x2, ← hm2]
  have h3_run : s3.status = .Running := by rw [hs3]; exact h2_run
  have h3_pc : s3.pc = e.base + 12#64 := by rw [hs3, pc_advancePC, pc_setMem, h2_pc]; rw [BitVec.add_assoc]; rfl
  have h3_sp : s3.sp = sp1 := by rw [hs3]; exact h2_sp
  have h3_mem : s3.mem = m2 := by rw [hs3]; rfl
  have h3_perm : ∀ p, s3.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h3_mem, hm2, perm_write64, ← h1_mem, h1_perm]
  have h3_lazy : ∀ p, e.state.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := fun p hp => by
    rw [h3_mem, hm2]; exact isLazyFree_write64_false _ _ _ _ (h1_mem ▸ h1_lazy p hp)
  have h3_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s3.mem.cells p = e.state.mem.cells p := by
    rw [h3_mem, hm2]; exact cells_write64_not_within_112 _ _ sp0 _ 16 (by omega) hroom (h1_mem ▸ h1_cells)
  have h2_ev : mkEvent i2 s2 =
      { pc := e.base + 8#64, low := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none } := by
    simp [mkEvent, i2, dataAccesses, Arm64.evalAddrMode, h2_pc, h2_sp, Arm64.MemWidth.bytes]
  -- Step 3: i3
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := hfetch_k s3 ⟨3, by omega⟩ i3 (dec3 (immediate e.textBytes)) h3_cells h3_pc
  obtain ⟨s4, hs4_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i3 s3 := ⟨_, rfl⟩
  have hs4 : s4 = (s3.writeReg64 (.gpr 9#5) (sp1 + 24#64)).advancePC := by
    rw [hs4_raw]; dsimp only [i3]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h3_sp]
  have h4_run : s4.status = .Running := by rw [hs4]; exact h3_run
  have h4_pc : s4.pc = e.base + 16#64 := by rw [hs4, pc_advancePC, pc_writeReg64, h3_pc]; rw [BitVec.add_assoc]; rfl
  have h4_sp : s4.sp = sp1 := by rw [hs4]; exact h3_sp
  have h4_mem : s4.mem = m2 := by rw [hs4]; exact h3_mem
  have h3_ev : mkEvent i3 s3 = { pc := e.base + 12#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i3, dataAccesses, h3_pc, h3_sp]
  -- Step 4: i4
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hfetch_k s4 ⟨4, by omega⟩ i4 (dec4 (immediate e.textBytes)) (h4_mem ▸ h3_mem ▸ h3_cells) h4_pc
  obtain ⟨s5, hs5_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i4 s4 := ⟨_, rfl⟩
  have hs5 : s5 = (s4.writeReg64 (.gpr 10#5) 88#64).advancePC := by
    rw [hs5_raw]; dsimp only [i4]; rw [exec_movz_64]; rfl
  have h5_run : s5.status = .Running := by rw [hs5]; exact h4_run
  have h5_pc : s5.pc = e.base + 20#64 := by rw [hs5, pc_advancePC, pc_writeReg64, h4_pc]; rw [BitVec.add_assoc]; rfl
  have h5_sp : s5.sp = sp1 := by rw [hs5]; exact h4_sp
  have h5_mem : s5.mem = m2 := by rw [hs5]; exact h4_mem
  have h4_ev : mkEvent i4 s4 = { pc := e.base + 16#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i4, dataAccesses, h4_pc, h4_sp]
  -- Step 5: i5
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := hfetch_k s5 ⟨5, by omega⟩ i5 (dec5 (immediate e.textBytes)) (h5_mem ▸ h3_mem ▸ h3_cells) h5_pc
  obtain ⟨s6, hs6_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i5 s5 := ⟨_, rfl⟩
  have hs6 : s6 = (s5.writeReg64 (.gpr 11#5) 24#64).advancePC := by
    rw [hs6_raw]; dsimp only [i5]; rw [exec_movz_64]; rfl
  have h6_run : s6.status = .Running := by rw [hs6]; exact h5_run
  have h6_pc : s6.pc = e.base + 24#64 := by rw [hs6, pc_advancePC, pc_writeReg64, h5_pc]; rw [BitVec.add_assoc]; rfl
  have h6_sp : s6.sp = sp1 := by rw [hs6]; exact h5_sp
  have h6_mem : s6.mem = m2 := by rw [hs6]; exact h5_mem
  have h6_x9 : s6.readReg64 (.gpr 9#5) = sp1 + 24#64 := by
    rw [hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs4, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h6_x10 : s6.readReg64 (.gpr 10#5) = 88#64 := by
    rw [hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h6_x11 : s6.readReg64 (.gpr 11#5) = 24#64 := by
    rw [hs6, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h5_ev : mkEvent i5 s5 = { pc := e.base + 20#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i5, dataAccesses, h5_pc, h5_sp]
  -- Step 6: i6
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := hfetch_k s6 ⟨6, by omega⟩ i6 (dec6 (immediate e.textBytes)) (h6_mem ▸ h3_mem ▸ h3_cells) h6_pc
  obtain ⟨s7, hs7_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i6 s6 := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ v, v = (m2.write64 (sp1 + 24#64) 88#64).write64 (sp1 + 32#64) 24#64 := ⟨_, rfl⟩
  have hs7 : s7 = (s6.setMem m3).advancePC := by
    have hcw1 : s6.mem.canWrite (s6.readReg64 (.gpr 9#5) + 0#64) 8 = true := by
      rw [h6_x9, BitVec.add_zero, h6_mem, ← h3_mem]; exact hcanW_off s3.mem h3_perm 24 (by omega)
    have hcw2 : s6.mem.canWrite (s6.readReg64 (.gpr 9#5) + 0#64 + 8#64) 8 = true := by
      rw [h6_x9, BitVec.add_zero, BitVec.add_assoc, h6_mem, ← h3_mem]; exact hcanW_off s3.mem h3_perm 32 (by omega)
    rw [hs7_raw]; dsimp only [i6]
    rw [exec_stp_gpr_x64 9#5 10#5 11#5 0#64 s6 hcw1 hcw2, h6_x9, BitVec.add_zero, BitVec.add_assoc,
      show (24#64 + 8#64 : BitVec 64) = 32#64 from rfl, h6_x10, h6_x11, h6_mem, ← hm3]
  have h7_run : s7.status = .Running := by rw [hs7]; exact h6_run
  have h7_pc : s7.pc = e.base + 28#64 := by rw [hs7, pc_advancePC, pc_setMem, h6_pc]; rw [BitVec.add_assoc]; rfl
  have h7_sp : s7.sp = sp1 := by rw [hs7]; exact h6_sp
  have h7_mem : s7.mem = m3 := by rw [hs7]; rfl
  have h7_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h7_mem, hm3, perm_write64, perm_write64, ← h3_mem, h3_perm]
  have h7_lazy : ∀ p, e.state.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := fun p hp => by
    rw [h7_mem, hm3]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (h3_mem ▸ h3_lazy p hp))
  have h7_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s7.mem.cells p = e.state.mem.cells p := by
    rw [h7_mem, hm3]
    exact cells_write64_not_within_112 _ _ sp0 _ 32 (by omega) hroom
      (cells_write64_not_within_112 _ _ sp0 _ 24 (by omega) hroom (h3_mem ▸ h3_cells))
  have h6_ev : mkEvent i6 s6 =
      { pc := e.base + 24#64, low := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩, ⟨true, sp1 + 32#64, 8⟩], target := none } := by
    simp [mkEvent, i6, dataAccesses, Arm64.evalAddrMode, h6_pc, h6_sp, h6_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 7: i7
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := hfetch_k s7 ⟨7, by omega⟩ i7 (dec7 (immediate e.textBytes)) h7_cells h7_pc
  obtain ⟨s8, hs8_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i7 s7 := ⟨_, rfl⟩
  have hs8 : s8 = (s7.writeReg64 (.gpr 10#5) 64#64).advancePC := by
    rw [hs8_raw]; dsimp only [i7]; rw [exec_movz_64]; rfl
  have h8_run : s8.status = .Running := by rw [hs8]; exact h7_run
  have h8_pc : s8.pc = e.base + 32#64 := by rw [hs8, pc_advancePC, pc_writeReg64, h7_pc]; rw [BitVec.add_assoc]; rfl
  have h8_sp : s8.sp = sp1 := by rw [hs8]; exact h7_sp
  have h8_mem : s8.mem = m3 := by rw [hs8]; exact h7_mem
  have h8_x9 : s8.readReg64 (.gpr 9#5) = sp1 + 24#64 := by
    rw [hs8, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs7, readReg64_advancePC, readReg64_setMem]; exact h6_x9
  have h8_x10 : s8.readReg64 (.gpr 10#5) = 64#64 := by
    rw [hs8, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h7_ev : mkEvent i7 s7 = { pc := e.base + 28#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i7, dataAccesses, h7_pc, h7_sp]
  -- Step 8: i8
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := hfetch_k s8 ⟨8, by omega⟩ i8 (dec8 (immediate e.textBytes)) (h8_mem ▸ h7_mem ▸ h7_cells) h8_pc
  obtain ⟨s9, hs9_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i8 s8 := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ v, v = m3.write64 (sp1 + 40#64) 64#64 := ⟨_, rfl⟩
  have hs9 : s9 = (s8.setMem m4).advancePC := by
    have hcw : s8.mem.canWrite (s8.readReg64 (.gpr 9#5) + 0x10#64) 8 = true := by
      rw [h8_x9, BitVec.add_assoc, show (24#64 + 0x10#64 : BitVec 64) = 40#64 from rfl, h8_mem, ← h7_mem]
      exact hcanW_off s7.mem h7_perm 40 (by omega)
    rw [hs9_raw]; dsimp only [i8]
    rw [exec_str_gpr_x64 9#5 10#5 0x10#64 s8 hcw, h8_x9, BitVec.add_assoc,
      show (24#64 + 0x10#64 : BitVec 64) = 40#64 from rfl, h8_x10, h8_mem, ← hm4]
  have h9_run : s9.status = .Running := by rw [hs9]; exact h8_run
  have h9_pc : s9.pc = e.base + 36#64 := by rw [hs9, pc_advancePC, pc_setMem, h8_pc]; rw [BitVec.add_assoc]; rfl
  have h9_sp : s9.sp = sp1 := by rw [hs9]; exact h8_sp
  have h9_mem : s9.mem = m4 := by rw [hs9]; rfl
  have h9_perm : ∀ p, s9.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h9_mem, hm4, perm_write64, ← h7_mem, h7_perm]
  have h9_lazy : ∀ p, e.state.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [h9_mem, hm4]; exact isLazyFree_write64_false _ _ _ _ (h7_mem ▸ h7_lazy p hp)
  have h9_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s9.mem.cells p = e.state.mem.cells p := by
    rw [h9_mem, hm4]; exact cells_write64_not_within_112 _ _ sp0 _ 40 (by omega) hroom (h7_mem ▸ h7_cells)
  have h8_ev : mkEvent i8 s8 =
      { pc := e.base + 32#64, low := sp1, accesses := [⟨true, sp1 + 40#64, 8⟩], target := none } := by
    simp [mkEvent, i8, dataAccesses, Arm64.evalAddrMode, h8_pc, h8_sp, h8_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 9: i9
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := hfetch_k s9 ⟨9, by omega⟩ i9 (dec9 (immediate e.textBytes)) h9_cells h9_pc
  obtain ⟨s10, hs10_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i9 s9 := ⟨_, rfl⟩
  have hs10 : s10 = (s9.writeReg64 (.gpr 9#5) (sp1 + 48#64)).advancePC := by
    rw [hs10_raw]; dsimp only [i9]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h9_sp]
  have h10_run : s10.status = .Running := by rw [hs10]; exact h9_run
  have h10_pc : s10.pc = e.base + 40#64 := by rw [hs10, pc_advancePC, pc_writeReg64, h9_pc]; rw [BitVec.add_assoc]; rfl
  have h10_sp : s10.sp = sp1 := by rw [hs10]; exact h9_sp
  have h10_mem : s10.mem = m4 := by rw [hs10]; exact h9_mem
  have h9_ev : mkEvent i9 s9 = { pc := e.base + 36#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i9, dataAccesses, h9_pc, h9_sp]
  have hx0_10 : s10.readReg64 (.gpr 0#5) = addr a.left := by
    rw [hs10, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs9, readReg64_advancePC, readReg64_setMem,
      hs8, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs7, readReg64_advancePC, readReg64_setMem,
      hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs3, readReg64_advancePC, readReg64_setMem,
      hs2, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs1, readReg64_advancePC, readReg64_writeReg64_sp]; exact hx0_0
  have hx1_10 : s10.readReg64 (.gpr 1#5) = addr a.right := by
    rw [hs10, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs9, readReg64_advancePC, readReg64_setMem,
      hs8, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs7, readReg64_advancePC, readReg64_setMem,
      hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs3, readReg64_advancePC, readReg64_setMem,
      hs2, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs1, readReg64_advancePC, readReg64_writeReg64_sp]; exact hx1_0
  -- Step 10: i10
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := hfetch_k s10 ⟨10, by omega⟩ i10 (dec10 (immediate e.textBytes)) (h10_mem ▸ h9_mem ▸ h9_cells) h10_pc
  obtain ⟨s11, hs11_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i10 s10 := ⟨_, rfl⟩
  have hs11 : s11 = ((s10.writeReg64 (.gpr 16#5) (e.state.mem.read64 (addr a.left))).writeReg64
      (.gpr 17#5) (e.state.mem.read64 (addr (a.left + 8)))).advancePC := by
    have hcr1 : s10.mem.canRead (s10.readReg64 (.gpr 0#5) + 0#64) 8 = true := by
      rw [hx0_10, BitVec.add_zero, h10_mem, ← h9_mem]; simpa only [BitVec.add_zero] using hcanR_L s9.mem h9_perm h9_lazy 0 (by omega)
    have hcr2 : s10.mem.canRead (s10.readReg64 (.gpr 0#5) + 0#64 + 8#64) 8 = true := by
      rw [hx0_10, BitVec.add_zero, h10_mem, ← h9_mem]; exact hcanR_L s9.mem h9_perm h9_lazy 8 (by omega)
    rw [hs11_raw]; dsimp only [i10]
    rw [exec_ldp_gpr_x64 0#5 16#5 17#5 0#64 s10 hcr1 hcr2, hx0_10, BitVec.add_zero, h10_mem,
      show m4.read64 (addr a.left) = e.state.mem.read64 (addr a.left) from
        (by simpa using hmem_pres_L m4 (h9_mem ▸ h9_cells) 0 (by omega)),
      show m4.read64 (addr a.left + 8#64) = e.state.mem.read64 (addr (a.left + 8)) from
        (by simpa using hmem_pres_L m4 (h9_mem ▸ h9_cells) 8 (by omega))]
  have h11_run : s11.status = .Running := by rw [hs11]; exact h10_run
  have h11_pc : s11.pc = e.base + 44#64 := by rw [hs11, pc_advancePC, pc_writeReg64, pc_writeReg64, h10_pc]; rw [BitVec.add_assoc]; rfl
  have h11_sp : s11.sp = sp1 := by rw [hs11]; exact h10_sp
  have h11_mem : s11.mem = m4 := by rw [hs11]; exact h10_mem
  have h11_x9 : s11.readReg64 (.gpr 9#5) = sp1 + 48#64 := by
    rw [hs11, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs10, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h11_x16 : s11.readReg64 (.gpr 16#5) = e.state.mem.read64 (addr a.left) := by
    rw [hs11, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  have h11_x17 : s11.readReg64 (.gpr 17#5) = e.state.mem.read64 (addr (a.left + 8)) := by
    rw [hs11, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h10_ev : mkEvent i10 s10 =
      { pc := e.base + 40#64, low := sp1, accesses := [⟨false, addr a.left, 8⟩, ⟨false, addr a.left + 8#64, 8⟩], target := none } := by
    simp [mkEvent, i10, dataAccesses, Arm64.evalAddrMode, h10_pc, h10_sp, hx0_10, Arm64.MemWidth.bytes]
  -- Step 11: i11
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := hfetch_k s11 ⟨11, by omega⟩ i11 (dec11 (immediate e.textBytes)) (h11_mem ▸ h9_mem ▸ h9_cells) h11_pc
  obtain ⟨s12, hs12_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i11 s11 := ⟨_, rfl⟩
  obtain ⟨m5, hm5⟩ : ∃ v, v = (m4.write64 (sp1 + 48#64) (e.state.mem.read64 (addr a.left))).write64
      (sp1 + 56#64) (e.state.mem.read64 (addr (a.left + 8))) := ⟨_, rfl⟩
  have hs12 : s12 = (s11.setMem m5).advancePC := by
    have hcw1 : s11.mem.canWrite (s11.readReg64 (.gpr 9#5) + 0#64) 8 = true := by
      rw [h11_x9, BitVec.add_zero, h11_mem, ← h9_mem]; exact hcanW_off s9.mem h9_perm 48 (by omega)
    have hcw2 : s11.mem.canWrite (s11.readReg64 (.gpr 9#5) + 0#64 + 8#64) 8 = true := by
      rw [h11_x9, BitVec.add_zero, BitVec.add_assoc, h11_mem, ← h9_mem]; exact hcanW_off s9.mem h9_perm 56 (by omega)
    rw [hs12_raw]; dsimp only [i11]
    rw [exec_stp_gpr_x64 9#5 16#5 17#5 0#64 s11 hcw1 hcw2, h11_x9, BitVec.add_zero, BitVec.add_assoc,
      show (48#64 + 8#64 : BitVec 64) = 56#64 from rfl, h11_x16, h11_x17, h11_mem, ← hm5]
  have h12_run : s12.status = .Running := by rw [hs12]; exact h11_run
  have h12_pc : s12.pc = e.base + 48#64 := by rw [hs12, pc_advancePC, pc_setMem, h11_pc]; rw [BitVec.add_assoc]; rfl
  have h12_sp : s12.sp = sp1 := by rw [hs12]; exact h11_sp
  have h12_mem : s12.mem = m5 := by rw [hs12]; rfl
  have h12_perm : ∀ p, s12.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h12_mem, hm5, perm_write64, perm_write64, ← h9_mem, h9_perm]
  have h12_lazy : ∀ p, e.state.mem.isLazyFree p = false → s12.mem.isLazyFree p = false := fun p hp => by
    rw [h12_mem, hm5]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (h9_mem ▸ h9_lazy p hp))
  have h12_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s12.mem.cells p = e.state.mem.cells p := by
    rw [h12_mem, hm5]
    exact cells_write64_not_within_112 _ _ sp0 _ 56 (by omega) hroom
      (cells_write64_not_within_112 _ _ sp0 _ 48 (by omega) hroom (h9_mem ▸ h9_cells))
  have h11_ev : mkEvent i11 s11 =
      { pc := e.base + 44#64, low := sp1, accesses := [⟨true, sp1 + 48#64, 8⟩, ⟨true, sp1 + 56#64, 8⟩], target := none } := by
    simp [mkEvent, i11, dataAccesses, Arm64.evalAddrMode, h11_pc, h11_sp, h11_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 12: i12
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := hfetch_k s12 ⟨12, by omega⟩ i12 (dec12 (immediate e.textBytes)) h12_cells h12_pc
  obtain ⟨s13, hs13_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i12 s12 := ⟨_, rfl⟩
  have h12_x0 : s12.readReg64 (.gpr 0#5) = addr a.left := by
    rw [hs12, readReg64_advancePC, readReg64_setMem, hs11, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx0_10
  have hs13 : s13 = ((s12.writeReg64 (.gpr 16#5) (e.state.mem.read64 (addr (a.left + 16)))).writeReg64
      (.gpr 17#5) (e.state.mem.read64 (addr (a.left + 24)))).advancePC := by
    have hcr1 : s12.mem.canRead (s12.readReg64 (.gpr 0#5) + 0x10#64) 8 = true := by
      rw [h12_x0]; exact hcanR_L s12.mem h12_perm h12_lazy 16 (by omega)
    have hcr2 : s12.mem.canRead (s12.readReg64 (.gpr 0#5) + 0x10#64 + 8#64) 8 = true := by
      rw [h12_x0, BitVec.add_assoc]; exact hcanR_L s12.mem h12_perm h12_lazy 24 (by omega)
    rw [hs13_raw]; dsimp only [i12]
    rw [exec_ldp_gpr_x64 0#5 16#5 17#5 0x10#64 s12 hcr1 hcr2, h12_x0, BitVec.add_assoc,
      show (0x10#64 + 8#64 : BitVec 64) = 24#64 from rfl, h12_mem,
      show m5.read64 (addr a.left + 16#64) = e.state.mem.read64 (addr (a.left + 16)) from
        (by simpa using hmem_pres_L m5 (h12_mem ▸ h12_cells) 16 (by omega)),
      show m5.read64 (addr a.left + 24#64) = e.state.mem.read64 (addr (a.left + 24)) from
        (by simpa using hmem_pres_L m5 (h12_mem ▸ h12_cells) 24 (by omega))]
  have h13_run : s13.status = .Running := by rw [hs13]; exact h12_run
  have h13_pc : s13.pc = e.base + 52#64 := by rw [hs13, pc_advancePC, pc_writeReg64, pc_writeReg64, h12_pc]; rw [BitVec.add_assoc]; rfl
  have h13_sp : s13.sp = sp1 := by rw [hs13]; exact h12_sp
  have h13_mem : s13.mem = m5 := by rw [hs13]; exact h12_mem
  have h13_x9 : s13.readReg64 (.gpr 9#5) = sp1 + 48#64 := by
    rw [hs13, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs12, readReg64_advancePC, readReg64_setMem]; exact h11_x9
  have h13_x16 : s13.readReg64 (.gpr 16#5) = e.state.mem.read64 (addr (a.left + 16)) := by
    rw [hs13, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  have h13_x17 : s13.readReg64 (.gpr 17#5) = e.state.mem.read64 (addr (a.left + 24)) := by
    rw [hs13, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h12_ev : mkEvent i12 s12 =
      { pc := e.base + 48#64, low := sp1, accesses := [⟨false, addr a.left + 16#64, 8⟩, ⟨false, addr a.left + 24#64, 8⟩], target := none } := by
    simp [mkEvent, i12, dataAccesses, Arm64.evalAddrMode, h12_pc, h12_sp, h12_x0, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 13: i13
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := hfetch_k s13 ⟨13, by omega⟩ i13 (dec13 (immediate e.textBytes)) (h13_mem ▸ h12_mem ▸ h12_cells) h13_pc
  obtain ⟨s14, hs14_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i13 s13 := ⟨_, rfl⟩
  obtain ⟨m6, hm6⟩ : ∃ v, v = (m5.write64 (sp1 + 64#64) (e.state.mem.read64 (addr (a.left + 16)))).write64
      (sp1 + 72#64) (e.state.mem.read64 (addr (a.left + 24))) := ⟨_, rfl⟩
  have hs14 : s14 = (s13.setMem m6).advancePC := by
    have hcw1 : s13.mem.canWrite (s13.readReg64 (.gpr 9#5) + 0x10#64) 8 = true := by
      rw [h13_x9, BitVec.add_assoc, show (48#64 + 0x10#64 : BitVec 64) = 64#64 from rfl, h13_mem, ← h12_mem]
      exact hcanW_off s12.mem h12_perm 64 (by omega)
    have hcw2 : s13.mem.canWrite (s13.readReg64 (.gpr 9#5) + 0x10#64 + 8#64) 8 = true := by
      rw [h13_x9, BitVec.add_assoc, BitVec.add_assoc, show (48#64 + (0x10#64 + 8#64) : BitVec 64) = 72#64 from rfl, h13_mem, ← h12_mem]
      exact hcanW_off s12.mem h12_perm 72 (by omega)
    rw [hs14_raw]; dsimp only [i13]
    rw [exec_stp_gpr_x64 9#5 16#5 17#5 0x10#64 s13 hcw1 hcw2, h13_x9, BitVec.add_assoc,
      show (48#64 + 0x10#64 : BitVec 64) = 64#64 from rfl, BitVec.add_assoc,
      show (64#64 + 8#64 : BitVec 64) = 72#64 from rfl, h13_x16, h13_x17, h13_mem, ← hm6]
  have h14_run : s14.status = .Running := by rw [hs14]; exact h13_run
  have h14_pc : s14.pc = e.base + 56#64 := by rw [hs14, pc_advancePC, pc_setMem, h13_pc]; rw [BitVec.add_assoc]; rfl
  have h14_sp : s14.sp = sp1 := by rw [hs14]; exact h13_sp
  have h14_mem : s14.mem = m6 := by rw [hs14]; rfl
  have h14_perm : ∀ p, s14.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h14_mem, hm6, perm_write64, perm_write64, ← h12_mem, h12_perm]
  have h14_lazy : ∀ p, e.state.mem.isLazyFree p = false → s14.mem.isLazyFree p = false := fun p hp => by
    rw [h14_mem, hm6]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (h12_mem ▸ h12_lazy p hp))
  have h14_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s14.mem.cells p = e.state.mem.cells p := by
    rw [h14_mem, hm6]
    exact cells_write64_not_within_112 _ _ sp0 _ 72 (by omega) hroom
      (cells_write64_not_within_112 _ _ sp0 _ 64 (by omega) hroom (h12_mem ▸ h12_cells))
  have h13_ev : mkEvent i13 s13 =
      { pc := e.base + 52#64, low := sp1, accesses := [⟨true, sp1 + 64#64, 8⟩, ⟨true, sp1 + 72#64, 8⟩], target := none } := by
    simp [mkEvent, i13, dataAccesses, Arm64.evalAddrMode, h13_pc, h13_sp, h13_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 14: i14
  have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := hfetch_k s14 ⟨14, by omega⟩ i14 (dec14 (immediate e.textBytes)) h14_cells h14_pc
  obtain ⟨s15, hs15_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i14 s14 := ⟨_, rfl⟩
  have hs15 : s15 = (s14.writeReg64 (.gpr 9#5) (sp1 + 80#64)).advancePC := by
    rw [hs15_raw]; dsimp only [i14]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h14_sp]
  have h15_run : s15.status = .Running := by rw [hs15]; exact h14_run
  have h15_pc : s15.pc = e.base + 60#64 := by rw [hs15, pc_advancePC, pc_writeReg64, h14_pc]; rw [BitVec.add_assoc]; rfl
  have h15_sp : s15.sp = sp1 := by rw [hs15]; exact h14_sp
  have h15_mem : s15.mem = m6 := by rw [hs15]; exact h14_mem
  have h14_ev : mkEvent i14 s14 = { pc := e.base + 56#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i14, dataAccesses, h14_pc, h14_sp]
  have hx1_15 : s15.readReg64 (.gpr 1#5) = addr a.right := by
    rw [hs15, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs14, readReg64_advancePC, readReg64_setMem,
      hs13, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs12, readReg64_advancePC, readReg64_setMem, hs11, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx1_10
  -- Step 15: i15
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := hfetch_k s15 ⟨15, by omega⟩ i15 (dec15 (immediate e.textBytes)) (h15_mem ▸ h14_mem ▸ h14_cells) h15_pc
  obtain ⟨s16, hs16_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i15 s15 := ⟨_, rfl⟩
  have hs16 : s16 = ((s15.writeReg64 (.gpr 16#5) (e.state.mem.read64 (addr a.right))).writeReg64
      (.gpr 17#5) (e.state.mem.read64 (addr (a.right + 8)))).advancePC := by
    have hcr1 : s15.mem.canRead (s15.readReg64 (.gpr 1#5) + 0#64) 8 = true := by
      rw [hx1_15, BitVec.add_zero, h15_mem, ← h14_mem]; simpa only [BitVec.add_zero] using hcanR_R s14.mem h14_perm h14_lazy 0 (by omega)
    have hcr2 : s15.mem.canRead (s15.readReg64 (.gpr 1#5) + 0#64 + 8#64) 8 = true := by
      rw [hx1_15, BitVec.add_zero, h15_mem, ← h14_mem]; exact hcanR_R s14.mem h14_perm h14_lazy 8 (by omega)
    rw [hs16_raw]; dsimp only [i15]
    rw [exec_ldp_gpr_x64 1#5 16#5 17#5 0#64 s15 hcr1 hcr2, hx1_15, BitVec.add_zero, h15_mem,
      show m6.read64 (addr a.right) = e.state.mem.read64 (addr a.right) from
        (by simpa using hmem_pres_R m6 (h14_mem ▸ h14_cells) 0 (by omega)),
      show m6.read64 (addr a.right + 8#64) = e.state.mem.read64 (addr (a.right + 8)) from
        (by simpa using hmem_pres_R m6 (h14_mem ▸ h14_cells) 8 (by omega))]
  have h16_run : s16.status = .Running := by rw [hs16]; exact h15_run
  have h16_pc : s16.pc = e.base + 64#64 := by rw [hs16, pc_advancePC, pc_writeReg64, pc_writeReg64, h15_pc]; rw [BitVec.add_assoc]; rfl
  have h16_sp : s16.sp = sp1 := by rw [hs16]; exact h15_sp
  have h16_mem : s16.mem = m6 := by rw [hs16]; exact h15_mem
  have h16_x9 : s16.readReg64 (.gpr 9#5) = sp1 + 80#64 := by
    rw [hs16, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs15, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h16_x16 : s16.readReg64 (.gpr 16#5) = e.state.mem.read64 (addr a.right) := by
    rw [hs16, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  have h16_x17 : s16.readReg64 (.gpr 17#5) = e.state.mem.read64 (addr (a.right + 8)) := by
    rw [hs16, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h15_ev : mkEvent i15 s15 =
      { pc := e.base + 60#64, low := sp1, accesses := [⟨false, addr a.right, 8⟩, ⟨false, addr a.right + 8#64, 8⟩], target := none } := by
    simp [mkEvent, i15, dataAccesses, Arm64.evalAddrMode, h15_pc, h15_sp, hx1_15, Arm64.MemWidth.bytes]
  -- Step 16: i16
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := hfetch_k s16 ⟨16, by omega⟩ i16 (dec16 (immediate e.textBytes)) (h16_mem ▸ h14_mem ▸ h14_cells) h16_pc
  obtain ⟨s17, hs17_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i16 s16 := ⟨_, rfl⟩
  obtain ⟨m7, hm7⟩ : ∃ v, v = (m6.write64 (sp1 + 80#64) (e.state.mem.read64 (addr a.right))).write64
      (sp1 + 88#64) (e.state.mem.read64 (addr (a.right + 8))) := ⟨_, rfl⟩
  have hs17 : s17 = (s16.setMem m7).advancePC := by
    have hcw1 : s16.mem.canWrite (s16.readReg64 (.gpr 9#5) + 0#64) 8 = true := by
      rw [h16_x9, BitVec.add_zero, h16_mem, ← h14_mem]; exact hcanW_off s14.mem h14_perm 80 (by omega)
    have hcw2 : s16.mem.canWrite (s16.readReg64 (.gpr 9#5) + 0#64 + 8#64) 8 = true := by
      rw [h16_x9, BitVec.add_zero, BitVec.add_assoc, h16_mem, ← h14_mem]; exact hcanW_off s14.mem h14_perm 88 (by omega)
    rw [hs17_raw]; dsimp only [i16]
    rw [exec_stp_gpr_x64 9#5 16#5 17#5 0#64 s16 hcw1 hcw2, h16_x9, BitVec.add_zero, BitVec.add_assoc,
      show (80#64 + 8#64 : BitVec 64) = 88#64 from rfl, h16_x16, h16_x17, h16_mem, ← hm7]
  have h17_run : s17.status = .Running := by rw [hs17]; exact h16_run
  have h17_pc : s17.pc = e.base + 68#64 := by rw [hs17, pc_advancePC, pc_setMem, h16_pc]; rw [BitVec.add_assoc]; rfl
  have h17_sp : s17.sp = sp1 := by rw [hs17]; exact h16_sp
  have h17_mem : s17.mem = m7 := by rw [hs17]; rfl
  have h17_perm : ∀ p, s17.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h17_mem, hm7, perm_write64, perm_write64, ← h14_mem, h14_perm]
  have h17_lazy : ∀ p, e.state.mem.isLazyFree p = false → s17.mem.isLazyFree p = false := fun p hp => by
    rw [h17_mem, hm7]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (h14_mem ▸ h14_lazy p hp))
  have h17_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s17.mem.cells p = e.state.mem.cells p := by
    rw [h17_mem, hm7]
    exact cells_write64_not_within_112 _ _ sp0 _ 88 (by omega) hroom
      (cells_write64_not_within_112 _ _ sp0 _ 80 (by omega) hroom (h14_mem ▸ h14_cells))
  have h16_ev : mkEvent i16 s16 =
      { pc := e.base + 64#64, low := sp1, accesses := [⟨true, sp1 + 80#64, 8⟩, ⟨true, sp1 + 88#64, 8⟩], target := none } := by
    simp [mkEvent, i16, dataAccesses, Arm64.evalAddrMode, h16_pc, h16_sp, h16_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 17: i17
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := hfetch_k s17 ⟨17, by omega⟩ i17 (dec17 (immediate e.textBytes)) h17_cells h17_pc
  obtain ⟨s18, hs18_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i17 s17 := ⟨_, rfl⟩
  have h17_x1 : s17.readReg64 (.gpr 1#5) = addr a.right := by
    rw [hs17, readReg64_advancePC, readReg64_setMem, hs16, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hx1_15
  have hs18 : s18 = ((s17.writeReg64 (.gpr 16#5) (e.state.mem.read64 (addr (a.right + 16)))).writeReg64
      (.gpr 17#5) (e.state.mem.read64 (addr (a.right + 24)))).advancePC := by
    have hcr1 : s17.mem.canRead (s17.readReg64 (.gpr 1#5) + 0x10#64) 8 = true := by
      rw [h17_x1]; exact hcanR_R s17.mem h17_perm h17_lazy 16 (by omega)
    have hcr2 : s17.mem.canRead (s17.readReg64 (.gpr 1#5) + 0x10#64 + 8#64) 8 = true := by
      rw [h17_x1, BitVec.add_assoc]; exact hcanR_R s17.mem h17_perm h17_lazy 24 (by omega)
    rw [hs18_raw]; dsimp only [i17]
    rw [exec_ldp_gpr_x64 1#5 16#5 17#5 0x10#64 s17 hcr1 hcr2, h17_x1, BitVec.add_assoc,
      show (0x10#64 + 8#64 : BitVec 64) = 24#64 from rfl, h17_mem,
      show m7.read64 (addr a.right + 16#64) = e.state.mem.read64 (addr (a.right + 16)) from
        (by simpa using hmem_pres_R m7 (h17_mem ▸ h17_cells) 16 (by omega)),
      show m7.read64 (addr a.right + 24#64) = e.state.mem.read64 (addr (a.right + 24)) from
        (by simpa using hmem_pres_R m7 (h17_mem ▸ h17_cells) 24 (by omega))]
  have h18_run : s18.status = .Running := by rw [hs18]; exact h17_run
  have h18_pc : s18.pc = e.base + 72#64 := by rw [hs18, pc_advancePC, pc_writeReg64, pc_writeReg64, h17_pc]; rw [BitVec.add_assoc]; rfl
  have h18_sp : s18.sp = sp1 := by rw [hs18]; exact h17_sp
  have h18_mem : s18.mem = m7 := by rw [hs18]; exact h17_mem
  have h18_x9 : s18.readReg64 (.gpr 9#5) = sp1 + 80#64 := by
    rw [hs18, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs17, readReg64_advancePC, readReg64_setMem]; exact h16_x9
  have h18_x16 : s18.readReg64 (.gpr 16#5) = e.state.mem.read64 (addr (a.right + 16)) := by
    rw [hs18, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
  have h18_x17 : s18.readReg64 (.gpr 17#5) = e.state.mem.read64 (addr (a.right + 24)) := by
    rw [hs18, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h17_ev : mkEvent i17 s17 =
      { pc := e.base + 68#64, low := sp1, accesses := [⟨false, addr a.right + 16#64, 8⟩, ⟨false, addr a.right + 24#64, 8⟩], target := none } := by
    simp [mkEvent, i17, dataAccesses, Arm64.evalAddrMode, h17_pc, h17_sp, h17_x1, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 18: i18
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := hfetch_k s18 ⟨18, by omega⟩ i18 (dec18 (immediate e.textBytes)) (h18_mem ▸ h17_mem ▸ h17_cells) h18_pc
  obtain ⟨s19, hs19_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i18 s18 := ⟨_, rfl⟩
  obtain ⟨m8, hm8⟩ : ∃ v, v = (m7.write64 (sp1 + 96#64) (e.state.mem.read64 (addr (a.right + 16)))).write64
      (sp1 + 104#64) (e.state.mem.read64 (addr (a.right + 24))) := ⟨_, rfl⟩
  have hs19 : s19 = (s18.setMem m8).advancePC := by
    have hcw1 : s18.mem.canWrite (s18.readReg64 (.gpr 9#5) + 0x10#64) 8 = true := by
      rw [h18_x9, BitVec.add_assoc, show (80#64 + 0x10#64 : BitVec 64) = 96#64 from rfl, h18_mem, ← h17_mem]
      exact hcanW_off s17.mem h17_perm 96 (by omega)
    have hcw2 : s18.mem.canWrite (s18.readReg64 (.gpr 9#5) + 0x10#64 + 8#64) 8 = true := by
      rw [h18_x9, BitVec.add_assoc, BitVec.add_assoc, show (80#64 + (0x10#64 + 8#64) : BitVec 64) = 104#64 from rfl, h18_mem, ← h17_mem]
      exact hcanW_off s17.mem h17_perm 104 (by omega)
    rw [hs19_raw]; dsimp only [i18]
    rw [exec_stp_gpr_x64 9#5 16#5 17#5 0x10#64 s18 hcw1 hcw2, h18_x9, BitVec.add_assoc,
      show (80#64 + 0x10#64 : BitVec 64) = 96#64 from rfl, BitVec.add_assoc,
      show (96#64 + 8#64 : BitVec 64) = 104#64 from rfl, h18_x16, h18_x17, h18_mem, ← hm8]
  have h19_run : s19.status = .Running := by rw [hs19]; exact h18_run
  have h19_pc : s19.pc = e.base + 76#64 := by rw [hs19, pc_advancePC, pc_setMem, h18_pc]; rw [BitVec.add_assoc]; rfl
  have h19_sp : s19.sp = sp1 := by rw [hs19]; exact h18_sp
  have h19_mem : s19.mem = m8 := by rw [hs19]; rfl
  have h19_perm : ∀ p, s19.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h19_mem, hm8, perm_write64, perm_write64, ← h17_mem, h17_perm]
  have h19_lazy : ∀ p, e.state.mem.isLazyFree p = false → s19.mem.isLazyFree p = false := fun p hp => by
    rw [h19_mem, hm8]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (h17_mem ▸ h17_lazy p hp))
  have h19_cells : ∀ p, ¬Within (sp0.toNat - 112) 112 p → s19.mem.cells p = e.state.mem.cells p := by
    rw [h19_mem, hm8]
    apply cells_write64_not_within_112 _ _ sp0 _ 104 (by omega) hroom
    apply cells_write64_not_within_112 _ _ sp0 _ 96 (by omega) hroom
    exact h17_mem ▸ h17_cells
  have h18_ev : mkEvent i18 s18 =
      { pc := e.base + 72#64, low := sp1, accesses := [⟨true, sp1 + 96#64, 8⟩, ⟨true, sp1 + 104#64, 8⟩], target := none } := by
    simp [mkEvent, i18, dataAccesses, Arm64.evalAddrMode, h18_pc, h18_sp, h18_x9, Arm64.MemWidth.bytes, BitVec.add_assoc]
  -- Step 19: i19
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := hfetch_k s19 ⟨19, by omega⟩ i19 (dec19 (immediate e.textBytes)) h19_cells h19_pc
  obtain ⟨s20, hs20_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i19 s19 := ⟨_, rfl⟩
  have hs20 : s20 = (s19.writeReg64 (.gpr 0#5) (sp1 + 24#64)).advancePC := by
    rw [hs20_raw]; dsimp only [i19]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h19_sp]
  have h20_run : s20.status = .Running := by rw [hs20]; exact h19_run
  have h20_pc : s20.pc = e.base + 80#64 := by rw [hs20, pc_advancePC, pc_writeReg64, h19_pc]; rw [BitVec.add_assoc]; rfl
  have h20_sp : s20.sp = sp1 := by rw [hs20]; exact h19_sp
  have h20_mem : s20.mem = m8 := by rw [hs20]; exact h19_mem
  have h19_ev : mkEvent i19 s19 = { pc := e.base + 76#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i19, dataAccesses, h19_pc, h19_sp]
  -- Step 20: i20
  have hf20 : e.prog.fetchMem s20.mem s20.pc = some i20 := hfetch_k s20 ⟨20, by omega⟩ i20 (dec20 (immediate e.textBytes)) (h20_mem ▸ h19_mem ▸ h19_cells) h20_pc
  obtain ⟨s21, hs21_raw⟩ : ∃ v, v = Arm64.execInstWithSvc Arm64.noSyscalls i20 s20 := ⟨_, rfl⟩
  have hm8_out : m8.read64 (sp1 + 16#64) = addr a.out := by
    rw [hm8, read64_write64_disj_112 _ sp0 _ 16 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
        read64_write64_disj_112 _ sp0 _ 16 96 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm7, read64_write64_disj_112 _ sp0 _ 16 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
        read64_write64_disj_112 _ sp0 _ 16 80 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm6, read64_write64_disj_112 _ sp0 _ 16 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
        read64_write64_disj_112 _ sp0 _ 16 64 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm5, read64_write64_disj_112 _ sp0 _ 16 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
        read64_write64_disj_112 _ sp0 _ 16 48 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm4, read64_write64_disj_112 _ sp0 _ 16 40 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm3, read64_write64_disj_112 _ sp0 _ 16 32 (by decide) (by decide) (Or.inl (by decide)) hroom,
        read64_write64_disj_112 _ sp0 _ 16 24 (by decide) (by decide) (Or.inl (by decide)) hroom,
        hm2, hsp1_eq_addr 16 (by omega)]
    exact read64_write64_eq m1 (sp0.toNat - 112 + 16) (addr a.out) (by unfold Fits; have := sp0.isLt; omega)
  have hs21 : s21 = (s20.writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    have hspA : s20.spAligned = true := spAligned_of_mod16 (h20_sp ▸ hsp1_aligned)
    have hcr : s20.mem.canRead (s20.sp + 0x10#64) 8 = true := by
      rw [h20_sp, h20_mem, ← h19_mem]; exact hcanR_off s19.mem h19_perm h19_lazy 16 (by omega)
    rw [hs21_raw]; dsimp only [i20]
    rw [exec_ldr_sp_x64 1#5 0x10#64 s20 hspA hcr, h20_sp, h20_mem, hm8_out]
  have h20_ev : mkEvent i20 s20 =
      { pc := e.base + 80#64, low := sp1, accesses := [⟨false, sp1 + 16#64, 8⟩], target := none } := by
    simp [mkEvent, i20, dataAccesses, Arm64.evalAddrMode, h20_pc, h20_sp, Arm64.MemWidth.bytes]
  -- PreState fields on s21
  have h21_mem : s21.mem = m8 := by rw [hs21]; exact h20_mem
  have hsp_addr_off : ∀ off, off ≤ 112 → sp1 + BitVec.ofNat 64 off = addr (sp0.toNat - 112 + off) :=
    hsp1_eq_addr
  have hsp1_def : sp1 = sp0 - 112#64 := rfl
  have h21_s0 : s21.mem.read64 (sp0 - 112#64) = e.state.readReg64 (.gpr 29#5) := by
    rw [h21_mem, ← BitVec.add_zero (sp0 - 112#64)]
    rw [hm8, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 0 96 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm7, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 0 80 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm6, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 0 64 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm5, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 0 48 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm4, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 40 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm3, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 32 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 0 24 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm2, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 16 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm1, hsp1_def, read64_write64_disj_112 _ sp0 _ 0 8 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [BitVec.add_zero, show sp0 - 112#64 = addr (sp0.toNat - 112) from by simpa using hsp1_eq_addr 0 (by omega)]
    exact read64_write64_eq e.state.mem (sp0.toNat - 112) (e.state.readReg64 (.gpr 29#5)) (by unfold Fits; have := sp0.isLt; omega)
  have h21_s1 : s21.mem.read64 (sp0 - 104#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [h21_mem, ← bv_sub_112_add sp0 8 (by omega)]
    rw [hm8, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 8 96 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm7, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 8 80 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm6, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 8 64 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm5, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 8 48 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm4, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 40 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm3, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 32 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 8 24 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm2, hsp1_def, read64_write64_disj_112 _ sp0 _ 8 16 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm1, hsp1_def, show sp0 - 112#64 + 8#64 = addr (sp0.toNat - 112 + 8) from hsp1_eq_addr 8 (by omega)]
    exact read64_write64_eq _ (sp0.toNat - 112 + 8) (e.state.readReg64 (.gpr 30#5)) (by unfold Fits; have := sp0.isLt; omega)
  have h21_hdrSz : s21.mem.read64 (sp0 - 88#64) = 88#64 := by
    rw [h21_mem, ← bv_sub_112_add sp0 24 (by omega)]
    rw [hm8, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 24 96 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm7, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 24 80 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm6, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 24 64 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm5, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 24 48 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm4, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 40 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm3, hsp1_def, read64_write64_disj_112 _ sp0 _ 24 32 (by decide) (by decide) (Or.inl (by decide)) hroom,
      show sp0 - 112#64 + 24#64 = addr (sp0.toNat - 112 + 24) from hsp1_eq_addr 24 (by omega)]
    exact read64_write64_eq m2 (sp0.toNat - 112 + 24) 88#64 (by unfold Fits; have := sp0.isLt; omega)
  have h21_hdrOff : s21.mem.read64 (sp0 - 80#64) = 24#64 := by
    rw [h21_mem, ← bv_sub_112_add sp0 32 (by omega)]
    rw [hm8, hsp1_def, read64_write64_disj_112 _ sp0 _ 32 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 32 96 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm7, hsp1_def, read64_write64_disj_112 _ sp0 _ 32 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 32 80 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm6, hsp1_def, read64_write64_disj_112 _ sp0 _ 32 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 32 64 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm5, hsp1_def, read64_write64_disj_112 _ sp0 _ 32 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 32 48 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm4, hsp1_def, read64_write64_disj_112 _ sp0 _ 32 40 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm3, hsp1_def, show sp0 - 112#64 + 32#64 = addr (sp0.toNat - 112 + 32) from hsp1_eq_addr 32 (by omega)]
    exact read64_write64_eq _ (sp0.toNat - 112 + 32) 24#64 (by unfold Fits; have := sp0.isLt; omega)
  have h21_hdrCnt : s21.mem.read64 (sp0 - 72#64) = 64#64 := by
    rw [h21_mem, ← bv_sub_112_add sp0 40 (by omega)]
    rw [hm8, hsp1_def, read64_write64_disj_112 _ sp0 _ 40 104 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 40 96 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm7, hsp1_def, read64_write64_disj_112 _ sp0 _ 40 88 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 40 80 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm6, hsp1_def, read64_write64_disj_112 _ sp0 _ 40 72 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 40 64 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm5, hsp1_def, read64_write64_disj_112 _ sp0 _ 40 56 (by decide) (by decide) (Or.inl (by decide)) hroom,
      read64_write64_disj_112 _ sp0 _ 40 48 (by decide) (by decide) (Or.inl (by decide)) hroom]
    rw [hm4, hsp1_def, show sp0 - 112#64 + 40#64 = addr (sp0.toNat - 112 + 40) from hsp1_eq_addr 40 (by omega)]
    exact read64_write64_eq m3 (sp0.toNat - 112 + 40) 64#64 (by unfold Fits; have := sp0.isLt; omega)
  have h21_copiedLeft : ∀ j, j < 32 → s21.mem.read8 (sp0 - 64#64 + BitVec.ofNat 64 j) = m (addr (a.left + j)) := by
    intro j hj
    have hsp64 : sp0 - 64#64 + BitVec.ofNat 64 j = addr (sp0.toNat - 112 + (48 + j)) := by
      rw [← bv_sub_112_add sp0 48 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, hsp1_eq_addr (48 + j) (by omega)]
    rw [h21_mem, hsp64, hm8,
      hsp_addr_off 104 (by omega), hsp_addr_off 96 (by omega),
      read8_write64_disj_nat _ (sp0.toNat - 112 + 104) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
      read8_write64_disj_nat _ (sp0.toNat - 112 + 96) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
      hm7, hsp_addr_off 88 (by omega), hsp_addr_off 80 (by omega),
      read8_write64_disj_nat _ (sp0.toNat - 112 + 88) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
      read8_write64_disj_nat _ (sp0.toNat - 112 + 80) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega))]
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32)) with hq | hq | hq | hq
    · rw [hm6, hsp_addr_off 72 (by omega), hsp_addr_off 64 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 72) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 64) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        hm5, hsp_addr_off 56 (by omega), hsp_addr_off 48 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 56) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        show sp0.toNat - 112 + (48 + j) = sp0.toNat - 112 + 48 + j by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hLeftFit; unfold Fits; omega) j hq, hmem0]
    · rw [hm6, hsp_addr_off 72 (by omega), hsp_addr_off 64 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 72) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 64) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        hm5, hsp_addr_off 56 (by omega),
        show sp0.toNat - 112 + (48 + j) = sp0.toNat - 112 + 56 + (j - 8) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hLeftFit; unfold Fits; omega) (j - 8) (by omega),
        show a.left + 8 + (j - 8) = a.left + j by omega, hmem0]
    · rw [hm6, hsp_addr_off 72 (by omega), hsp_addr_off 64 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 72) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        show sp0.toNat - 112 + (48 + j) = sp0.toNat - 112 + 64 + (j - 16) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hLeftFit; unfold Fits; omega) (j - 16) (by omega),
        show a.left + 16 + (j - 16) = a.left + j by omega, hmem0]
    · rw [hm6, hsp_addr_off 72 (by omega),
        show sp0.toNat - 112 + (48 + j) = sp0.toNat - 112 + 72 + (j - 24) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hLeftFit; unfold Fits; omega) (j - 24) (by omega),
        show a.left + 24 + (j - 24) = a.left + j by omega, hmem0]
  have h21_copiedRight : ∀ j, j < 32 → s21.mem.read8 (sp0 - 32#64 + BitVec.ofNat 64 j) = m (addr (a.right + j)) := by
    intro j hj
    have hsp32 : sp0 - 32#64 + BitVec.ofNat 64 j = addr (sp0.toNat - 112 + (80 + j)) := by
      rw [← bv_sub_112_add sp0 80 (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, hsp1_eq_addr (80 + j) (by omega)]
    rw [h21_mem, hsp32, hm8]
    rcases (by omega : j < 8 ∨ (8 ≤ j ∧ j < 16) ∨ (16 ≤ j ∧ j < 24) ∨ (24 ≤ j ∧ j < 32)) with hq | hq | hq | hq
    · rw [hsp_addr_off 104 (by omega), hsp_addr_off 96 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 104) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 96) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        hm7, hsp_addr_off 88 (by omega), hsp_addr_off 80 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 88) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        show sp0.toNat - 112 + (80 + j) = sp0.toNat - 112 + 80 + j by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hRightFit; unfold Fits; omega) j hq, hmem0]
    · rw [hsp_addr_off 104 (by omega), hsp_addr_off 96 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 104) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 96) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        hm7, hsp_addr_off 88 (by omega),
        show sp0.toNat - 112 + (80 + j) = sp0.toNat - 112 + 88 + (j - 8) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hRightFit; unfold Fits; omega) (j - 8) (by omega),
        show a.right + 8 + (j - 8) = a.right + j by omega, hmem0]
    · rw [hsp_addr_off 104 (by omega), hsp_addr_off 96 (by omega),
        read8_write64_disj_nat _ (sp0.toNat - 112 + 104) _ _ (by unfold Fits; have := sp0.isLt; omega) (by have := sp0.isLt; omega) (Or.inl (by omega)),
        show sp0.toNat - 112 + (80 + j) = sp0.toNat - 112 + 96 + (j - 16) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hRightFit; unfold Fits; omega) (j - 16) (by omega),
        show a.right + 16 + (j - 16) = a.right + j by omega, hmem0]
    · rw [hsp_addr_off 104 (by omega),
        show sp0.toNat - 112 + (80 + j) = sp0.toNat - 112 + 104 + (j - 24) by omega,
        read8_write64_read64 _ _ _ _ (by unfold Fits; have := sp0.isLt; omega) (by unfold Fits at hRightFit; unfold Fits; omega) (j - 24) (by omega),
        show a.right + 24 + (j - 24) = a.right + j by omega, hmem0]
  have hpre : PreState e sp0 a m s21 :=
    { run := by rw [hs21]; exact h20_run
      pc := by rw [hs21, pc_advancePC, pc_writeReg64, h20_pc, BitVec.add_assoc]; rfl
      sp := by rw [hs21]; exact h20_sp
      x0 := by
        rw [hs21, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs20, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide),
          bv_sub_112_add sp0 24 (by omega)]
      x1 := by
        rw [hs21, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
      x29 := by
        rw [hs21, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs20, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs19, readReg64_advancePC, readReg64_setMem, hs18, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs17, readReg64_advancePC, readReg64_setMem, hs16, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs15, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs14, readReg64_advancePC, readReg64_setMem, hs13, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs12, readReg64_advancePC, readReg64_setMem, hs11, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs10, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs9, readReg64_advancePC, readReg64_setMem, hs8, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs7, readReg64_advancePC, readReg64_setMem,
          hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs3, readReg64_advancePC, readReg64_setMem, hs2, readReg64_advancePC,
          writeReg64_readReg64_same _ _ (by decide)]
      x30 := by
        rw [hs21, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs20, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs19, readReg64_advancePC, readReg64_setMem, hs18, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs17, readReg64_advancePC, readReg64_setMem, hs16, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs15, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs14, readReg64_advancePC, readReg64_setMem, hs13, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs12, readReg64_advancePC, readReg64_setMem, hs11, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs10, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs9, readReg64_advancePC, readReg64_setMem, hs8, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs7, readReg64_advancePC, readReg64_setMem,
          hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
          hs3, readReg64_advancePC, readReg64_setMem, hs2, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ (by decide), hs1, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
      nv := fun r hr1 hr2 => by
        have hr0 : BitVec.ofNat 5 r ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr1' : BitVec.ofNat 5 r ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr9 : BitVec.ofNat 5 r ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr10 : BitVec.ofNat 5 r ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr11 : BitVec.ofNat 5 r ≠ 11#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr16 : BitVec.ofNat 5 r ≠ 16#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr17 : BitVec.ofNat 5 r ≠ 17#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        have hr29 : BitVec.ofNat 5 r ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
        dsimp only [argReg] at *
        rw [hs21, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr1',
          hs20, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr0,
          hs19, readReg64_advancePC, readReg64_setMem, hs18, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16,
          hs17, readReg64_advancePC, readReg64_setMem, hs16, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16,
          hs15, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr9,
          hs14, readReg64_advancePC, readReg64_setMem, hs13, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16,
          hs12, readReg64_advancePC, readReg64_setMem, hs11, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr17, writeReg64_readReg64_diff _ _ _ _ hr16,
          hs10, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr9,
          hs9, readReg64_advancePC, readReg64_setMem, hs8, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr10, hs7, readReg64_advancePC, readReg64_setMem,
          hs6, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr11,
          hs5, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr10,
          hs4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hr9,
          hs3, readReg64_advancePC, readReg64_setMem, hs2, readReg64_advancePC,
          writeReg64_readReg64_diff _ _ _ _ hr29, hs1, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
      perm := by rw [h21_mem, ← h19_mem]; exact h19_perm
      lazy := by rw [h21_mem, ← h19_mem]; exact h19_lazy
      cells := by rw [h21_mem, ← h19_mem]; exact h19_cells
      s0 := h21_s0
      s1 := h21_s1
      hdrSz := h21_hdrSz
      hdrOff := h21_hdrOff
      hdrCnt := h21_hdrCnt
      copiedLeft := h21_copiedLeft
      copiedRight := h21_copiedRight }
  refine ⟨s21, hpre, fun fFinal evsTail hwTail => ?_⟩
  have hw :=
    DWalk.step hrun0 hf0 (by simp [i0, isReturn]) (hs1_raw ▸
    DWalk.step h1_run hf1 (by simp [i1, isReturn]) (hs2_raw ▸
    DWalk.step h2_run hf2 (by simp [i2, isReturn]) (hs3_raw ▸
    DWalk.step h3_run hf3 (by simp [i3, isReturn]) (hs4_raw ▸
    DWalk.step h4_run hf4 (by simp [i4, isReturn]) (hs5_raw ▸
    DWalk.step h5_run hf5 (by simp [i5, isReturn]) (hs6_raw ▸
    DWalk.step h6_run hf6 (by simp [i6, isReturn]) (hs7_raw ▸
    DWalk.step h7_run hf7 (by simp [i7, isReturn]) (hs8_raw ▸
    DWalk.step h8_run hf8 (by simp [i8, isReturn]) (hs9_raw ▸
    DWalk.step h9_run hf9 (by simp [i9, isReturn]) (hs10_raw ▸
    DWalk.step h10_run hf10 (by simp [i10, isReturn]) (hs11_raw ▸
    DWalk.step h11_run hf11 (by simp [i11, isReturn]) (hs12_raw ▸
    DWalk.step h12_run hf12 (by simp [i12, isReturn]) (hs13_raw ▸
    DWalk.step h13_run hf13 (by simp [i13, isReturn]) (hs14_raw ▸
    DWalk.step h14_run hf14 (by simp [i14, isReturn]) (hs15_raw ▸
    DWalk.step h15_run hf15 (by simp [i15, isReturn]) (hs16_raw ▸
    DWalk.step h16_run hf16 (by simp [i16, isReturn]) (hs17_raw ▸
    DWalk.step h17_run hf17 (by simp [i17, isReturn]) (hs18_raw ▸
    DWalk.step h18_run hf18 (by simp [i18, isReturn]) (hs19_raw ▸
    DWalk.step h19_run hf19 (by simp [i19, isReturn]) (hs20_raw ▸
    DWalk.step h20_run hf20 (by simp [i20, isReturn]) (hs21_raw ▸ hwTail)))))))))))))))))))))
  rw [← hs1_raw, ← hs2_raw, ← hs3_raw, ← hs4_raw, ← hs5_raw, ← hs6_raw, ← hs7_raw,
    ← hs8_raw, ← hs9_raw, ← hs10_raw, ← hs11_raw, ← hs12_raw, ← hs13_raw, ← hs14_raw,
    ← hs15_raw, ← hs16_raw, ← hs17_raw, ← hs18_raw, ← hs19_raw, ← hs20_raw] at hw
  rw [h0_ev, h1_ev, h2_ev, h3_ev, h4_ev, h5_ev, h6_ev, h7_ev, h8_ev, h9_ev, h10_ev,
    h11_ev, h12_ev, h13_ev, h14_ev, h15_ev, h16_ev, h17_ev, h18_ev, h19_ev, h20_ev] at hw
  exact hw


private theorem eval_post_call (e : Contract.Env) (sp0 : BitVec 64) (_a : Args)
    (htext : Linkable e.textBytes) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hspEq : e.state.sp = sp0) (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (halign : sp0.toNat % 16 = 0)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (outSha : Arm64.State)
    (hout_run : outSha.status = .Running)
    (hout_pc : outSha.pc = e.base + 88#64)
    (hout_sp : outSha.sp = sp0 - 112#64)
    (hout_x0 : outSha.readReg64 (argReg 0) = 0#64)
    (hout_nv : ∀ k, 19 ≤ k → k ≤ 28 → outSha.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hout_x18 : outSha.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hout_s0 : outSha.mem.read64 (sp0 - 112#64) = e.state.readReg64 (.gpr 29#5))
    (hout_s1 : outSha.mem.read64 (sp0 - 104#64) = e.state.readReg64 (.gpr 30#5))
    (hout_perm0 : ∀ p, Within (sp0.toNat - 112) 16 p →
      outSha.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → outSha.mem.isLazyFree p = false))
    (hout_cellsImg : ∀ p, image e p → outSha.mem.cells p = e.state.mem.cells p) :
    ∃ f evsPost,
      DWalk e.prog mkEvent 0 outSha f evsPost ∧
      f.pc = e.state.readReg64 (argReg 30) ∧
      f.sp = sp0 ∧
      f.status = .Running ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      f.mem = outSha.mem ∧
      evsPost =
        [ { pc := e.base + 88#64, low := sp0 - 112#64,
            accesses := [⟨false, sp0 - 112#64, 8⟩, ⟨false, sp0 - 104#64, 8⟩], target := none },
          { pc := e.base + 92#64, low := sp0, accesses := [], target := none } ] := by
  have hcl_out : e.prog.CodeLoaded outSha.mem := by
    rw [hbaseEq]
    apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
    intro i hi
    have hlen : (Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls).code.length = 96 := by
      change (Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes))).code.length = 96
      rw [ofWords_code_length, linkedWords_length]
    have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [bv_add_toNat (by have := htext.1; rw [hlen] at hi; omega)]
    have himg : image e (e.base + BitVec.ofNat 64 i) :=
      ⟨by rw [hp]; omega, by rw [hp]; have := htext.1; rw [hlen] at hi; omega⟩
    exact hout_cellsImg _ himg
  -- i22: ldp x29, x30, [sp], #0x70
  have hf22 : e.prog.fetchMem outSha.mem outSha.pc = some i22 := by
    rw [hbaseEq, hout_pc]
    simpa using fetch_linked (immediate e.textBytes) e.base outSha.mem (by simpa [hbaseEq] using hcl_out) ⟨22, by omega⟩ i22 (dec22 (immediate e.textBytes))
  have hsp1_aligned : outSha.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [hout_sp]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hsub : (sp0 - 112#64).toNat = sp0.toNat - 112 := bv_sub_toNat (by omega)
    change ((sp0 - 112#64).toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsub]; omega
  have hcanR_s0 : outSha.mem.canRead (sp0 - 112#64) 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hw : Within (sp0.toNat - 112) 16 (sp0 - 112#64 + BitVec.ofNat 64 j) := by
      unfold Within; rw [bv_add_toNat (by have := bv_sub_toNat (k := 112) (by omega : 112 ≤ sp0.toNat); rw [this]; omega),
        bv_sub_toNat (by omega)]; omega
    have hstk : stack e (sp0 - 112#64 + BitVec.ofNat 64 j) :=
      stack_of_sub_range e hsb _ (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk).1
  have hcanR_s1 : outSha.mem.canRead (sp0 - 112#64 + 8#64) 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hadd : sp0 - 112#64 + 8#64 + BitVec.ofNat 64 j = sp0 - 112#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [hadd]
    have hw : Within (sp0.toNat - 112) 16 (sp0 - 112#64 + BitVec.ofNat 64 (8 + j)) := by
      unfold Within; rw [bv_add_toNat (by have := bv_sub_toNat (k := 112) (by omega : 112 ≤ sp0.toNat); rw [this]; omega),
        bv_sub_toNat (by omega)]; omega
    have hstk : stack e (sp0 - 112#64 + BitVec.ofNat 64 (8 + j)) :=
      stack_of_sub_range e hsb _ (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk).1
  let s23 := Arm64.execInstWithSvc Arm64.noSyscalls i22 outSha
  have hs23_def : s23 = ((((outSha.writeReg64 .sp sp0).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).advancePC) := by
    have hcr1 : outSha.mem.canRead outSha.sp 8 = true := by rw [hout_sp]; exact hcanR_s0
    have hcr2 : outSha.mem.canRead (outSha.sp + 8#64) 8 = true := by rw [hout_sp]; exact hcanR_s1
    dsimp only [s23, i22]
    rw [exec_ldp_sp_post_x64 29#5 30#5 0x70#64 outSha hsp1_aligned hcr1 hcr2,
      hout_sp, hout_s0, show sp0 - 112#64 + 8#64 = sp0 - 104#64 from by bv_omega,
      hout_s1, bv_sub112_add112 sp0]
  have h22_run : s23.status = .Running := by rw [hs23_def]; exact hout_run
  have h22_pc : s23.pc = e.base + 92#64 := by
    rw [hs23_def, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, hout_pc, BitVec.add_assoc]; rfl
  have h22_sp : s23.sp = sp0 := by
    rw [hs23_def, sp_advancePC]; simp [State.writeReg64, RegFile.write]
  have h22_mem : s23.mem = outSha.mem := by rw [hs23_def]; rfl
  have h22_ev : mkEvent i22 outSha =
      { pc := e.base + 88#64, low := sp0 - 112#64,
        accesses := [⟨false, sp0 - 112#64, 8⟩, ⟨false, sp0 - 104#64, 8⟩], target := none } := by
    simp [mkEvent, i22, dataAccesses, Arm64.evalAddrMode, hout_pc, hout_sp, Arm64.MemWidth.bytes]
    bv_omega
  -- i23: ret x30
  have hcl23 : e.prog.CodeLoaded s23.mem := by rw [h22_mem]; exact hcl_out
  have hf23 : e.prog.fetchMem s23.mem s23.pc = some i23 := by
    rw [hbaseEq, h22_pc]
    simpa using fetch_linked (immediate e.textBytes) e.base s23.mem (by simpa [hbaseEq] using hcl23) ⟨23, by omega⟩ i23 (dec23 (immediate e.textBytes))
  let f := Arm64.execInstWithSvc Arm64.noSyscalls i23 s23
  have hf_def : f = s23.setPC (e.state.readReg64 (.gpr 30#5)) := by
    dsimp only [f, i23, Arm64.execInstWithSvc]
    have hx30 : s23.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs23_def, readReg64_advancePC]
      exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hx30]
  have h23_ev : mkEvent i23 s23 =
      { pc := e.base + 92#64, low := sp0, accesses := [], target := none } := by
    simp [mkEvent, i23, dataAccesses, h22_pc, h22_sp]
  have hwLast : DWalk e.prog mkEvent 0 s23 f [mkEvent i23 s23] := by
    have hf_eval : e.prog.evalInst i23 s23 = f := rfl
    rw [← hf_eval]
    exact DWalk.last h22_run hf23 rfl (by rw [hf_eval, hf_def]; exact h22_run)
  have hwPost : DWalk e.prog mkEvent 0 outSha f [mkEvent i22 outSha, mkEvent i23 s23] :=
    .step hout_run hf22 (by simp [i22, isReturn]) hwLast
  rw [h22_ev, h23_ev] at hwPost
  refine ⟨f, _, hwPost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hf_def]; rfl
  · rw [hf_def]; exact h22_sp
  · rw [hf_def]; exact h22_run
  · rw [hf_def, readReg64_setPC, hs23_def, readReg64_advancePC]
    change (((outSha.writeReg64 .sp sp0).writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = 0#64
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp]
    exact hout_x0
  · intro k hk1 hk2
    rw [hf_def, readReg64_setPC, hs23_def, readReg64_advancePC]
    dsimp only [argReg] at *
    by_cases hk29 : k = 29
    · subst hk29; rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [writeReg64_readReg64_diff _ _ _ _ hne30, writeReg64_readReg64_diff _ _ _ _ hne29,
        readReg64_writeReg64_sp]
      exact hout_nv k hk1 (by omega)
  · rw [hf_def, readReg64_setPC, hs23_def, readReg64_advancePC]
    dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp]
    exact hout_x18
  · rw [hf_def]; exact h22_mem


private theorem perm_write16' (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16) :
    (m.write16 a v).perm p = m.perm p := by
  unfold Arm64.Memory.write16; simp only [perm_write8]

private theorem isLazyFree_write16_false' (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 16)
    (h : m.isLazyFree p = false) : (m.write16 a v).isLazyFree p = false := by
  unfold Arm64.Memory.write16
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)

private theorem perm_write32' (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32) :
    (m.write32 a v).perm p = m.perm p := by
  unfold Arm64.Memory.write32; simp only [perm_write8]

private theorem isLazyFree_write32_false' (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 32)
    (h : m.isLazyFree p = false) : (m.write32 a v).isLazyFree p = false := by
  unfold Arm64.Memory.write32
  exact isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _
    (isLazyFree_write8_false _ _ _ _ (isLazyFree_write8_false _ _ _ _ h)))

private theorem perm_writeSized' (m : Arm64.Memory) (sz : Arm64.MemWidth) (a p : BitVec 64) (v : BitVec 64) :
    (m.writeSized sz a v).perm p = m.perm p := by
  cases sz <;> simp only [Arm64.Memory.writeSized, perm_write8, perm_write16', perm_write32', perm_write64]

private theorem isLazyFree_writeSized_false' (m : Arm64.Memory) (sz : Arm64.MemWidth)
    (a p : BitVec 64) (v : BitVec 64) (h : m.isLazyFree p = false) :
    (m.writeSized sz a v).isLazyFree p = false := by
  cases sz <;> simp only [Arm64.Memory.writeSized]
  · exact isLazyFree_write8_false _ _ _ _ h
  · exact isLazyFree_write16_false' _ _ _ _ h
  · exact isLazyFree_write32_false' _ _ _ _ h
  · exact isLazyFree_write64_false _ _ _ _ h

private theorem permitted_perm_lazy (inst : Arm64.Instr)
    (hperm : Crypto.ARM64.Imported.permittedInstruction inst = true) (s : Arm64.State) :
    (∀ p, (Arm64.execInstWithSvc Arm64.noSyscalls inst s).mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false →
      (Arm64.execInstWithSvc Arm64.noSyscalls inst s).mem.isLazyFree p = false) := by
  cases inst
  all_goals
    try (simp [Crypto.ARM64.Imported.permittedInstruction] at hperm; done)
  case cbz w isNonZero rt offset =>
    dsimp only [Arm64.execInstWithSvc]
    cases isNonZero <;> cases (s.readReg w rt == 0#64) <;> exact ⟨fun _ => rfl, fun _ hp => hp⟩
  case ldr w sz signed rt addr =>
    dsimp only [Arm64.execInstWithSvc, Arm64.execLdr]
    split_ifs <;> try exact ⟨fun _ => rfl, fun _ hp => hp⟩
    cases (Arm64.evalAddrMode s addr).2 <;> exact ⟨fun _ => rfl, fun _ hp => hp⟩
  case ldp rw wb rt1 rt2 addr =>
    dsimp only [Arm64.execInstWithSvc, Arm64.execLdp]
    split_ifs <;> try exact ⟨fun _ => rfl, fun _ hp => hp⟩
    all_goals
      cases (Arm64.evalAddrMode s addr).2 <;> cases rw <;>
        exact ⟨fun _ => by dsimp only [Arm64.State.writeReg, Arm64.State.advancePC]; rfl,
               fun _ hp => by dsimp only [Arm64.State.writeReg, Arm64.State.advancePC]; exact hp⟩
  case str sz rt addr =>
    dsimp only [Arm64.execInstWithSvc, Arm64.execStr]
    split_ifs <;> try exact ⟨fun _ => rfl, fun _ hp => hp⟩
    cases (Arm64.evalAddrMode s addr).2 <;>
      exact ⟨fun p => by simp only [Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.writeReg64, perm_writeSized'],
             fun p hp => by simp only [Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.writeReg64]; exact isLazyFree_writeSized_false' _ _ _ _ _ hp⟩
  case stp w rt1 rt2 addr =>
    dsimp only [Arm64.execInstWithSvc, Arm64.execStp]
    split_ifs <;> try exact ⟨fun _ => rfl, fun _ hp => hp⟩
    cases (Arm64.evalAddrMode s addr).2 <;>
      exact ⟨fun p => by simp only [Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.writeReg64, perm_writeSized'],
             fun p hp => by simp only [Arm64.State.setMem, Arm64.State.advancePC, Arm64.State.writeReg64]; exact isLazyFree_writeSized_false' _ _ _ _ _ (isLazyFree_writeSized_false' _ _ _ _ _ hp)⟩
  all_goals
    dsimp only [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
      Arm64.execAddSubExt, Arm64.execDataProc1]
  all_goals
    repeat split
  all_goals
    exact ⟨fun _ => rfl, fun _ hp => hp⟩

private theorem runWords_perm_lazy : ∀ (words : List (BitVec 32)) (s out : Arm64.State),
    Crypto.ARM64.Imported.PermittedWords words →
    Crypto.ARM64.Imported.runWords words s = some out →
    (∀ p, out.mem.perm p = s.mem.perm p) ∧
    (∀ p, s.mem.isLazyFree p = false → out.mem.isLazyFree p = false)
  | [], s, out, _, h => by
    simp only [Crypto.ARM64.Imported.runWords, Option.some.injEq] at h
    subst h; exact ⟨fun _ => rfl, fun _ hp => hp⟩
  | w :: rest, s, out, hperm, hrun => by
    simp only [Crypto.ARM64.Imported.runWords] at hrun
    cases hdec : Arm64.decode w with
    | none => simp [hdec] at hrun
    | some inst =>
      simp only [hdec, Option.bind_some] at hrun
      have hall := hperm w (by simp) inst hdec
      have hstep := permitted_perm_lazy inst hall s
      have hrest := runWords_perm_lazy rest (Arm64.execInstWithSvc Arm64.noSyscalls inst s) out
        (fun w' hw' i' hi' => hperm w' (by simp [hw']) i' hi') hrun
      exact ⟨fun p => (hrest.1 p).trans (hstep.1 p), fun p hp => hrest.2 p (hstep.2 p hp)⟩

private theorem eval_call_and_post (e : Contract.Env) (sp0 : BitVec 64) (a : Args)
    (m : Lantern.Reference.Memory)
    (halign : sp0.toNat % 16 = 0) (hspEq : e.state.sp = sp0)
    (htext : Linkable e.textBytes) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (hdig8 : a.out % 8 = 0) (hdigFits : Fits a.out 32)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (immediate e.textBytes)) [] Arm64.noSyscalls)
    (hshaCl0 : (Crypto.ARM64.Imported.program (shaEntry e)).CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬readable m a p ∧ ¬writable m a p)
    (hdatApart : ∀ p, writable m a p → ¬image e p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hwrtPerm : ∀ p, writable m a p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (sEnd : Arm64.State) (hpost : PreState e sp0 a m sEnd) :
    ∃ f evsMid evsSha evsPost outSha obsActual sSha,
      DWalk e.prog mkEvent 0 sEnd f (evsMid ++ evsSha ++ evsPost) ∧
      evsMid = [{ pc := e.base + 84#64, low := sp0 - 112#64, accesses := [], target := some (shaEntry e) }] ∧
      evsSha = obsActual.map obsToEvent ∧
      evsSha.length ≤ 512 + 4000 * ((64 + 8) / 64 + 1) ∧
      evsPost =
        [ { pc := e.base + 88#64, low := sp0 - 112#64,
            accesses := [⟨false, sp0 - 112#64, 8⟩, ⟨false, sp0 - 104#64, 8⟩], target := none },
          { pc := e.base + 92#64, low := sp0, accesses := [], target := none } ] ∧
      f.pc = e.state.readReg64 (argReg 30) ∧
      f.sp = sp0 ∧
      f.status = .Running ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      HoldsBytes (fun p => f.mem.read8 p) a.out (hashPairDigest m a) ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      (∀ p, ¬Within a.out 32 p → ¬stack e p → f.mem.read8 p = e.state.mem.read8 p) ∧
      (∀ ev ∈ evsSha, ev.target = none ∧
        (∀ acc ∈ ev.accesses, ∀ i, i < acc.bytes →
          if acc.write then
            Within a.out 32 (acc.address + BitVec.ofNat 64 i) ∨
            stack e (acc.address + BitVec.ofNat 64 i)
          else
            stack e (acc.address + BitVec.ofNat 64 i) ∨
            image e (acc.address + BitVec.ofNat 64 i)) ∧
        (sp0 - ev.low).toNat ≤ 528) ∧
      Crypto.ARM64.Imported.CallInputs (shaEntry e) sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
      sSha.pc = shaEntry e ∧
      sSha.sp = sp0 - 112#64 ∧
      sSha.readReg64 .x0 = sp0 - 88#64 ∧
      sSha.readReg64 .x1 = addr a.out ∧
      sSha.readReg64 .x30 = e.base + 88#64 ∧
      sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
      Crypto.ARM64.Imported.runWordsObserved
        (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size)) sSha =
        some (outSha, obsActual) := by
  let shaBase := shaEntry e
  have hcl_s : e.prog.CodeLoaded sEnd.mem :=
    callerLoaded_of_stack_preserved e sEnd.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom)
      (by rw [hspEq]; exact hpost.cells)
  have hf21 : e.prog.fetchMem sEnd.mem sEnd.pc = some (i21 e) := by
    rw [hbaseEq, hpost.pc]
    simpa using fetch_linked (immediate e.textBytes) e.base sEnd.mem (by simpa [hbaseEq] using hcl_s) ⟨21, by omega⟩ (i21 e) (dec21 e)
  let sSha := Arm64.execInstWithSvc Arm64.noSyscalls (i21 e) sEnd
  have hsSha_def : sSha = (sEnd.writeReg64 .x30 (e.base + 88#64)).setPC shaBase := by
    dsimp only [sSha, i21, shaBase, Arm64.execInstWithSvc]
    rw [hpost.pc, blTarget e htext]
    simp [BitVec.add_assoc, show (84#64 + 4#64 : BitVec 64) = 88#64 from rfl]
  have hsSha_run : sSha.status = .Running := by rw [hsSha_def]; exact hpost.run
  have hsSha_pc : sSha.pc = shaBase := by rw [hsSha_def]; rfl
  have hsSha_sp : sSha.sp = sp0 - 112#64 := by rw [hsSha_def]; exact hpost.sp
  have hsSha_mem : sSha.mem = sEnd.mem := by rw [hsSha_def]; rfl
  have hsSha_x0 : sSha.readReg64 .x0 = sp0 - 88#64 := by
    rw [hsSha_def, readReg64_setPC]; change (sEnd.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hpost.x0
  have hsSha_x1 : sSha.readReg64 .x1 = addr a.out := by
    rw [hsSha_def, readReg64_setPC]; change (sEnd.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hpost.x1
  have hsSha_x30 : sSha.readReg64 .x30 = e.base + 88#64 := by
    rw [hsSha_def, readReg64_setPC]; change (sEnd.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5) = _
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have h21_ev : mkEvent (i21 e) sEnd =
      { pc := e.base + 84#64, low := sp0 - 112#64, accesses := [], target := some shaBase } := by
    simp [mkEvent, i21, dataAccesses, hpost.pc, hpost.sp, shaBase, blTarget e htext]
  -- ByteList view at inAddr := sp0.toNat - 88
  let inAddr := sp0.toNat - 88
  let mSha : Lantern.Reference.Memory := fun p => sSha.mem.read8 p
  have hinAddr_eq : addr inAddr = sp0 - 88#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [addr, BitVec.toNat_ofNat, bv_sub_toNat (by omega), Nat.mod_eq_of_lt (by have := sp0.isLt; omega)]
  have hmSha_u64 : ∀ off v, off ≤ 16 → sSha.mem.read64 (sp0 - BitVec.ofNat 64 (88 - off)) = BitVec.ofNat 64 v →
      v < 2 ^ 64 → u64At mSha (inAddr + off) = v := by
    intro off v hoff hrd hv
    have hfit : Fits (inAddr + off) 8 := by unfold Fits; dsimp [inAddr]; have := sp0.isLt; omega
    have ha : addr (inAddr + off) = sp0 - BitVec.ofNat 64 (88 - off) := by
      rw [← addr_add_nat_eq, hinAddr_eq]; bv_omega
    have h1 := read64_toNat_eq_u64At sSha.mem mSha (fun _ => rfl) (inAddr + off)
    rw [ha, hrd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h1
    exact h1.symm
  have hs2_val : sSha.mem.read64 (addr inAddr) = 88#64 := by
    rw [hinAddr_eq, hsSha_mem]; exact hpost.hdrSz
  have hs3_val : sSha.mem.read64 (addr (inAddr + 8)) = 24#64 := by
    rw [← addr_add_nat_eq, hinAddr_eq, hsSha_mem, show sp0 - 88#64 + 8#64 = sp0 - 80#64 from by bv_omega]; exact hpost.hdrOff
  have hs4_val : sSha.mem.read64 (addr (inAddr + 16)) = 64#64 := by
    rw [← addr_add_nat_eq, hinAddr_eq, hsSha_mem, show sp0 - 88#64 + 16#64 = sp0 - 72#64 from by bv_omega]; exact hpost.hdrCnt
  have hListSz : listSize mSha inAddr = 88 := by
    unfold listSize; apply hmSha_u64 0 88 (by omega) _ (by omega)
    rw [← hinAddr_eq]; exact hs2_val
  have hListOff : listOffset mSha inAddr = 24 := by
    unfold listOffset; apply hmSha_u64 8 24 (by omega) _ (by omega)
    rw [show sp0 - BitVec.ofNat 64 (88 - 8) = sp0 - 80#64 from by bv_omega, hsSha_mem]; exact hpost.hdrOff
  have hListCnt : listCount mSha inAddr = 64 := by
    unfold listCount; apply hmSha_u64 16 64 (by omega) _ (by omega)
    rw [show sp0 - BitVec.ofNat 64 (88 - 16) = sp0 - 72#64 from by bv_omega, hsSha_mem]; exact hpost.hdrCnt
  have hhdr : ByteListHeader mSha inAddr :=
    ⟨by dsimp [inAddr]; omega, by rw [hListOff], by rw [hListOff],
     by rw [hListOff, hListCnt, hListSz],
     by unfold Fits; rw [hListSz]; dsimp [inAddr]; omega⟩
  have hwf : (byteListAt mSha inAddr).WellFormed := byteListAt_wellFormed mSha inAddr hhdr
  have hbytesSz : (byteListAt mSha inAddr).bytes.size = 64 := by
    rw [byteListAt_bytes, byteListBytes, bytesAt_size, hListCnt]
  have h64_eq_L : ∀ j, addr (inAddr + (24 + j)) = sp0 - 64#64 + BitVec.ofNat 64 j := fun j => by
    rw [← addr_add_nat_eq, hinAddr_eq]; bv_omega
  have h64_eq_R : ∀ j, addr (inAddr + (24 + (32 + j))) = sp0 - 32#64 + BitVec.ofNat 64 j := fun j => by
    rw [← addr_add_nat_eq, hinAddr_eq]; bv_omega
  have hbuf_L : ∀ i < 32, mSha (addr (inAddr + 24 + i)) = m (addr (a.left + i)) := fun i hi => by
    dsimp only [mSha]; rw [Nat.add_assoc, h64_eq_L i, hsSha_mem]; exact hpost.copiedLeft i hi
  have hbuf_R : ∀ i < 32, mSha (addr (inAddr + 24 + 32 + i)) = m (addr (a.right + i)) := fun i hi => by
    dsimp only [mSha]; rw [Nat.add_assoc, Nat.add_assoc, h64_eq_R i, hsSha_mem]; exact hpost.copiedRight i hi
  have hbytesEq : (byteListAt mSha inAddr).bytes = bytesAt m a.left 32 ++ bytesAt m a.right 32 := by
    rw [byteListAt_bytes]
    exact byteListBytes_eq_concat m mSha inAddr a.left a.right hListOff hListCnt hbuf_L hbuf_R
  have hsSha_shaCl : (Crypto.ARM64.Imported.program shaBase).CodeLoaded sSha.mem :=
    shaLoaded_of_stack_preserved e sSha.mem htext hplaced hshaCl0 (fun p hp => (hstkApart p hp).1)
      hsb (by rw [hspEq]; exact hroom) (by rw [hspEq, hsSha_mem]; exact hpost.cells)
  have hsp1_nat : sSha.sp.toNat = sp0.toNat - 112 := by rw [hsSha_sp, bv_sub_toNat (by omega)]
  have hsha_nat : shaBase.toNat = e.base.toNat + (e.textBytes - 896) := by
    dsimp only [shaBase, shaEntry]; rw [bv_add_toNat (by omega)]
  have hdigNat : (addr a.out).toNat = a.out := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdigFits; omega)]
  have hx0_nat : (sSha.readReg64 .x0).toNat = sp0.toNat - 88 := by
    rw [hsSha_x0, bv_sub_toNat (by omega)]
  have hin_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha 88) := by
    intro p ⟨ho, hi⟩
    have hdig : writable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
      rw [hx0_nat] at hi
      exact stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    exact (hstkApart p hstk).2.2 hdig
  have hstk_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerStack sSha) := by
    intro p ⟨ho, hs⟩
    have hdig : writable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
      rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
      exact stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    exact (hstkApart p hstk).2.2 hdig
  have hout_disj_img : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨ho, hi⟩
    have hdig : writable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    exact hdatApart p hdig (shaBase_image e htext hplaced p hi)
  have hstk_disj_in : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha 88) := by
    intro p ⟨hs, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
    dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
    rw [hx0_nat] at hi
    rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
    omega
  have hstk_disj_img : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨hs, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
    rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
    exact (hstkApart p (stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega))).1
      (shaBase_image e htext hplaced p hi)
  have hInR : ∀ p, (Crypto.ARM64.Imported.callerInput sSha 88).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [hx0_nat] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canRead1_of_perm_eq p (hpost.perm p) (hpost.lazy p) (hstkPerm p hstk).1
  have hStkR : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canRead1_of_perm_eq p (hpost.perm p) (hpost.lazy p) (hstkPerm p hstk).1
  have hStkW : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canWrite1_of_perm_eq p (hpost.perm p) (hstkPerm p hstk).2
  have hOutW : ∀ p, (Crypto.ARM64.Imported.callerOutput sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_x1, hdigNat] at hp
    rw [hsSha_mem]
    exact canWrite1_of_perm_eq p (hpost.perm p) (hwrtPerm p hp).2
  have hentrySha : Crypto.ARM64.Imported.CallerEntry shaBase sSha (byteListAt mSha inAddr) 88 :=
    { layout := hwf
      size64 := by rw [byteListAt_size, hListSz]; omega
      accessible := by rw [byteListAt_size, hListSz]
      headerFits := by omega
      length := by rw [hbytesSz]; omega
      messageAligned := by rw [hx0_nat]; omega
      digestAligned := by rw [hsSha_x1, hdigNat]; exact hdig8
      stackAligned := by rw [hsp1_nat]; omega
      stackAvailable := by rw [hsp1_nat]; omega
      inputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerInput]; rw [hx0_nat]; omega
      outputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerOutput]; rw [hsSha_x1, hdigNat]; unfold Fits at hdigFits; exact hdigFits
      stackValid := by
        dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack]
        rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
      imageValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerImage]; rw [hsha_nat]; have := htext.1; omega
      outputInput := hin_disj_out
      outputStack := hstk_disj_out
      outputImage := hout_disj_img
      stackInput := hstk_disj_in
      stackImage := hstk_disj_img
      inputRead := hInR
      stackRead := hStkR
      stackWrite := hStkW
      outputWrite := hOutW
      sizeValue := by rw [hsSha_x0, ← hinAddr_eq, hs2_val, byteListAt_size, hListSz]
      offsetValue := by
        have h8 : sSha.readReg64 .x0 + 8#64 = addr (inAddr + 8) := by
          rw [hsSha_x0, ← hinAddr_eq, ← addr_add_nat_eq]
        rw [h8, hs3_val, byteListAt_offset, hListOff]
      countValue := by
        have h16 : sSha.readReg64 .x0 + 16#64 = addr (inAddr + 16) := by
          rw [hsSha_x0, ← hinAddr_eq, ← addr_add_nat_eq]
        rw [h16, hs4_val, hbytesSz]
      bytes := fun i => by
        have hadd : sSha.readReg64 .x0 + BitVec.ofNat 64 ((byteListAt mSha inAddr).offset + i.val) =
            addr (inAddr + 24 + i.val) := by
          rw [hsSha_x0, ← hinAddr_eq, byteListAt_offset, hListOff, addr_add_nat_eq, Nat.add_assoc]
        rw [hadd]
        have hi : i.val < 64 := by simpa [hbytesSz] using i.isLt
        have hbl : (byteListAt mSha inAddr).bytes = bytesAt mSha (inAddr + 24) 64 := by
          rw [byteListAt_bytes, byteListBytes, hListOff, hListCnt]
        have h1 : (byteListAt mSha inAddr).bytes.get! i.val = byteAt mSha (inAddr + 24 + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hbl]
          exact bytesAt_get!_local mSha (inAddr + 24) 64 i.val hi
        rw [h1]; rfl
      pc := hsSha_pc
      running := hsSha_run
      loaded := hsSha_shaCl }
  -- Call CryptoCall.sha256_call
  have hfetch_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.fetchMem u.mem u.pc = some i := fun u i hf => by
    rw [hbaseEq, fetchMem_ofWords_eq e.base shaBase (linkedWords (immediate e.textBytes)) Crypto.ARM64.imageWords.toList
      [] [("crypto_sha256", shaBase)] Arm64.noSyscalls Arm64.noSyscalls]
    exact hf
  have heval_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.evalInst i u = (Crypto.ARM64.Imported.program shaBase).evalInst i u := fun u i _ => by
    rw [hbaseEq]; rfl
  obtain ⟨outSha, evsSha, resSha⟩ := sha256_call hfetch_lift heval_lift hsSha_x1 (by rw [← byteListAt_bytes, hbytesSz]; omega) hentrySha
  have ciActual : Crypto.ARM64.Imported.CallInputs shaBase sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) := by
    rw [← hbytesEq]; exact Crypto.ARM64.Imported.caller_entry_inputs _ _ _ _ hentrySha
  obtain ⟨out2, exec2, path2, _, _, _, _, _, hrun2, _⟩ :=
    Crypto.ARM64.Imported.whole_call_sha256_staticPath shaBase sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) ciActual
  obtain ⟨obsActual, hobsActual⟩ :=
    Crypto.ARM64.Imported.runWords_observed _ sSha out2 exec2
  have hwalk2_raw : DWalk (Crypto.ARM64.Imported.program shaBase) mkEvent 0 sSha out2 (obsActual.map obsToEvent) :=
    dwalk_of_runWordsObserved shaBase
      (Crypto.ARM64.Imported.wholeCallBeforeReturnCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size))
      Crypto.ARM64.imageWords[150]! .x30 sSha out2 obsActual
      Crypto.ARM64.Imported.final_return_decode
      (Crypto.ARM64.Imported.whole_call_without_return _).2
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; exact Crypto.ARM64.Imported.whole_call_permitted _)
      hsSha_shaCl
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; exact hobsActual)
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; exact path2)
      hrun2
  have hwalk2 : DWalk e.prog mkEvent 0 sSha out2 (obsActual.map obsToEvent) :=
    dwalk_transfer hfetch_lift heval_lift hwalk2_raw
  obtain ⟨hout_eq, hevs_eq⟩ := DWalk.unique resSha.dwalk hwalk2
  subst hout_eq
  -- Set up PermissionViewInputs & sha256_logical_safe
  let authSha : Crypto.Baseline.Authority :=
    ⟨fun p => sSha.mem.canRead p 1 = true,
     fun p => sSha.mem.canWrite p 1 = true,
     fun p => sSha.mem.canExec p 1 = true⟩
  have hpvEntry : Crypto.ARM64.Imported.PermissionViewInputs shaBase sSha (byteListAt mSha inAddr) 88 authSha :=
    { layout := hentrySha.layout
      size64 := hentrySha.size64
      accessible := hentrySha.accessible
      headerFits := hentrySha.headerFits
      length := hentrySha.length
      messageAligned := hentrySha.messageAligned
      digestAligned := hentrySha.digestAligned
      stackAligned := hentrySha.stackAligned
      stackAvailable := hentrySha.stackAvailable
      inputValid := hentrySha.inputValid
      outputValid := hentrySha.outputValid
      stackValid := hentrySha.stackValid
      imageValid := hentrySha.imageValid
      outputInput := hentrySha.outputInput
      outputStack := hentrySha.outputStack
      outputImage := hentrySha.outputImage
      stackInput := hentrySha.stackInput
      stackImage := hentrySha.stackImage
      inputAccessible := fun p hp => hInR p hp
      headerRead := fun p hp => hInR p (by
        dsimp only [Crypto.ARM64.Imported.callerHeader, Crypto.Baseline.Region.Contains] at hp
        dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains]
        exact ⟨hp.1, by omega⟩)
      payloadRead := fun p hp => hInR p (by
        dsimp only [Crypto.ARM64.Imported.callerPayload, Crypto.Baseline.Region.Contains] at hp
        rw [byteListAt_offset, hListOff, hbytesSz,
          bv_add_toNat (by rw [hx0_nat]; omega)] at hp
        dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains]
        exact ⟨by omega, by omega⟩)
      stackRead := hStkR
      stackWrite := hStkW
      outputWrite := hOutW
      imageRead := fun p hp => by
        have hsSha_cl := hsSha_shaCl
        rw [Arm64.Program.CodeLoaded] at hsSha_cl
        obtain ⟨hal, hfit, hbytes⟩ := hsSha_cl
        have hlen : (Crypto.ARM64.Imported.program shaBase).code.length = 896 :=
          Crypto.ARM64.Imported.program_code_length _
        dsimp only [Crypto.ARM64.Imported.callerImage, Crypto.Baseline.Region.Contains] at hp
        have hp_off : p = shaBase + BitVec.ofNat 64 (p.toNat - shaBase.toNat) := by
          apply BitVec.eq_of_toNat_eq; rw [bv_add_toNat (by omega)]; omega
        have hi : p.toNat - shaBase.toNat < (Crypto.ARM64.Imported.program shaBase).code.length := by
          rw [hlen]; omega
        have hperm := hbytes (p.toNat - shaBase.toNat) hi
        have hpb : (Crypto.ARM64.Imported.program shaBase).base = shaBase := rfl
        rw [hpb, ← hp_off] at hperm
        dsimp only [authSha]; simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, hperm.2.1, hperm.2.2, Perm.rx]
      imageExec := fun p hp => by
        have hsSha_cl := hsSha_shaCl
        rw [Arm64.Program.CodeLoaded] at hsSha_cl
        obtain ⟨hal, hfit, hbytes⟩ := hsSha_cl
        have hlen : (Crypto.ARM64.Imported.program shaBase).code.length = 896 :=
          Crypto.ARM64.Imported.program_code_length _
        dsimp only [Crypto.ARM64.Imported.callerImage, Crypto.Baseline.Region.Contains] at hp
        have hp_off : p = shaBase + BitVec.ofNat 64 (p.toNat - shaBase.toNat) := by
          apply BitVec.eq_of_toNat_eq; rw [bv_add_toNat (by omega)]; omega
        have hi : p.toNat - shaBase.toNat < (Crypto.ARM64.Imported.program shaBase).code.length := by
          rw [hlen]; omega
        have hperm := hbytes (p.toNat - shaBase.toNat) hi
        have hpb : (Crypto.ARM64.Imported.program shaBase).base = shaBase := rfl
        rw [hpb, ← hp_off] at hperm
        dsimp only [authSha]; simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, hperm.2.1, Perm.rx]
      sizeValue := hentrySha.sizeValue
      offsetValue := hentrySha.offsetValue
      countValue := hentrySha.countValue
      bytes := hentrySha.bytes
      pc := hentrySha.pc
      running := hentrySha.running
      codeAligned := by have hsSha_cl := hsSha_shaCl; rw [Arm64.Program.CodeLoaded] at hsSha_cl; exact hsSha_cl.1
      codeBytes := fun i hi => by
        have hsSha_cl := hsSha_shaCl; rw [Arm64.Program.CodeLoaded] at hsSha_cl
        exact (hsSha_cl.2.2 i hi).1 }
  obtain ⟨outLog, obsLog, logRes⟩ :=
    Crypto.ARM64.Imported.sha256_logical_safe shaBase sSha (byteListAt mSha inAddr) 88 authSha hpvEntry
  have ciLog := Crypto.ARM64.Imported.permission_view_inputs shaBase sSha (byteListAt mSha inAddr) 88 authSha hpvEntry
  have hpubSelf : Crypto.ARM64.Imported.SamePublicCall sSha (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha inAddr)) :=
    { input := rfl, output := rfl, stack := rfl, link := rfl,
      offset := by rw [Crypto.ARM64.Imported.logicalState, Crypto.ARM64.Imported.logicalMemory_read64]; rfl }
  obtain ⟨hobs_eq_log, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal shaBase sSha
      (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha inAddr))
      (bytesAt m a.left 32 ++ bytesAt m a.right 32) (byteListAt mSha inAddr).bytes
      ciActual ciLog hpubSelf (by rw [hbytesEq]) outSha outLog obsActual obsLog
      hobsActual logRes.observed
  have hout_frame_outside : ∀ p, ¬Within (sp0.toNat - 528) 416 p → ¬Within a.out 32 p →
      outSha.mem.cells p = sEnd.mem.cells p := by
    intro p hns hnd
    have hge : 416 ≤ (p - Crypto.ARM64.Imported.entryStack sSha).toNat := by
      rw [Crypto.ARM64.Imported.entryStack, hsSha_sp]
      have h1 : (sp0 - 112#64 - 416#64).toNat = sp0.toNat - 528 := by
        rw [bv_sub_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      exact addr_sub_outside (a := sp0 - 112#64 - 416#64) (len := 416) (by rw [h1]; omega) (by rw [h1]; exact hns)
    have hdisj : 32 ≤ (p - addr a.out).toNat :=
      addr_sub_outside (a := addr a.out) (len := 32)
        (by rw [hdigNat]; unfold Fits at hdigFits; exact hdigFits)
        (by rw [hdigNat]; exact hnd)
    rw [← hsSha_mem]
    exact resSha.frame p hge hdisj
  have hout_s0 : outSha.mem.read64 (sp0 - 112#64) = e.state.readReg64 (.gpr 29#5) := by
    rw [← hpost.s0]; apply read64_of_cells_eq; intro j hj
    have hstk : stack e (sp0 - 112#64 + BitVec.ofNat 64 j) := by
      apply stack_of_sub_range e hsb
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    have hns : ¬Within (sp0.toNat - 528) 416 (sp0 - 112#64 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within] at h
      rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at h; omega
    have hfc := hout_frame_outside _ hns (hstkApart _ hstk).2.2
    simp [hfc]
  have hout_s1 : outSha.mem.read64 (sp0 - 104#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [← hpost.s1]; apply read64_of_cells_eq; intro j hj
    have hstk : stack e (sp0 - 104#64 + BitVec.ofNat 64 j) := by
      apply stack_of_sub_range e hsb
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    have hns : ¬Within (sp0.toNat - 528) 416 (sp0 - 104#64 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within] at h
      rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at h; omega
    have hfc := hout_frame_outside _ hns (hstkApart _ hstk).2.2
    simp [hfc]
  have hout_perm0 : ∀ p, Within (sp0.toNat - 112) 16 p →
      outSha.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → outSha.mem.isLazyFree p = false) := by
    intro p hp
    have hp1' := hp.1; have hp2' := hp.2
    have hstk : stack e p := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    have hfc := hout_frame_outside p (fun h => by have := h.1; have := h.2; omega) (hstkApart p hstk).2.2
    have hp1 : outSha.mem.perm p = sEnd.mem.perm p := by simp [Arm64.Memory.perm, hfc]
    have hl1 : outSha.mem.isLazyFree p = sEnd.mem.isLazyFree p := by simp [Arm64.Memory.isLazyFree, hfc]
    exact ⟨hp1.trans (hpost.perm p), fun hlf => hl1.trans (hpost.lazy p hlf)⟩
  have hout_cellsImg : ∀ p, image e p → outSha.mem.cells p = e.state.mem.cells p := by
    intro p hp
    have hns : ¬Within (sp0.toNat - 528) 416 p := fun h =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))).1 hp
    have hnd : ¬Within a.out 32 p := fun h => hdatApart p h hp
    have hnot112 : ¬Within (sp0.toNat - 112) 112 p := fun h =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))).1 hp
    exact (hout_frame_outside p hns hnd).trans (hpost.cells p hnot112)
  have hout_nv : ∀ k, 19 ≤ k → k ≤ 28 → outSha.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h1 := resSha.calleeSaved k hk1 (by omega)
    have hs : sSha.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      rw [hsSha_def, readReg64_setPC]
      dsimp only [argReg] at *
      have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [writeReg64_readReg64_diff _ _ _ _ hk30]
      exact hpost.nv k (by omega) hk2
    exact h1.trans hs
  have hout_x18 : outSha.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have h1 := resSha.x18
    rw [hsSha_def, readReg64_setPC] at h1
    dsimp only [argReg] at h1 ⊢
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)] at h1
    exact h1.trans (hpost.nv 18 (by omega) (by omega))
  have hout_pc : outSha.pc = e.base + 88#64 := by
    rw [resSha.pc, show argReg 30 = .x30 from rfl, hsSha_x30]
  obtain ⟨f, evsPost, hwPost, hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hf_mem, hevsPost⟩ :=
    eval_post_call e sp0 a htext hplaced hspEq hroom hsb halign hcl0 hbaseEq hstkPerm outSha
      resSha.running hout_pc (resSha.sp.trans hsSha_sp) resSha.status hout_nv hout_x18 hout_s0 hout_s1 hout_perm0 hout_cellsImg
  have he21 : e.prog.evalInst (i21 e) sEnd = sSha := by rw [hbaseEq]; rfl
  have hcomb : DWalk e.prog mkEvent 1 sSha f (evsSha ++ evsPost) :=
    dwalk_bind0 resSha.dwalk hwPost
  have hd21 : depthAfter (i21 e) 0 = 1 := depthAfter_call 0 (by simp [i21, isCall])
  have hwMidSha : DWalk e.prog mkEvent 0 sEnd f ([mkEvent (i21 e) sEnd] ++ (evsSha ++ evsPost)) :=
    .step hpost.run hf21 (by simp [i21, isReturn]) (by rw [he21, hd21]; exact hcomb)
  rw [h21_ev, ← List.append_assoc] at hwMidSha
  have hdigest_f : HoldsBytes (fun p => f.mem.read8 p) a.out (hashPairDigest m a) := by
    rw [hf_mem, hashPairDigest_eq_sha256]
    have hd := resSha.digest
    rw [← byteListAt_bytes, hbytesEq] at hd; exact hd
  have hunchanged_f : ∀ p, ¬Within a.out 32 p → ¬stack e p → f.mem.read8 p = e.state.mem.read8 p := by
    intro p hnd hns
    have hns528 : ¬Within (sp0.toNat - 528) 416 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))
    have hns112 : ¬Within (sp0.toNat - 112) 112 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))
    have hfc := (hout_frame_outside p hns528 hnd).trans (hpost.cells p hns112)
    rw [hf_mem]; simp [Arm64.Memory.read8, hfc]
  have hevs_confined : ∀ ev ∈ evsSha, ev.target = none ∧
      (∀ acc ∈ ev.accesses, ∀ i, i < acc.bytes →
        if acc.write then
          Within a.out 32 (acc.address + BitVec.ofNat 64 i) ∨
          stack e (acc.address + BitVec.ofNat 64 i)
        else
          stack e (acc.address + BitVec.ofNat 64 i) ∨
          image e (acc.address + BitVec.ofNat 64 i)) ∧
      (sp0 - ev.low).toNat ≤ 528 := by
    intro ev hev
    rw [hevs_eq, hobs_eq_log, List.mem_map] at hev
    obtain ⟨obs, hobs_mem, rfl⟩ := hev
    refine ⟨rfl, ?_, ?_⟩
    · intro acc hacc i hi
      dsimp only [obsToEvent] at hacc
      rw [List.mem_map] at hacc
      obtain ⟨acc', hacc', rfl⟩ := hacc
      have hvw := logRes.confined obs hobs_mem acc' hacc' i hi
      dsimp only [toModelAccess]
      by_cases hw : acc'.write = true
      · simp only [hw, ↓reduceIte] at hvw ⊢
        rcases hvw with hout | hsk
        · left; dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at hout
          rw [hsSha_x1, hdigNat] at hout; exact hout
        · right; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hsk
          rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
            bv_sub_toNat (by omega)] at hsk
          exact stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega)
      · have hwf' : acc'.write = false := Bool.eq_false_iff.mpr hw
        simp only [hwf', Bool.false_eq_true, ↓reduceIte] at hvw ⊢
        rcases hvw with hhd | hpl | him | hsk
        · left; dsimp only [Crypto.ARM64.Imported.callerHeader, Crypto.Baseline.Region.Contains] at hhd
          rw [hsSha_x0, bv_sub_toNat (by omega)] at hhd
          exact stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega)
        · left; dsimp only [Crypto.ARM64.Imported.callerPayload, Crypto.Baseline.Region.Contains] at hpl
          rw [hsSha_x0, byteListAt_offset, hListOff, hbytesSz,
            bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at hpl
          exact stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega)
        · right; exact shaBase_image e htext hplaced _ him
        · left; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hsk
          rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
            bv_sub_toNat (by omega)] at hsk
          exact stack_of_sub_range e hsb _ (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    · have hsb_obs := logRes.stackBound obs hobs_mem
      rw [hsSha_sp, bv_sub_toNat (by omega)] at hsb_obs
      have hle2 : obs.sp.toNat ≤ sp0.toNat := by omega
      dsimp only [obsToEvent]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle2)]
      omega
  have hsteps_sha : evsSha.length ≤ 512 + 4000 * ((64 + 8) / 64 + 1) := by
    have h := resSha.stepsBound
    rw [← byteListAt_bytes, hbytesEq] at h
    simpa [ByteArray.size_append, bytesAt_size] using h
  have hsSha_off8 : sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 := by
    have h8 : sSha.readReg64 .x0 + 8#64 = addr (inAddr + 8) := by
      rw [hsSha_x0, ← hinAddr_eq, ← addr_add_nat_eq]
    rw [h8, hs3_val]
  have hsha_pl := runWords_perm_lazy
    (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size))
    sSha outSha (Crypto.ARM64.Imported.whole_call_permitted _) exec2
  have hf_perm : ∀ p, f.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hf_mem, hsha_pl.1 p, hsSha_mem]; exact hpost.perm p
  have hf_lazy : ∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false := fun p hp => by
    rw [hf_mem]; exact hsha_pl.2 p (hsSha_mem ▸ hpost.lazy p hp)
  exact ⟨f, _, evsSha, _, outSha, obsActual, sSha, hwMidSha, rfl, hevs_eq, hsteps_sha, hevsPost,
    hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdigest_f, hf_perm, hf_lazy, hunchanged_f, hevs_confined,
    ciActual, hsSha_pc, hsSha_sp, hsSha_x0, hsSha_x1, hsSha_x30, hsSha_off8, hobsActual⟩

private theorem within_add_nat_range (base off i len : Nat) (hfit : Fits base len)
    (hoff : off + 8 ≤ len) (hi : i < 8) :
    Within base len (addr base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have h1 : addr base + BitVec.ofNat 64 off + BitVec.ofNat 64 i = addr (base + (off + i)) := by
    rw [addr_add_nat base off (by unfold Fits at hfit; omega),
      addr_add_nat (base + off) i (by unfold Fits at hfit; omega), Nat.add_assoc]
  rw [h1]
  unfold Within
  rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  exact ⟨by omega, by omega⟩

private theorem preEvents_writes_stack (e : Contract.Env) (a : Args)
    (hsb : e.stackBytes = 528) (hroom : 528 ≤ e.state.sp.toNat)
    (ev : Event) (hev : ev ∈ preEvents e e.state.sp a)
    (acc : DataAccess) (hacc : acc ∈ ev.accesses) (hw : acc.write = true)
    (i : Nat) (hi : i < acc.bytes) :
    stack e (acc.address + BitVec.ofNat 64 i) := by
  dsimp only [preEvents] at hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · simpa using stack_of_sp1_off e hsb hroom 0 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 8 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc
    exact stack_of_sp1_off e hsb hroom 16 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp at hacc
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · exact stack_of_sp1_off e hsb hroom 24 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 32 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc
    exact stack_of_sp1_off e hsb hroom 40 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · exact stack_of_sp1_off e hsb hroom 48 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 56 i (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · exact stack_of_sp1_off e hsb hroom 64 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 72 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · exact stack_of_sp1_off e hsb hroom 80 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 88 i (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · exact stack_of_sp1_off e hsb hroom 96 i (by dsimp only at hi; omega)
    · exact stack_of_sp1_off e hsb hroom 104 i (by dsimp only at hi; omega)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc
    dsimp only at hw; cases hw

private theorem preEvents_reads_mem (e : Contract.Env) (a : Args)
    (hsb : e.stackBytes = 528) (hroom : 528 ≤ e.state.sp.toNat)
    (hLeftFit : Fits a.left 32) (hRightFit : Fits a.right 32)
    (ev : Event) (hev : ev ∈ preEvents e e.state.sp a)
    (acc : DataAccess) (hacc : acc ∈ ev.accesses) (hw : acc.write = false)
    (i : Nat) (hi : i < acc.bytes) :
    Within a.left 32 (acc.address + BitVec.ofNat 64 i) ∨
    Within a.right 32 (acc.address + BitVec.ofNat 64 i) ∨
    stack e (acc.address + BitVec.ofNat 64 i) := by
  dsimp only [preEvents] at hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc; dsimp only at hw; cases hw
  · simp at hacc
  · simp at hacc
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc; dsimp only at hw; cases hw
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · left; simpa using within_add_nat_range a.left 0 i 32 hLeftFit (by omega) (by dsimp only at hi; omega)
    · left; exact within_add_nat_range a.left 8 i 32 hLeftFit (by omega) (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · left; exact within_add_nat_range a.left 16 i 32 hLeftFit (by omega) (by dsimp only at hi; omega)
    · left; exact within_add_nat_range a.left 24 i 32 hLeftFit (by omega) (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp at hacc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · right; left; simpa using within_add_nat_range a.right 0 i 32 hRightFit (by omega) (by dsimp only at hi; omega)
    · right; left; exact within_add_nat_range a.right 8 i 32 hRightFit (by omega) (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · right; left; exact within_add_nat_range a.right 16 i 32 hRightFit (by omega) (by dsimp only at hi; omega)
    · right; left; exact within_add_nat_range a.right 24 i 32 hRightFit (by omega) (by dsimp only at hi; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> (dsimp only at hw; cases hw)
  · simp at hacc
  · simp only [List.mem_singleton] at hacc; subst hacc
    right; right; exact stack_of_sp1_off e hsb hroom 16 i (by dsimp only at hi; omega)

theorem eval_e1_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (_hLeft8 : a.left % 8 = 0) (hLeftFit : Fits a.left 32)
    (_hRight8 : a.right % 8 = 0) (hRightFit : Fits a.right 32)
    (hdig8 : a.out % 8 = 0) (hdigFits : Fits a.out 32)
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.length ≤ stepBound m a ∧
      (∀ p, f.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → f.mem.isLazyFree p = false) ∧
      ∃ evsSha obsActual sSha outSha,
        evs = preEvents e e.state.sp a ++
          [{ pc := e.base + 84#64, low := e.state.sp - 112#64, accesses := [], target := some (shaEntry e) }] ++
          evsSha ++
          [ { pc := e.base + 88#64, low := e.state.sp - 112#64,
              accesses := [⟨false, e.state.sp - 112#64, 8⟩, ⟨false, e.state.sp - 104#64, 8⟩], target := none },
            { pc := e.base + 92#64, low := e.state.sp, accesses := [], target := none } ] ∧
        evsSha = obsActual.map obsToEvent ∧
        Crypto.ARM64.Imported.CallInputs (shaEntry e) sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
        sSha.pc = shaEntry e ∧
        sSha.sp = e.state.sp - 112#64 ∧
        sSha.readReg64 .x0 = e.state.sp - 88#64 ∧
        sSha.readReg64 .x1 = addr a.out ∧
        sSha.readReg64 .x30 = e.base + 88#64 ∧
        sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
        Crypto.ARM64.Imported.runWordsObserved
          (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size)) sSha =
          some (outSha, obsActual) := by
  rcases hfix with ⟨htext, hentOff, hmk, hbaseEq, hcalleeSha, hshaCl0⟩
  have hplaced := hadm.placed
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by simpa [hentOff] using hadm.pc
  have hmem0 := hadm.memory
  have hx0_0 : e.state.readReg64 .x0 = addr a.left := hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : e.state.readReg64 .x1 = addr a.right := hadm.argRegs 1 (by simp [argsList])
  have hx2_0 : e.state.readReg64 .x2 = addr a.out := hadm.argRegs 2 (by simp [argsList])
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 528 := hadm.stackBytes
  have hroom : 528 ≤ e.state.sp.toNat := hadm.stackRoom
  have hcl0 := hadm.loaded
  have hstkApart := hadm.stackApart
  have hdatApart := hadm.dataApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  have hwrtPerm := hadm.writePerm
  let sp0 := e.state.sp
  let sp1 := sp0 - 112#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 112 := bv_sub_toNat (by dsimp [sp0]; omega)
  obtain ⟨sEnd, hpost, hpre_wrap⟩ := eval_pre e sp0 a m halign rfl htext hplaced hroom hsb
    hLeftFit hRightFit hrun0 hpc0 hx0_0 hx1_0 hx2_0 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm
  obtain ⟨f, evsMid, evsSha, evsPost, outSha, obsActual, sSha, hwMid, hmid, hevs_sha, hsbnd,
      hpostEv, hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdig, hf_perm, hf_lazy, hunch, hconf, hci,
      hs_pc, hs_sp, hs_x0, hs_x1, hs_x30, hs_off, hobs⟩ :=
    eval_call_and_post e sp0 a m halign rfl htext hplaced hroom hsb hdig8 hdigFits hcl0 hbaseEq
      hshaCl0 hstkApart hdatApart hstkPerm hwrtPerm sEnd hpost
  have hwAll := hpre_wrap f (evsMid ++ evsSha ++ evsPost) hwMid
  rw [← hmk] at hwAll
  let obs := preEvents e sp0 a ++ (evsMid ++ evsSha ++ evsPost)
  have hguar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f obs) := by
    refine
      { result := ?_
        writes := ?_
        reads := ?_
        unchanged := ?_
        rollback := fun h _ _ => absurd (by simp [project, hf_x0]) h
        noFailedEffects := fun h => absurd (by simp [project, hf_x0]) h
        calls := ?_
        stack := ?_
        steps := ?_
        effects := rfl }
    · refine ⟨by simp [project, hf_x0]; rfl, hdig⟩
    · intro p hp
      dsimp only [project, dataBytes] at hp
      rw [List.mem_filter] at hp
      rcases hp with ⟨hp_acc, hp_filt⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_filt
      rcases hp_filt with ⟨hnotStk, _hnotImg⟩
      rw [List.mem_flatMap] at hp_acc
      rcases hp_acc with ⟨acc, hacc, hp_addr⟩
      rw [List.mem_filter] at hacc
      rcases hacc with ⟨hacc_ev, hw_true⟩
      have hw : acc.write = true := by simpa using hw_true
      rw [List.mem_flatMap] at hacc_ev
      rcases hacc_ev with ⟨ev, hev, hacc_mem⟩
      rw [DataAccess.addresses, List.mem_map] at hp_addr
      rcases hp_addr with ⟨i, hi_mem, rfl⟩
      rw [List.mem_range] at hi_mem
      have hstk_off : ∀ off, off + acc.bytes ≤ 112 → acc.address = sp1 + BitVec.ofNat 64 off →
          stack e (acc.address + BitVec.ofNat 64 i) := by
        intro off hoff heq; rw [heq]; exact stack_of_sp1_off e hsb hroom off i (by omega)
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | (h3 | h4) | h5
      · exact absurd (preEvents_writes_stack e a hsb hroom ev h1 acc hacc_mem hw i hi_mem) hnotStk
      · rw [hmid] at h3; simp only [List.mem_singleton] at h3; rw [h3] at hacc_mem; simp at hacc_mem
      · have hcw := (hconf ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, ↓reduceIte] at hcw
        rcases hcw with hout | hstk
        · exact Or.inl hout
        · exact absurd hstk hnotStk
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl <;> (dsimp only at hw; simp at hw)
        · simp at hacc_mem
    · intro p hp
      dsimp only [project, dataBytes] at hp
      rw [List.mem_filter] at hp
      rcases hp with ⟨hp_acc, hp_filt⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp_filt
      rcases hp_filt with ⟨hnotStk, hnotImg⟩
      rw [List.mem_flatMap] at hp_acc
      rcases hp_acc with ⟨acc, hacc, hp_addr⟩
      rw [List.mem_filter] at hacc
      rcases hacc with ⟨hacc_ev, hw_false⟩
      have hw : acc.write = false := by simpa using hw_false
      rw [List.mem_flatMap] at hacc_ev
      rcases hacc_ev with ⟨ev, hev, hacc_mem⟩
      rw [DataAccess.addresses, List.mem_map] at hp_addr
      rcases hp_addr with ⟨i, hi_mem, rfl⟩
      rw [List.mem_range] at hi_mem
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | (h3 | h4) | h5
      · rcases preEvents_reads_mem e a hsb hroom hLeftFit hRightFit ev h1 acc hacc_mem hw i hi_mem with hL | hR | hS
        · exact Or.inl (Or.inl hL)
        · exact Or.inl (Or.inr hR)
        · exact absurd hS hnotStk
      · rw [hmid] at h3; simp only [List.mem_singleton] at h3; rw [h3] at hacc_mem; simp at hacc_mem
      · have hcr := (hconf ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcr
        rcases hcr with hstk | himg
        · exact absurd hstk hnotStk
        · exact absurd himg hnotImg
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl
          · exact absurd (by simpa [sp1] using stack_of_sp1_off e hsb hroom 0 i (by dsimp only at hi_mem; omega)) hnotStk
          · have hsp1_8 : sp0 - 104#64 = sp1 + 8#64 := by dsimp [sp1]; bv_omega
            rw [hsp1_8] at hnotStk
            exact absurd (by simpa [sp1] using stack_of_sp1_off e hsb hroom 8 i (by dsimp only at hi_mem; omega)) hnotStk
        · simp at hacc_mem
    · intro p hnw _hnr hns
      exact (hunch p hnw hns).trans (hmem0 p)
    · intro c hc
      dsimp only [project, calls] at hc
      rw [List.mem_filterMap] at hc
      rcases hc with ⟨ev, hev, htarget⟩
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | (h3 | h4) | h5
      · dsimp only [preEvents] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at htarget
      · rw [hmid] at h3; simp only [List.mem_singleton] at h3; rw [h3] at htarget
        simp only [Option.map_some, Option.some.injEq] at htarget
        rw [← htarget, hcalleeSha]; simp [spec, E1Hash2.spec]
      · rw [(hconf ev h4).1] at htarget; simp at htarget
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl <;> simp at htarget
    · dsimp only [project]
      apply stackUse_le_of_all
      intro ev hev
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | (h3 | h4) | h5
      · dsimp only [preEvents] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [BitVec.sub_self]; dsimp only [spec, E1Hash2.spec]; simp
        all_goals (dsimp only [spec, E1Hash2.spec]; rw [sub_sub_self_112]; decide)
      · rw [hmid] at h3; simp only [List.mem_singleton] at h3; rw [h3]
        dsimp only [spec, E1Hash2.spec]; rw [sub_sub_self_112]; decide
      · exact (hconf ev h4).2.2
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl
        · dsimp only [spec, E1Hash2.spec]; rw [sub_sub_self_112]; decide
        · rw [BitVec.sub_self]; dsimp only [spec, E1Hash2.spec]; simp
    · dsimp only [project]
      simp only [obs, List.length_append, preEvents_length, hmid, hpostEv, List.length_cons, List.length_nil]
      change _ ≤ 9000
      omega
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_nv, hf_x18⟩
  have hlen : obs.length ≤ stepBound m a := by
    simp only [obs, List.length_append, preEvents_length, hmid, hpostEv, List.length_cons, List.length_nil]
    change _ ≤ 9000
    omega
  refine ⟨obs, f, hwAll, hguar, hret, hlen, hf_perm, hf_lazy, evsSha, obsActual, sSha, outSha, ?_, hevs_sha, hci,
    hs_pc, hs_sp, hs_x0, hs_x1, hs_x30, hs_off, hobs⟩
  dsimp only [obs]
  rw [hmid, hpostEv]
  simp only [sp0, List.append_assoc]

end E1Inner

open Arm64
open Lantern.Models
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_deposit_tree_root
open Lantern.Reference
open Lantern.Reference.DepositTreeRoot
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem

abbrev spec := Lantern.Reference.DepositTreeRoot.spec
abbrev argsList := Lantern.Reference.DepositTreeRoot.argsList

def stepBound : Lantern.Reference.Memory → Args → Nat := fun _ _ => 600000

def mkEvent : Arm64.Instr → Arm64.State → Event := E1Inner.mkEvent

def linkedArr : Array (BitVec 32) :=
  #[words0[0], words0[1], words0[2], words0[3],
    words0[4], words0[5], words0[6], words0[7],
    words0[8], words0[9], words0[10], words0[11],
    words0[12], words0[13], words0[14], words0[15],
    words0[16], words0[17], words0[18], words0[19],
    words0[20], words0[21], words0[22], 0x94000021#32,
    words0[24], words0[25], words0[26], words0[27],
    words0[28], words0[29], words0[30], 0x94000019#32,
    words0[32], words0[33], words0[34], words0[35],
    words0[36], words0[37], words0[38], words0[39],
    words0[40], words0[41], words0[42], words0[43],
    words0[44], words0[45], words0[46], 0x94000009#32,
    words0[48], words0[49], words0[50], words0[51],
    words0[52], words0[53], words0[54], words0[55]]

def linkedWords : List (BitVec 32) := linkedArr.toList

theorem linkedArr_size : linkedArr.size = 56 := rfl
theorem linkedWords_length : linkedWords.length = 56 := rfl
private theorem linkedArr_toList : linkedArr.toList = linkedWords := rfl

private def e1Text (e : Contract.Env) : Nat := e.textBytes - 224

private theorem shaEntry_e1 (e : Contract.Env) (h : E1Inner.Linkable (e1Text e)) :
    e.base + 224#64 + BitVec.ofNat 64 (e1Text e - 896) = E1Inner.shaEntry e := by
  have hmin := h.1
  unfold e1Text at hmin
  have ho : 224 + (e.textBytes - 224 - 896) = e.textBytes - 896 := by omega
  change e.base + BitVec.ofNat 64 224 + BitVec.ofNat 64 (e.textBytes - 224 - 896) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ho]
  rfl

def fixEnv (e : Contract.Env) : Prop :=
  E1Inner.Linkable (e1Text e) ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls ∧
  let e1Base := e.base + 224#64
  let shaBase := E1Inner.shaEntry e
  e.calleeName e1Base = "lantern_e1_hash2" ∧
  e.calleeName shaBase = "crypto_sha256" ∧
  (Arm64.Program.ofWords e1Base (E1Inner.linkedWords (E1Inner.immediate (e1Text e))) [] Arm64.noSyscalls).CodeLoaded e.state.mem ∧
  (Crypto.ARM64.Imported.program shaBase).CodeLoaded e.state.mem

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Concrete Caller Instructions -/

private def i0  : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-192#64))
private def i1  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def i2  : Arm64.Instr := .stp .W64 (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
private def i3  : Arm64.Instr := .stp .W64 (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
private def i4  : Arm64.Instr := .stp .W64 (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
private def i5  : Arm64.Instr := .stp .W64 (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
private def i6  : Arm64.Instr := .stp .W64 (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
private def i7  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 0#5) .LSL 0
private def i8  : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0
private def i9  : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x60#12 false
private def i10 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 9#5) 0#64)
private def i11 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 9#5) 16#64)
private def i12 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 9#5) 32#64)
private def i13 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 9#5) 48#64)
private def i14 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 21#5) (.Offset (.gpr 19#5) 0#64)
private def i15 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 22#5) 0#16 0
private def i16 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) (.gpr 19#5) 8#12 false
private def i17 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 9#5) (.gpr 22#5) .LSL 5
private def i18 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0x60#12 false
private def i19 : Arm64.Instr := .tbz .W32 true (.gpr 21#5) 0 12#64
private def i20 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x60#12 false
private def i21 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0x80#12 false
private def i22 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 0xa0#12 false
private def i23 : Arm64.Instr := .bl 132#64
private def i24 : Arm64.Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset .sp 160#64)
private def i25 : Arm64.Instr := .ldp .W64 false (.gpr 11#5) (.gpr 12#5) (.Offset .sp 176#64)
private def i26 : Arm64.Instr := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 96#64)
private def i27 : Arm64.Instr := .stp .W64 (.gpr 11#5) (.gpr 12#5) (.Offset .sp 112#64)
private def i32 : Arm64.Instr := .ldp .W64 false (.gpr 9#5) (.gpr 10#5) (.Offset .sp 160#64)
private def i33 : Arm64.Instr := .ldp .W64 false (.gpr 11#5) (.gpr 12#5) (.Offset .sp 176#64)
private def i34 : Arm64.Instr := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset .sp 128#64)
private def i35 : Arm64.Instr := .stp .W64 (.gpr 11#5) (.gpr 12#5) (.Offset .sp 144#64)
private def i28 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x80#12 false
private def i29 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 0#5) .LSL 0
private def i30 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 2#5) .sp 0xa0#12 false
private def i31 : Arm64.Instr := .bl 100#64
private def i36 : Arm64.Instr := .bitfield .W64 .UBFM (.gpr 21#5) (.gpr 21#5) 1 63
private def i37 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 22#5) (.gpr 22#5) 1#12 false
private def i38 : Arm64.Instr := .addSubImm .W64 .SUBS .xzr (.gpr 22#5) 0x20#12 false
private def i39 : Arm64.Instr := .bCond .CC (-92#64)
private def i40 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0xa0#12 false
private def i41 : Arm64.Instr := .ldr .W64 .X64 false (.gpr 10#5) (.Offset (.gpr 19#5) 0#64)
private def i42 : Arm64.Instr := .stp .W64 (.gpr 10#5) .xzr (.Offset (.gpr 9#5) 0#64)
private def i43 : Arm64.Instr := .stp .W64 .xzr .xzr (.Offset (.gpr 9#5) 16#64)
private def i44 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x60#12 false
private def i45 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 1#5) .sp 0xa0#12 false
private def i46 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 20#5) .LSL 0
private def i47 : Arm64.Instr := .bl 36#64
private def i48 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i49 : Arm64.Instr := .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 80#64)
private def i50 : Arm64.Instr := .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 64#64)
private def i51 : Arm64.Instr := .ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 48#64)
private def i52 : Arm64.Instr := .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 32#64)
private def i53 : Arm64.Instr := .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 16#64)
private def i54 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 192#64)
private def i55 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0  : decode linkedArr[0]  = some i0  := by decide
private theorem dec1  : decode linkedArr[1]  = some i1  := by decide
private theorem dec2  : decode linkedArr[2]  = some i2  := by decide
private theorem dec3  : decode linkedArr[3]  = some i3  := by decide
private theorem dec4  : decode linkedArr[4]  = some i4  := by decide
private theorem dec5  : decode linkedArr[5]  = some i5  := by decide
private theorem dec6  : decode linkedArr[6]  = some i6  := by decide
private theorem dec7  : decode linkedArr[7]  = some i7  := by decide
private theorem dec8  : decode linkedArr[8]  = some i8  := by decide
private theorem dec9  : decode linkedArr[9]  = some i9  := by decide
private theorem dec10 : decode linkedArr[10] = some i10 := by decide
private theorem dec11 : decode linkedArr[11] = some i11 := by decide
private theorem dec12 : decode linkedArr[12] = some i12 := by decide
private theorem dec13 : decode linkedArr[13] = some i13 := by decide
private theorem dec14 : decode linkedArr[14] = some i14 := by decide
private theorem dec15 : decode linkedArr[15] = some i15 := by decide
private theorem dec16 : decode linkedArr[16] = some i16 := by decide
private theorem dec17 : decode linkedArr[17] = some i17 := by decide
private theorem dec18 : decode linkedArr[18] = some i18 := by decide
private theorem dec19 : decode linkedArr[19] = some i19 := by decide
private theorem dec20 : decode linkedArr[20] = some i20 := by decide
private theorem dec21 : decode linkedArr[21] = some i21 := by decide
private theorem dec22 : decode linkedArr[22] = some i22 := by decide
private theorem dec23 : decode linkedArr[23] = some i23 := by decide
private theorem dec24 : decode linkedArr[24] = some i24 := by decide
private theorem dec25 : decode linkedArr[25] = some i25 := by decide
private theorem dec26 : decode linkedArr[26] = some i26 := by decide
private theorem dec27 : decode linkedArr[27] = some i27 := by decide
private theorem dec32 : decode linkedArr[32] = some i32 := by decide
private theorem dec33 : decode linkedArr[33] = some i33 := by decide
private theorem dec34 : decode linkedArr[34] = some i34 := by decide
private theorem dec35 : decode linkedArr[35] = some i35 := by decide
private theorem dec28 : decode linkedArr[28] = some i28 := by decide
private theorem dec29 : decode linkedArr[29] = some i29 := by decide
private theorem dec30 : decode linkedArr[30] = some i30 := by decide
private theorem dec31 : decode linkedArr[31] = some i31 := by decide
private theorem dec36 : decode linkedArr[36] = some i36 := by decide
private theorem dec37 : decode linkedArr[37] = some i37 := by decide
private theorem dec38 : decode linkedArr[38] = some i38 := by decide
private theorem dec39 : decode linkedArr[39] = some i39 := by decide
private theorem dec40 : decode linkedArr[40] = some i40 := by decide
private theorem dec41 : decode linkedArr[41] = some i41 := by decide
private theorem dec42 : decode linkedArr[42] = some i42 := by decide
private theorem dec43 : decode linkedArr[43] = some i43 := by decide
private theorem dec44 : decode linkedArr[44] = some i44 := by decide
private theorem dec45 : decode linkedArr[45] = some i45 := by decide
private theorem dec46 : decode linkedArr[46] = some i46 := by decide
private theorem dec47 : decode linkedArr[47] = some i47 := by decide
private theorem dec48 : decode linkedArr[48] = some i48 := by decide
private theorem dec49 : decode linkedArr[49] = some i49 := by decide
private theorem dec50 : decode linkedArr[50] = some i50 := by decide
private theorem dec51 : decode linkedArr[51] = some i51 := by decide
private theorem dec52 : decode linkedArr[52] = some i52 := by decide
private theorem dec53 : decode linkedArr[53] = some i53 := by decide
private theorem dec54 : decode linkedArr[54] = some i54 := by decide
private theorem dec55 : decode linkedArr[55] = some i55 := by decide

private theorem fetch_caller (base : BitVec 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base linkedWords [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 56) (inst : Arm64.Instr)
    (hdec : decode linkedArr[k.val] = some inst) :
    (Arm64.Program.ofWords base linkedWords [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k.val)) =
      some inst := by
  have hcl' : (Arm64.Program.ofWords base linkedArr.toList).CodeLoaded mem := by
    rw [linkedArr_toList]
    simpa only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords] using hcl
  have hf := fetch_word_at base linkedArr mem hcl' k
  rw [linkedArr_toList] at hf
  exact hf.trans hdec

/-! ## Execution & Memory Preservation Helpers -/

private theorem readReg64_advancePC (s : Arm64.State) (r : Arm64.Reg) : s.advancePC.readReg64 r = s.readReg64 r := rfl
private theorem readReg64_setPC (s : Arm64.State) (pc : BitVec 64) (r : Arm64.Reg) : (s.setPC pc).readReg64 r = s.readReg64 r := rfl
private theorem readReg64_setMem (s : Arm64.State) (mem : Arm64.Memory) (r : Arm64.Reg) : (s.setMem mem).readReg64 r = s.readReg64 r := rfl
private theorem readReg64_setPState (s : Arm64.State) (ps : PState) (r : Arm64.Reg) : (s.setPState ps).readReg64 r = s.readReg64 r := rfl
private theorem pc_advancePC (s : Arm64.State) : s.advancePC.pc = s.pc + 4#64 := rfl
private theorem pc_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) : (s.writeReg64 r v).pc = s.pc := rfl
private theorem pc_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).pc = s.pc := rfl
private theorem pc_setPState (s : Arm64.State) (ps : PState) : (s.setPState ps).pc = s.pc := rfl
private theorem sp_advancePC (s : Arm64.State) : s.advancePC.sp = s.sp := rfl
private theorem sp_setPC (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).sp = s.sp := rfl
private theorem pc_setPC (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).pc = pc := rfl

private theorem countAt_lt (m : Lantern.Reference.Memory) (a : Nat) :
    DepositTreeRoot.countAt m a < 2 ^ 64 := by
  let mem : Arm64.Memory := { cells := fun p => some (none, m p) }
  have h := (mem.read64 (addr a)).isLt
  rw [read64_toNat_eq_u64At mem m (fun _ => rfl) a] at h
  exact h

private theorem ofWords_code_len (base : BitVec 64) (words : List (BitVec 32)) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).code.length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp only [Arm64.Program.ofWords, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [show (Arm64.Program.wordToBytesLE w).length = 4 from by simp [Arm64.Program.wordToBytesLE]]
    omega
private theorem sp_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).sp = s.sp := rfl
private theorem sp_setPState (s : Arm64.State) (ps : PState) : (s.setPState ps).sp = s.sp := rfl
private theorem sp_writeReg64_sp (s : Arm64.State) (v : BitVec 64) : (s.writeReg64 .sp v).sp = v := rfl
private theorem sp_writeReg64_gpr (s : Arm64.State) (r : BitVec 5) (v : BitVec 64) : (s.writeReg64 (.gpr r) v).sp = s.sp := rfl
private theorem sp_writeReg64_xzr (s : Arm64.State) (v : BitVec 64) : (s.writeReg64 .xzr v).sp = s.sp := rfl
private theorem readReg64_writeReg64_sp (s : Arm64.State) (r : BitVec 5) (v : BitVec 64) :
    (s.writeReg64 .sp v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := rfl
private theorem status_advancePC (s : Arm64.State) : s.advancePC.status = s.status := rfl
private theorem status_setPC (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).status = s.status := rfl
private theorem status_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).status = s.status := rfl
private theorem status_setPState (s : Arm64.State) (ps : PState) : (s.setPState ps).status = s.status := rfl
private theorem status_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).status = s.status := by cases r <;> rfl
private theorem readReg64_xzr (s : Arm64.State) : s.readReg64 .xzr = 0#64 := rfl
private theorem writeReg64_xzr (s : Arm64.State) (v : BitVec 64) : s.writeReg64 .xzr v = s := rfl
private theorem mem_writeReg64 (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    (s.writeReg64 r v).mem = s.mem := by cases r <;> rfl
private theorem mem_advancePC (s : Arm64.State) : s.advancePC.mem = s.mem := rfl
private theorem mem_setPC (s : Arm64.State) (pc : BitVec 64) : (s.setPC pc).mem = s.mem := rfl
private theorem mem_setPState (s : Arm64.State) (ps : PState) : (s.setPState ps).mem = s.mem := rfl
private theorem mem_setMem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).mem = m := rfl

private theorem readReg64_writeReg64_gpr_same (s : Arm64.State) (r : BitVec 5) (v : BitVec 64)
    (hi : r ≠ 31#5 := by decide) :
    (s.writeReg64 (.gpr r) v).readReg64 (.gpr r) = v :=
  writeReg64_readReg64_same s r hi v

private theorem readReg64_writeReg64_gpr_diff (s : Arm64.State) (r q : BitVec 5) (v : BitVec 64)
    (h : q ≠ r) : (s.writeReg64 (.gpr r) v).readReg64 (.gpr q) = s.readReg64 (.gpr q) :=
  writeReg64_readReg64_diff s r q v h

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1 [] Arm64.noSyscalls).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2 [] Arm64.noSyscalls).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

private theorem evalInst_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (inst : Arm64.Instr) (s : Arm64.State) :
    (Arm64.Program.ofWords base2 w2 [] Arm64.noSyscalls).evalInst inst s =
      (Arm64.Program.ofWords base1 w1 [] Arm64.noSyscalls).evalInst inst s := rfl

private theorem dwalk_compose_call {base1 base2 : BitVec 64} {w1 w2 : List (BitVec 32)}
    {mk : Arm64.Instr → Arm64.State → Event} {f_final : Arm64.State} {evs_after : List Event} :
    ∀ {d : Nat} {s t : Arm64.State} {evs : List Event} {k : Nat},
      1 ≤ k →
      DWalk (Arm64.Program.ofWords base1 w1 [] Arm64.noSyscalls) mk d s t evs →
      DWalk (Arm64.Program.ofWords base2 w2 [] Arm64.noSyscalls) mk (k - 1) t f_final evs_after →
      DWalk (Arm64.Program.ofWords base2 w2 [] Arm64.noSyscalls) mk (d + k) s f_final (evs ++ evs_after)
  | _, s, _, _, k, hk, .last (i := inst) hrun hfetch hisret _, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    dsimp only [List.singleton_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_ret (0 + k) hisret, evalInst_ofWords_eq base1 base2 w1 w2]
    simpa [Nat.zero_add] using hafter
  | d, s, t, _, k, hk, .step (i := inst) hrun hfetch hinner hrest, hafter => by
    have hfetch2 := (fetchMem_ofWords_eq base1 base2 w1 w2 s.mem s.pc).symm.trans hfetch
    dsimp only [List.cons_append]
    refine .step hrun hfetch2 (fun h => by omega) ?_
    rw [depthAfter_shift _ d k hinner, evalInst_ofWords_eq base1 base2 w1 w2]
    exact dwalk_compose_call hk hrest hafter

private theorem codeLoaded_of_read8_perm_lazy {prog : Arm64.Program} {m1 m2 : Arm64.Memory}
    (hload : prog.CodeLoaded m1)
    (hmem : ∀ p, Within prog.base.toNat prog.code.length p → m2.read8 p = m1.read8 p)
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false) :
    prog.CodeLoaded m2 := by
  rw [Arm64.Program.CodeLoaded] at hload ⊢
  obtain ⟨hal, hfit, hbytes⟩ := hload
  refine ⟨hal, hfit, fun i hi => ?_⟩
  have h1 := hbytes i hi
  have haddr : Within prog.base.toNat prog.code.length (prog.base + BitVec.ofNat 64 i) := by
    unfold Within
    have hlt : prog.base.toNat + i < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact ⟨by omega, by omega⟩
  exact ⟨(hmem _ haddr).trans h1.1, (hp _).trans h1.2.1, hl _ h1.2.2⟩

private theorem exec_add_imm64 (rd rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_add_sp_imm64 (rd : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD rd .sp imm12 false) s =
      (s.writeReg64 rd (s.sp + imm12.zeroExtend 64)).advancePC := by
  simpa [Arm64.State.readReg64] using exec_add_imm64 rd .sp imm12 s

private theorem exec_add_shift64 (rd rn rm : Arm64.Reg) (amt : Nat) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubShift .W64 .ADD rd rn rm .LSL amt) s =
      (s.writeReg64 rd (s.readReg64 rn + (s.readReg64 rm <<< (amt % 64)))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.evalAddSub, addWithCarry64_false_res,
    Arm64.shiftVal, Arm64.shift64, State.writeReg, State.readReg]

private theorem exec_orr_mov_64 (rd rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
    Arm64.shift64, State.writeReg, State.readReg]

private theorem exec_movz_64 (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_lsr1_64 (rd rn : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.bitfield .W64 .UBFM rd rn 1 63) s =
      (s.writeReg64 rd (s.readReg64 rn >>> 1)).advancePC := rfl

private theorem exec_cmp_imm64 (rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    let (_, nzcv) := Arm64.evalAddSub .W64 .SUBS (s.readReg64 rn) (imm12.zeroExtend 64)
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUBS .xzr rn imm12 false) s =
      (match nzcv with
       | some ps => s.setPState ps
       | none => s).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.State.readReg, Arm64.State.writeReg]
  rfl

private theorem conditionHolds_CC_cmp64 (a b : BitVec 64) :
    let (_, nzcv) := Arm64.evalAddSub .W64 .SUBS a b
    match nzcv with
    | some ps => Arm64.ConditionHolds .CC ps = decide (a.toNat < b.toNat)
    | none => False := by
  dsimp only [Arm64.evalAddSub, Arm64.AddWithCarry64, Arm64.ConditionHolds]
  simp only [ite_true]
  have ha := a.isLt; have hb := b.isLt
  have hnb : (~~~b).toNat = 2 ^ 64 - 1 - b.toNat := BitVec.toNat_not
  have hnb65 : ((~~~b).zeroExtend 65).toNat = 2 ^ 64 - 1 - b.toNat := by
    rw [BitVec.toNat_setWidth, hnb]; exact Nat.mod_eq_of_lt (by omega)
  have ha65 : (a.zeroExtend 65).toNat = a.toNat := by
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hinner : ((~~~b).zeroExtend 65 + a.zeroExtend 65).toNat = 2 ^ 64 - 1 - b.toNat + a.toNat := by
    rw [BitVec.toNat_add, hnb65, ha65]; exact Nat.mod_eq_of_lt (by omega)
  have hsum : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).toNat = 2 ^ 64 - b.toNat + a.toNat := by
    rw [BitVec.toNat_add, show (1#65 : BitVec 65).toNat = 1 from rfl, hinner, Nat.mod_eq_of_lt (by omega)]
    omega
  have hmsb : (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).msb = decide (b.toNat ≤ a.toNat) := by
    rw [BitVec.msb_eq_decide, hsum]
    by_cases hle : b.toNat ≤ a.toNat <;> simp [hle] <;> omega
  rw [hmsb]
  by_cases hlt : a.toNat < b.toNat <;> simp [hlt]; omega

private theorem exec_tbz_w32_nz (rt : Arm64.Reg) (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.tbz .W32 true rt 0 off) s =
      if (s.readReg64 rt).getLsbD 0 == true then s.setPC (s.pc + off) else s.advancePC := by
  simp [Arm64.execInstWithSvc]

private theorem exec_bCond_cc (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.bCond .CC off) s =
      if Arm64.ConditionHolds .CC s.pstate then s.setPC (s.pc + off) else s.advancePC := rfl

private theorem exec_bl (off : BitVec 64) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.bl off) s =
      (s.writeReg64 (.gpr 30#5) (s.pc + 4#64)).setPC (s.pc + off) := rfl

private theorem exec_ret_30 (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ret (.gpr 30#5)) s =
      s.setPC (s.readReg64 (.gpr 30#5)) := rfl

private theorem exec_stp_sp_pre_x64 (rt1 rt2 : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 rt1 rt2 (.PreIndex .sp imm)) s =
      (((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 rt1)).write64
        (s.sp + imm + 8#64) (s.readReg64 rt2))).writeReg64 .sp (s.sp + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PreIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PreIndex .sp imm) = (s.sp + imm, some (.sp, s.sp + imm)) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stp_sp_off_x64 (rt1 rt2 : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcw1 : s.mem.canWrite (s.sp + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 rt1 rt2 (.Offset .sp imm)) s =
      ((s.setMem ((s.mem.write64 (s.sp + imm) (s.readReg64 rt1)).write64
        (s.sp + imm + 8#64) (s.readReg64 rt2))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp imm) = (s.sp + imm, none) := rfl
  have hcw : (s.mem.canWrite (s.sp + imm) 8 && s.mem.canWrite (s.sp + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stp_gpr_x64 (rn rt1 rt2 : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hns : rn ≠ .sp)
    (hcw1 : s.mem.canWrite (s.readReg64 rn + imm) 8 = true)
    (hcw2 : s.mem.canWrite (s.readReg64 rn + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 rt1 rt2 (.Offset rn imm)) s =
      ((s.setMem ((s.mem.write64 (s.readReg64 rn + imm) (s.readReg64 rt1)).write64
        (s.readReg64 rn + imm + 8#64) (s.readReg64 rt2))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset rn imm) = true := by
    cases rn with
    | sp => exact absurd rfl hns
    | _ => rfl
  have hev : Arm64.evalAddrMode s (.Offset rn imm) = (s.readReg64 rn + imm, none) := rfl
  have hcw : (s.mem.canWrite (s.readReg64 rn + imm) 8 && s.mem.canWrite (s.readReg64 rn + imm + 8#64) 8) = true := by
    rw [hcw1, hcw2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem exec_stp_gpr_spFrame (rn rt1 rt2 : Arm64.Reg) (imm : BitVec 64)
    (s : Arm64.State) (spFrame a1 a2 v1 v2 : BitVec 64)
    (hns : rn ≠ .sp) (hrn : s.readReg64 rn = spFrame) (ha1 : spFrame + imm = a1)
    (ha2 : a1 + 8#64 = a2) (hv1 : s.readReg64 rt1 = v1) (hv2 : s.readReg64 rt2 = v2)
    (hcw1 : s.mem.canWrite a1 8 = true) (hcw2 : s.mem.canWrite a2 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.stp .W64 rt1 rt2 (.Offset rn imm)) s =
      ((s.setMem ((s.mem.write64 a1 v1).write64 a2 v2)).advancePC) := by
  have hcw1' : s.mem.canWrite (s.readReg64 rn + imm) 8 = true := by rw [hrn, ha1]; exact hcw1
  have hcw2' : s.mem.canWrite (s.readReg64 rn + imm + 8#64) 8 = true := by
    rw [hrn, ha1, ha2]; exact hcw2
  rw [exec_stp_gpr_x64 rn rt1 rt2 imm s hns hcw1' hcw2', hrn, ha1, ha2, hv1, hv2]

private theorem exec_ldr_gpr_x64 (rt rn : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hns : rn ≠ .sp)
    (hcr : s.mem.canRead (s.readReg64 rn + imm) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldr .W64 .X64 false rt (.Offset rn imm)) s =
      (s.writeReg64 rt (s.mem.read64 (s.readReg64 rn + imm))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset rn imm) = true := by
    cases rn with
    | sp => exact absurd rfl hns
    | _ => rfl
  have hev : Arm64.evalAddrMode s (.Offset rn imm) = (s.readReg64 rn + imm, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem exec_ldp_sp_off_x64 (rt1 rt2 : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead (s.sp + imm) 8 = true)
    (hcr2 : s.mem.canRead (s.sp + imm + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false rt1 rt2 (.Offset .sp imm)) s =
      (((s.writeReg64 rt1 (s.mem.read64 (s.sp + imm))).writeReg64
        rt2 (s.mem.read64 (s.sp + imm + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.Offset .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.Offset .sp imm) = (s.sp + imm, none) := rfl
  have hcr : (s.mem.canRead (s.sp + imm) 8 && s.mem.canRead (s.sp + imm + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

private theorem exec_ldp_sp_post_x64 (rt1 rt2 : Arm64.Reg) (imm : BitVec 64) (s : Arm64.State)
    (hsp : s.spAligned = true)
    (hcr1 : s.mem.canRead s.sp 8 = true)
    (hcr2 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldp .W64 false rt1 rt2 (.PostIndex .sp imm)) s =
      ((((s.writeReg64 .sp (s.sp + imm)).writeReg64 rt1 (s.mem.read64 s.sp)).writeReg64
        rt2 (s.mem.read64 (s.sp + 8#64))).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex .sp imm) = true := hsp
  have hev : Arm64.evalAddrMode s (.PostIndex .sp imm) = (s.sp, some (.sp, s.sp + imm)) := rfl
  have hcr : (s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8) = true := by
    rw [hcr1, hcr2]; rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdp, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized, Bool.false_eq_true]
  rfl

/-! ## Memory & Loop Arithmetic Helpers -/

private theorem bv_add_toNat {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) :
    (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem bv_sub_toNat {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le h

private theorem addr_toNat_ofNat {a : Nat} (h : a < 2 ^ 64) : (addr a).toNat = a := by
  simp [addr, BitVec.toNat_ofNat]; omega

private theorem within_sub_range {base k len : Nat} (hfit : base + len ≤ 2 ^ 64)
    (hk : k + 1 ≤ len) :
    Within base len (addr (base + k)) := by
  unfold Within
  rw [addr_toNat_ofNat (by omega)]
  omega

private theorem within_of_within_sub {b1 l1 b2 l2 : Nat} {p : Lantern.Reference.Address}
    (h1 : b1 ≤ b2) (h2 : b2 + l2 ≤ b1 + l1) (hp : Within b2 l2 p) :
    Within b1 l1 p := by
  unfold Within at hp ⊢
  omega

private theorem spFrame_toNat_eq (sp0 spFrame : BitVec 64) (hroom : 720 ≤ sp0.toNat)
    (hspF : spFrame = sp0 - 192#64) : spFrame.toNat = sp0.toNat - 192 := by
  rw [hspF, bv_sub_toNat (by rw [show (192#64 : BitVec 64).toNat = 192 from rfl]; omega)]
  rfl

private theorem stack_e1_to_caller (e : Contract.Env) (hsb : e.stackBytes = 720)
    (hroom : 720 ≤ e.state.sp.toNat) (spFrame : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    {p : Lantern.Reference.Address}
    (hp : spFrame.toNat - 528 ≤ p.toNat ∧ p.toNat < spFrame.toNat) :
    stack e p := by
  unfold stack
  rw [hsb]
  rw [spFrame_toNat_eq e.state.sp spFrame hroom hspF] at hp
  exact ⟨by omega, by omega⟩

private theorem stack_of_spFrame_within (e : Contract.Env) (hsb : e.stackBytes = 720)
    (hroom : 720 ≤ e.state.sp.toNat) (spFrame : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    (off len : Nat) (hlen : off + len ≤ 192) {p : Lantern.Reference.Address}
    (hp : Within (spFrame.toNat + off) len p) :
    stack e p := by
  unfold Within at hp
  unfold stack
  rw [hsb]
  have hspFn := spFrame_toNat_eq e.state.sp spFrame hroom hspF
  omega

private theorem within_of_add {base len k : Nat} (hfit : Fits base len) (hk : k < len) :
    Within base len (addr (base + k)) := by
  unfold Fits at hfit
  unfold Within
  rw [addr_toNat_ofNat (by omega)]
  omega

private theorem image_e1_to_caller (e : Contract.Env) (htext : E1Inner.Linkable (e1Text e))
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) {p : Lantern.Reference.Address}
    (hp : Within (e.base + 224#64).toNat (e1Text e) p) :
    image e p := by
  unfold image Within
  unfold Within at hp
  have ht := htext.1
  unfold e1Text at ht
  have hb : (e.base + 224#64).toNat = e.base.toNat + 224 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hb] at hp
  unfold e1Text at hp
  omega

private theorem canRead1_of_perm_lazy {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m2.perm p = m1.perm p) (hl : m1.isLazyFree p = false → m2.isLazyFree p = false)
    (h : m1.canRead p 1 = true) : m2.canRead p 1 = true := by
  simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    Bool.and_eq_true, Bool.and_true] at h ⊢
  exact ⟨by rw [hp]; exact h.1, by simpa using hl (by simpa using h.2)⟩

private theorem canWrite1_of_perm_lazy {m1 m2 : Arm64.Memory} {p : BitVec 64}
    (hp : m2.perm p = m1.perm p) (_hl : m1.isLazyFree p = false → m2.isLazyFree p = false)
    (h : m1.canWrite p 1 = true) : m2.canWrite p 1 = true := by
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at h ⊢
  rw [hp]
  exact h

private theorem canWrite8_of_perm_lazy (m1 m2 : Arm64.Memory) (base : BitVec 64)
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (h : ∀ j < 8, m1.canWrite (base + BitVec.ofNat 64 j) 1 = true) :
    m2.canWrite base 8 = true := by
  apply canWrite8_of_canWrite1
  intro j hj
  exact canWrite1_of_perm_lazy (hp _) (hl _) (h j hj)

private theorem canRead8_of_perm_lazy (m1 m2 : Arm64.Memory) (base : BitVec 64)
    (hp : ∀ p, m2.perm p = m1.perm p)
    (hl : ∀ p, m1.isLazyFree p = false → m2.isLazyFree p = false)
    (h : ∀ j < 8, m1.canRead (base + BitVec.ofNat 64 j) 1 = true) :
    m2.canRead base 8 = true := by
  apply canRead8_of_canRead1
  intro j hj
  exact canRead1_of_perm_lazy (hp _) (hl _) (h j hj)

private theorem holdsBytes_congr {m1 m2 : Lantern.Reference.Memory} {a : Nat} {bs : ByteArray}
    (h : HoldsBytes m1 a bs)
    (heq : ∀ j < bs.size, m2 (addr (a + j)) = m1 (addr (a + j))) :
    HoldsBytes m2 a bs := by
  intro j
  have hj := j.isLt
  change byteAt m2 (a + j.val) = bs[j]
  have hb : byteAt m2 (a + j.val) = byteAt m1 (a + j.val) := by
    apply UInt8.eq_of_toBitVec_eq
    exact heq j.val hj
  rw [hb]
  exact h j

private theorem bytesAt_congr {m1 m2 : Lantern.Reference.Memory} {a n : Nat}
    (heq : ∀ j < n, m1 (addr (a + j)) = m2 (addr (a + j))) :
    bytesAt m1 a n = bytesAt m2 a n := by
  unfold bytesAt
  apply congrArg ByteArray.mk
  apply Array.ext
  · simp
  · intro i hi1 _hi2
    have hi : i < n := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    exact heq i hi

private theorem bytesAt_eq_of_holdsBytes {m : Lantern.Reference.Memory} {a : Nat} {bs : ByteArray}
    (h : HoldsBytes m a bs) :
    bytesAt m a bs.size = bs := by
  unfold bytesAt
  apply ByteArray.ext
  apply Array.ext
  · simp
  · intro i hi1 _hi2
    have hi : i < bs.size := by simpa using hi1
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range]
    apply UInt8.eq_of_toBitVec_eq
    have hfi := h ⟨i, hi⟩
    change byteAt m (a + i) = bs[i]'hi at hfi
    have htb : (byteAt m (a + i)).toBitVec = (bs[i]'hi).toBitVec := congrArg UInt8.toBitVec hfi
    dsimp only [byteAt] at htb
    exact htb

private theorem read8_write64_outside_range (mem : Arm64.Memory) (base : Nat) (hfit : Fits base 8)
    (v : BitVec 64) {p : BitVec 64} (hout : ¬Within base 8 p) :
    (mem.write64 (addr base) v).read8 p = mem.read8 p :=
  read8_write64_outside mem base hfit v p hout

private theorem holdsBytes_zero32_of_stp_xzr (mem : Arm64.Memory) (base : Nat) (hfit : Fits base 32) :
    HoldsBytes (fun p => ((((mem.write64 (addr base) 0#64).write64 (addr base + 8#64) 0#64).write64
      (addr base + 16#64) 0#64).write64 (addr base + 24#64) 0#64).read8 p)
      base ⟨Array.replicate 32 0⟩ := by
  unfold Fits at hfit
  have ha8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by omega)
  have ha16 : addr base + 16#64 = addr (base + 16) := addr_add_nat base 16 (by omega)
  have ha24 : addr base + 24#64 = addr (base + 24) := addr_add_nat base 24 (by omega)
  rw [ha8, ha16, ha24]
  intro ⟨j, hj⟩
  have hj32 : j < 32 := by simpa [ByteArray.size] using hj
  have hbyte : (⟨Array.replicate 32 0⟩ : ByteArray)[j]'hj = (0 : UInt8) := by
    change (Array.replicate 32 (0 : UInt8))[j]'(by simp; exact hj32) = 0
    simp
  change byteAt _ (base + j) = (⟨Array.replicate 32 0⟩ : ByteArray)[j]'hj
  rw [hbyte]
  dsimp only [byteAt]
  apply UInt8.eq_of_toBitVec_eq
  change ((((mem.write64 (addr base) 0#64).write64 (addr (base + 8)) 0#64).write64
    (addr (base + 16)) 0#64).write64 (addr (base + 24)) 0#64).read8 (addr (base + j)) = 0#8
  by_cases h24 : 24 ≤ j
  · have hadd : addr (base + j) = addr ((base + 24) + (j - 24)) := by congr 1; omega
    rw [hadd, read8_write64_byte _ (base + 24) (by unfold Fits; omega) 0#64 (j - 24) (by omega)]
    match j - 24, (by omega : j - 24 < 8) with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | _ + 8, hbad => omega
  · rw [read8_write64_outside_range _ (base + 24) (by unfold Fits; omega) 0#64 (fun h => by
      unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
    by_cases h16 : 16 ≤ j
    · have hadd : addr (base + j) = addr ((base + 16) + (j - 16)) := by congr 1; omega
      rw [hadd, read8_write64_byte _ (base + 16) (by unfold Fits; omega) 0#64 (j - 16) (by omega)]
      match j - 16, (by omega : j - 16 < 8) with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | _ + 8, hbad => omega
    · rw [read8_write64_outside_range _ (base + 16) (by unfold Fits; omega) 0#64 (fun h => by
        unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
      by_cases h8 : 8 ≤ j
      · have hadd : addr (base + j) = addr ((base + 8) + (j - 8)) := by congr 1; omega
        rw [hadd, read8_write64_byte _ (base + 8) (by unfold Fits; omega) 0#64 (j - 8) (by omega)]
        match j - 8, (by omega : j - 8 < 8) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, hbad => omega
      · rw [read8_write64_outside_range _ (base + 8) (by unfold Fits; omega) 0#64 (fun h => by
          unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
        rw [read8_write64_byte _ base (by unfold Fits; omega) 0#64 j (by omega)]
        match j, (by omega : j < 8) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, hbad => omega

private theorem holdsBytes_u64WordBytes_of_stp (mem : Arm64.Memory) (base : Nat) (hfit : Fits base 32)
    (v : BitVec 64) :
    HoldsBytes (fun p => ((((mem.write64 (addr base) v).write64 (addr base + 8#64) 0#64).write64
      (addr base + 16#64) 0#64).write64 (addr base + 24#64) 0#64).read8 p)
      base (DepositTreeRoot.u64WordBytes v.toNat) := by
  unfold Fits at hfit
  have ha8 : addr base + 8#64 = addr (base + 8) := addr_add_nat base 8 (by omega)
  have ha16 : addr base + 16#64 = addr (base + 16) := addr_add_nat base 16 (by omega)
  have ha24 : addr base + 24#64 = addr (base + 24) := addr_add_nat base 24 (by omega)
  rw [ha8, ha16, ha24]
  intro ⟨j, hj⟩
  change byteAt _ (base + j) = (DepositTreeRoot.u64WordBytes v.toNat)[j]'hj
  have hj32 : j < 32 := by simpa [DepositTreeRoot.u64WordBytes_size] using hj
  dsimp only [byteAt]
  have hbyte : (DepositTreeRoot.u64WordBytes v.toNat)[j]'hj =
      if j < 8 then UInt8.ofNat (v.toNat / 256 ^ j) else 0 := by
    unfold DepositTreeRoot.u64WordBytes Lantern.Reference.u64Bytes
    have h8 : (⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray).size = 8 :=
      Array.size_ofFn
    have h24 : (⟨Array.replicate 24 (0 : UInt8)⟩ : ByteArray).size = 24 :=
      Array.size_replicate
    have hjApp : j < ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++ ⟨Array.replicate 24 (0 : UInt8)⟩).size := by
      rw [ByteArray.size_append, h8, h24]; exact hj32
    by_cases hj8 : j < 8
    · simp only [hj8, ↓reduceIte]
      change ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++ ⟨Array.replicate 24 (0 : UInt8)⟩)[j]'hjApp = _
      rw [ByteArray.getElem_append_left (by rw [h8]; omega)]
      change (Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val))[j]'(by rw [Array.size_ofFn]; exact hj8) = _
      simp
    · simp only [hj8, ↓reduceIte]
      change ((⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray) ++ ⟨Array.replicate 24 (0 : UInt8)⟩)[j]'hjApp = _
      have hge8 : (⟨Array.ofFn (n := 8) fun k : Fin 8 => UInt8.ofNat (v.toNat / 256 ^ k.val)⟩ : ByteArray).size ≤ j := by
        rw [h8]; omega
      rw [ByteArray.getElem_append_right hge8]
      simp only [h8]
      change (Array.replicate 24 (0 : UInt8))[j - 8]'(by rw [Array.size_replicate]; omega) = 0
      simp
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte] at hbyte
    apply UInt8.eq_of_toBitVec_eq
    apply Eq.trans _ (congrArg UInt8.toBitVec hbyte).symm
    change ((((mem.write64 (addr base) v).write64 (addr (base + 8)) 0#64).write64
      (addr (base + 16)) 0#64).write64 (addr (base + 24)) 0#64).read8 (addr (base + j)) =
      (UInt8.ofNat (v.toNat / 256 ^ j)).toBitVec
    rw [read8_write64_outside_range _ (base + 24) (by unfold Fits; omega) 0#64 (fun h => by
      unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
    rw [read8_write64_outside_range _ (base + 16) (by unfold Fits; omega) 0#64 (fun h => by
      unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
    rw [read8_write64_outside_range _ (base + 8) (by unfold Fits; omega) 0#64 (fun h => by
      unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
    rw [read8_write64_byte mem base (by unfold Fits; omega) v j hj8]
    apply BitVec.eq_of_toNat_eq
    have hpow : 2 ^ (8 * j) = 256 ^ j := by
      rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 by decide]
    have hex : (v.extractLsb' (8 * j) 8).toNat = (v.toNat / 2 ^ (8 * j)) % 2 ^ 8 := by
      simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]
    rw [hex, hpow]
    rfl
  · simp only [hj8, ↓reduceIte] at hbyte
    rw [hbyte]
    apply UInt8.eq_of_toBitVec_eq
    change _ = 0#8
    by_cases h24 : 24 ≤ j
    · have hadd : addr (base + j) = addr ((base + 24) + (j - 24)) := by congr 1; omega
      rw [hadd, read8_write64_byte _ (base + 24) (by unfold Fits; omega) 0#64 (j - 24) (by omega)]
      match j - 24, (by omega : j - 24 < 8) with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      | _ + 8, hbad => omega
    · rw [read8_write64_outside_range _ (base + 24) (by unfold Fits; omega) 0#64 (fun h => by
        unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
      by_cases h16 : 16 ≤ j
      · have hadd : addr (base + j) = addr ((base + 16) + (j - 16)) := by congr 1; omega
        rw [hadd, read8_write64_byte _ (base + 16) (by unfold Fits; omega) 0#64 (j - 16) (by omega)]
        match j - 16, (by omega : j - 16 < 8) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, hbad => omega
      · rw [read8_write64_outside_range _ (base + 16) (by unfold Fits; omega) 0#64 (fun h => by
          unfold Within at h; rw [addr_toNat_ofNat (by omega)] at h; omega)]
        have hadd : addr (base + j) = addr ((base + 8) + (j - 8)) := by congr 1; omega
        rw [hadd, read8_write64_byte _ (base + 8) (by unfold Fits; omega) 0#64 (j - 8) (by omega)]
        match j - 8, (by omega : j - 8 < 8) with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
        | _ + 8, hbad => omega

private theorem countAt_congr {m1 m2 : Lantern.Reference.Memory} {treeAddr : Nat}
    (heq : ∀ p, Within treeAddr 8 p → m1 p = m2 p) (hfit : Fits treeAddr 8) :
    DepositTreeRoot.countAt m1 treeAddr = DepositTreeRoot.countAt m2 treeAddr := by
  unfold DepositTreeRoot.countAt
  suffices h : ∀ w ≤ 8, ∀ off, off + w ≤ 8 → readLE m1 (treeAddr + off) w = readLE m2 (treeAddr + off) w from
    h 8 (Nat.le_refl 8) 0 (by omega)
  intro w hw off hoff
  induction w generalizing off with
  | zero => rfl
  | succ w ih =>
    unfold readLE
    have hbyte : byteAt m1 (treeAddr + off) = byteAt m2 (treeAddr + off) := by
      apply UInt8.eq_of_toBitVec_eq
      change m1 (addr (treeAddr + off)) = m2 (addr (treeAddr + off))
      exact heq _ (within_of_add hfit (by omega))
    have ih' := ih (by omega) (off + 1) (by omega)
    simp only [Nat.add_assoc] at ih' ⊢
    rw [hbyte, ih']

private theorem read64_addr_eq_countAt (mem : Arm64.Memory) (m : Lantern.Reference.Memory) (treeAddr : Nat)
    (hfit : Fits treeAddr 8)
    (heq : ∀ p, Within treeAddr 8 p → mem.read8 p = m p) :
    (mem.read64 (addr treeAddr)).toNat = DepositTreeRoot.countAt m treeAddr := by
  rw [read64_toNat_eq_u64At mem (fun p => mem.read8 p) (fun _ => rfl) treeAddr]
  exact countAt_congr heq hfit

private theorem countAt_div_pow (m : Lantern.Reference.Memory) (treeAddr : Nat) :
    ∀ h, (DepositTreeRoot.loopRun m treeAddr h).2.2 = DepositTreeRoot.countAt m treeAddr / 2 ^ h
  | 0 => by simp [DepositTreeRoot.loopRun]
  | h + 1 => by
    unfold DepositTreeRoot.loopRun DepositTreeRoot.loopStep
    dsimp only
    rw [countAt_div_pow m treeAddr h, Nat.div_div_eq_div_mul, ← Nat.pow_succ]

/-! ## Callee `lantern_e1_hash2` Composition & Public-Trace Witness -/

private def E1Trace (e : Contract.Env) (spFrame : BitVec 64) (a1 : E1Hash2.Args)
    (evs : List Event) : Prop :=
  ∃ evsSha obsActual sSha outSha, ∃ msg : ByteArray,
    msg.size = 64 ∧
    evs = E1Inner.preEvents { e with state := { e.state with sp := spFrame }, base := e.base + 224#64 } spFrame a1 ++
      [{ pc := e.base + 224#64 + 84#64, low := spFrame - 112#64, accesses := [],
         target := some (E1Inner.shaEntry e) }] ++
      evsSha ++
      [ { pc := e.base + 224#64 + 88#64, low := spFrame - 112#64,
          accesses := [⟨false, spFrame - 112#64, 8⟩, ⟨false, spFrame - 104#64, 8⟩], target := none },
        { pc := e.base + 224#64 + 92#64, low := spFrame, accesses := [], target := none } ] ∧
    evsSha = obsActual.map E1Inner.obsToEvent ∧
    Crypto.ARM64.Imported.CallInputs (E1Inner.shaEntry e) sSha msg ∧
    sSha.pc = E1Inner.shaEntry e ∧
    sSha.sp = spFrame - 112#64 ∧
    sSha.readReg64 .x0 = spFrame - 88#64 ∧
    sSha.readReg64 .x1 = addr a1.out ∧
    sSha.readReg64 .x30 = e.base + 224#64 + 88#64 ∧
    sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
    Crypto.ARM64.Imported.runWordsObserved
      (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 msg.size)) sSha =
      some (outSha, obsActual)

private theorem e1Trace_eq (e1 e2 : Contract.Env) (sp1 sp2 : BitVec 64) (a1 : E1Hash2.Args)
    (evs1 evs2 : List Event)
    (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes) (hsp : sp1 = sp2)
    (ht1 : E1Trace e1 sp1 a1 evs1) (ht2 : E1Trace e2 sp2 a1 evs2) :
    evs1 = evs2 := by
  rcases ht1 with ⟨evsSha1, obs1, sSha1, outSha1, msg1, hm1, hevs1, hevsSha1, hci1,
    hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_x30, hs1_off, hobs1⟩
  rcases ht2 with ⟨evsSha2, obs2, sSha2, outSha2, msg2, hm2, hevs2, hevsSha2, hci2,
    hs2_pc, hs2_sp, hs2_x0, hs2_x1, hs2_x30, hs2_off, hobs2⟩
  have hShaEntry : E1Inner.shaEntry e1 = E1Inner.shaEntry e2 := by
    simp only [E1Inner.shaEntry, hbase, htext]
  have hci2' : Crypto.ARM64.Imported.CallInputs (E1Inner.shaEntry e1) sSha2 msg2 :=
    hShaEntry.symm ▸ hci2
  have hpubCall : Crypto.ARM64.Imported.SamePublicCall sSha1 sSha2 :=
    { input := by rw [hs1_x0, hs2_x0, hsp]
      output := by rw [hs1_x1, hs2_x1]
      stack := by rw [hs1_sp, hs2_sp, hsp]
      link := by rw [hs1_x30, hs2_x30, hbase]
      offset := by rw [hs1_off, hs2_off] }
  have hcnt_eq : msg1.size = msg2.size := by omega
  obtain ⟨hobs_eq, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal (E1Inner.shaEntry e1) sSha1 sSha2
      msg1 msg2 hci1 hci2' hpubCall hcnt_eq outSha1 outSha2 obs1 obs2 hobs1 hobs2
  have hevsSha_eq : evsSha1 = evsSha2 := by rw [hevsSha1, hevsSha2, hobs_eq]
  rw [hevs1, hevs2]
  have hpre : E1Inner.preEvents { e1 with state := { e1.state with sp := sp1 }, base := e1.base + 224#64 } sp1 a1 =
      E1Inner.preEvents { e2 with state := { e2.state with sp := sp2 }, base := e2.base + 224#64 } sp2 a1 := by
    simp [E1Inner.preEvents, hbase, hsp]
  rw [hpre, hbase, hsp, hevsSha_eq, hShaEntry]

private structure E1CallRes (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (spFrame retAddr : BitVec 64) (sCall : Arm64.State) (a1 : E1Hash2.Args) where
  f : Arm64.State
  evs : List Event
  walk : DWalk (Arm64.Program.ofWords (e.base + 224#64) (E1Inner.linkedWords (E1Inner.immediate (e1Text e))) [] Arm64.noSyscalls)
    mkEvent 0 sCall f evs
  running : f.status = .Running
  pc : f.pc = retAddr
  sp : f.sp = spFrame
  nv : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = sCall.readReg64 (argReg k)
  x18 : f.readReg64 (argReg 18) = sCall.readReg64 (argReg 18)
  res : HoldsBytes (fun p => f.mem.read8 p) a1.out
    (DepositTreeRoot.hashPairBytes (bytesAt (fun p => sCall.mem.read8 p) a1.left 32)
      (bytesAt (fun p => sCall.mem.read8 p) a1.right 32))
  unchanged : ∀ p, ¬Within a1.out 32 p → ¬Within (spFrame.toNat - 528) 528 p →
    f.mem.read8 p = sCall.mem.read8 p
  perm : ∀ p, f.mem.perm p = sCall.mem.perm p
  lazy : ∀ p, sCall.mem.isLazyFree p = false → f.mem.isLazyFree p = false
  writes : ∀ p ∈ dataBytes e true evs, Within a1.out 32 p
  reads : ∀ p ∈ dataBytes e false evs, Within a1.left 32 p ∨ Within a1.right 32 p ∨ Within a1.out 32 p
  targets : ∀ ev ∈ evs, ∀ t, ev.target = some t → t = E1Inner.shaEntry e
  lowBound : ∀ ev ∈ evs, (spFrame - ev.low).toNat ≤ 528
  len : evs.length ≤ 9000
  trace : E1Trace e spFrame a1 evs

set_option maxRecDepth 4096 in
private noncomputable def eval_e1_call
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    (sCall : Arm64.State) (a1 : E1Hash2.Args)
    (hEntry : E1Hash2.entry m a1)
    (hLeftFoot : ∀ p, Within a1.left 32 p → stack e p ∨ Within a.tree 1032 p)
    (hRightFoot : ∀ p, Within a1.right 32 p → stack e p ∨ Within a.tree 1032 p)
    (hOutFoot : ∀ p, Within a1.out 32 p → stack e p ∨ Within a.out 32 p)
    (hLeftDisj : ∀ p, Within a1.left 32 p → ¬Within (spFrame.toNat - 528) 528 p)
    (hRightDisj : ∀ p, Within a1.right 32 p → ¬Within (spFrame.toNat - 528) 528 p)
    (hOutDisj : ∀ p, Within a1.out 32 p → ¬Within (spFrame.toNat - 528) 528 p)
    (hRun : sCall.status = .Running)
    (hPc : sCall.pc = e.base + 224#64)
    (hSp : sCall.sp = spFrame)
    (hX0 : sCall.readReg64 (argReg 0) = addr a1.left)
    (hX1 : sCall.readReg64 (argReg 1) = addr a1.right)
    (hX2 : sCall.readReg64 (argReg 2) = addr a1.out)
    (hX30 : sCall.readReg64 (argReg 30) = retAddr)
    (hMemPerm : ∀ p, sCall.mem.perm p = e.state.mem.perm p)
    (hMemLazy : ∀ p, e.state.mem.isLazyFree p = false → sCall.mem.isLazyFree p = false)
    (hMemImg : ∀ p, image e p → sCall.mem.read8 p = e.state.mem.read8 p) :
    E1CallRes e m a spFrame retAddr sCall a1 := by
  rcases hEntry with ⟨hLeft8, hLeftFit, hRight8, hRightFit, hOut8, hOutFit, _, _⟩
  rcases hfix with ⟨htext, _hentOff, _hmk, _hprog, hce1, hcsha, he1Loaded0, hshaLoaded0⟩
  have hplaced := hadm.placed
  have hroom := hadm.stackRoom
  have hspAl := hadm.spAligned
  let e1Prog := Arm64.Program.ofWords (e.base + 224#64) (E1Inner.linkedWords (E1Inner.immediate (e1Text e))) [] Arm64.noSyscalls
  let e1 : Contract.Env :=
    { state := sCall
      prog := e1Prog
      base := e.base + 224#64
      textBytes := e1Text e
      calleeName := e.calleeName
      mkEvent := E1Inner.mkEvent
      stackBytes := 528
      entryOffset := 0 }
  let mCall : Lantern.Reference.Memory := fun p => sCall.mem.read8 p
  have he1Base : E1Inner.shaEntry e1 = E1Inner.shaEntry e := shaEntry_e1 e htext
  have htextMin : 992 ≤ e.textBytes - 224 := htext.1
  have he1Loaded : e1Prog.CodeLoaded sCall.mem := by
    apply codeLoaded_of_read8_perm_lazy he1Loaded0
    · intro p hp
      have hp' : Within (e.base + 224#64).toNat (e1Text e) p := by
        have hlen : e1Prog.code.length = 96 := by
          change (Arm64.Program.ofWords (e.base + 224#64)
            (E1Inner.linkedWords (E1Inner.immediate (e1Text e)))).code.length = _
          rw [ofWords_code_length, E1Inner.linkedWords_length]
        have hb : e1Prog.base = e.base + 224#64 := rfl
        rw [hb, hlen] at hp
        exact within_of_within_sub (le_refl _) (by unfold e1Text; omega) hp
      exact hMemImg p (image_e1_to_caller e htext hplaced hp')
    · exact hMemPerm
    · exact hMemLazy
  have hshaLoaded : (Crypto.ARM64.Imported.program (E1Inner.shaEntry e1)).CodeLoaded sCall.mem := by
    rw [he1Base]
    apply codeLoaded_of_read8_perm_lazy hshaLoaded0
    · intro p hp
      apply hMemImg p
      unfold image Within
      unfold Within at hp
      have hlen : (Crypto.ARM64.Imported.program (E1Inner.shaEntry e)).code.length = 896 :=
        Crypto.ARM64.Imported.program_code_length _
      have hb : (Crypto.ARM64.Imported.program (E1Inner.shaEntry e)).base = E1Inner.shaEntry e := rfl
      rw [hlen, hb] at hp
      have hb288 : (E1Inner.shaEntry e).toNat = e.base.toNat + (e.textBytes - 896) := by
        unfold E1Inner.shaEntry
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : e.textBytes - 896 < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
      rw [hb288] at hp
      omega
    · exact hMemPerm
    · exact hMemLazy
  have hfix1 : E1Inner.fixEnv e1 :=
    ⟨htext, rfl, rfl, rfl, by rw [he1Base]; exact hcsha, hshaLoaded⟩
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 := spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hstk_e1_iff : ∀ p, stack e1 p ↔ Within (spFrame.toNat - 528) 528 p := fun p => by
    unfold stack Within
    simp only [e1, hSp]
    omega
  have hPermRead : ∀ p, stack e p ∨ Within a.tree 1032 p ∨ Within a.out 32 p →
      sCall.mem.canRead p 1 = true := by
    intro p hp
    apply canRead1_of_perm_lazy (hMemPerm p) (hMemLazy p)
    rcases hp with hstk | htr | hout
    · exact (hadm.stackPerm p (by simpa [hadm.stackBytes] using hstk)).1
    · exact hadm.readPerm p htr
    · exact (hadm.writePerm p hout).1
  have hPermWrite : ∀ p, stack e p ∨ Within a.out 32 p →
      sCall.mem.canRead p 1 = true ∧ sCall.mem.canWrite p 1 = true := by
    intro p hp
    refine ⟨canRead1_of_perm_lazy (hMemPerm p) (hMemLazy p) ?_,
      canWrite1_of_perm_lazy (hMemPerm p) (hMemLazy p) ?_⟩
    · rcases hp with hstk | hout
      · exact (hadm.stackPerm p (by simpa [hadm.stackBytes] using hstk)).1
      · exact (hadm.writePerm p hout).1
    · rcases hp with hstk | hout
      · exact (hadm.stackPerm p (by simpa [hadm.stackBytes] using hstk)).2
      · exact (hadm.writePerm p hout).2
  have hstk1_to_caller : ∀ p, stack e1 p → stack e p := fun p hp => by
    have hw := (hstk_e1_iff p).mp hp
    unfold Within at hw
    exact stack_e1_to_caller e hadm.stackBytes hroom spFrame hspF ⟨hw.1, by omega⟩
  have hadm1 : Admissible (E1Hash2.argsList a1) (E1Hash2.spec.stackBound .arm64 mCall a1)
      (E1Hash2.spec.readable mCall a1) (E1Hash2.spec.writable mCall a1) e1 mCall :=
    { loaded := he1Loaded
      placed := by
        have hb : (e.base + 224#64).toNat = e.base.toNat + 224 := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        change (e.base + 224#64).toNat + (e.textBytes - 224) ≤ 2 ^ 64
        rw [hb]; omega
      running := hRun
      pc := by simpa [e1] using hPc
      memory := fun _ => rfl
      argCount := by simp [E1Hash2.argsList]
      argRegs := fun i hi => by
        match i with
        | 0 => exact hX0
        | 1 => exact hX1
        | 2 => exact hX2
        | _ + 3 => change _ < 3 at hi; omega
      argFit := fun x hx => by
        simp [E1Hash2.argsList] at hx
        rcases hx with rfl | rfl | rfl
        · unfold Fits at hLeftFit; omega
        · unfold Fits at hRightFit; omega
        · unfold Fits at hOutFit; omega
      spAligned := by
        change sCall.sp.toNat % 16 = 0
        rw [hSp, hspF_toNat]
        omega
      stackBytes := rfl
      stackRoom := by
        change 528 ≤ sCall.sp.toNat
        rw [hSp, hspF_toNat]; omega
      stackApart := fun p hp => by
        have hstk_c : stack e p := hstk1_to_caller p hp
        have hstk_w := (hstk_e1_iff p).mp hp
        have hap := hadm.stackApart p (by simpa [hadm.stackBytes] using hstk_c)
        refine ⟨fun himg => hap.1 (image_e1_to_caller e htext hplaced (by unfold image at himg; exact himg)),
          ?_, ?_⟩
        · rintro (hl | hr)
          · exact hLeftDisj p hl hstk_w
          · exact hRightDisj p hr hstk_w
        · intro ho; exact hOutDisj p ho hstk_w
      dataApart := fun p hw himg => by
        have himg_c := image_e1_to_caller e htext hplaced (by unfold image at himg; exact himg)
        rcases hOutFoot p hw with hstk | hout
        · exact (hadm.stackApart p (by simpa [hadm.stackBytes] using hstk)).1 himg_c
        · exact hadm.dataApart p hout himg_c
      stackPerm := fun p hp =>
        hPermWrite p (Or.inl (hstk1_to_caller p hp))
      readPerm := fun p hp => by
        rcases hp with hl | hr
        · rcases hLeftFoot p hl with hstk | htr
          · exact hPermRead p (Or.inl hstk)
          · exact hPermRead p (Or.inr (Or.inl htr))
        · rcases hRightFoot p hr with hstk | htr
          · exact hPermRead p (Or.inl hstk)
          · exact hPermRead p (Or.inr (Or.inl htr))
      writePerm := fun p hp =>
        hPermWrite p (hOutFoot p hp) }
  have hEval := E1Inner.eval_e1_fn e1 mCall a1 hLeft8 hLeftFit hRight8 hRightFit hOut8 hOutFit
    hfix1 hadm1
  rcases Classical.indefiniteDescription _ hEval with ⟨evs, hrest⟩
  rcases Classical.indefiniteDescription _ hrest with ⟨f, hwalk, hguar, hret, hlen, hf_perm, hf_lazy, hsha⟩
  rcases hguar with ⟨⟨_, hRes⟩, hWr, hRd, hUnch, _, _, _, hStk, hStp, _⟩
  have hDWalk : DWalk e1Prog mkEvent 0 sCall f evs := by
    have hmkEq : E1Inner.mkEvent = mkEvent := rfl
    rw [← hmkEq]
    exact hwalk
  have hPermLazy : (∀ p, f.mem.perm p = sCall.mem.perm p) ∧
      (∀ p, sCall.mem.isLazyFree p = false → f.mem.isLazyFree p = false) := ⟨hf_perm, hf_lazy⟩
  have hFilterSub : ∀ p, (!decide (stack e p) && !decide (image e p)) = true →
      (!decide (stack e1 p) && !decide (image e1 p)) = true := by
    intro p hp
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hp ⊢
    exact ⟨fun hs => hp.1 (hstk1_to_caller p hs),
      fun hi => hp.2 (image_e1_to_caller e htext hplaced (by unfold image at hi; exact hi))⟩
  have hDataSub : ∀ b p, p ∈ dataBytes e b evs → p ∈ dataBytes e1 b evs := by
    intro b p hp
    simp only [dataBytes, List.mem_filter] at hp ⊢
    exact ⟨hp.1, hFilterSub p hp.2⟩
  have hLow : ∀ ev ∈ evs, (spFrame - ev.low).toNat ≤ 528 := by
    intro ev hev
    rw [project] at hStk
    have hle : stackUse e1 evs ≤ 528 := by simpa [E1Hash2.spec] using hStk
    have hmem_fold : ∀ (xs : List Event) (init : Nat),
        (xs.map fun x => (e1.state.sp - x.low).toNat).foldl max init ≤ 528 →
        ∀ x ∈ xs, (e1.state.sp - x.low).toNat ≤ 528 := by
      intro xs
      induction xs with
      | nil => intro init _ x hx; cases hx
      | cons hd tl ih =>
        intro init hfl x hx
        simp only [List.map_cons, List.foldl_cons] at hfl
        have hhd_le : ∀ (ys : List Nat) (a b : Nat), a ≤ b → a ≤ List.foldl max b ys := by
          intro ys
          induction ys with
          | nil => intro a b hab; exact hab
          | cons y ys ih2 =>
            intro a b hab
            simp only [List.foldl_cons]
            exact ih2 a (max b y) (Nat.le_trans hab (Nat.le_max_left _ _))
        rcases List.mem_cons.mp hx with rfl | htl
        · have := hhd_le (tl.map fun x => (e1.state.sp - x.low).toNat)
            (max init (e1.state.sp - x.low).toNat) (max init (e1.state.sp - x.low).toNat) (Nat.le_refl _)
          omega
        · exact ih (max init (e1.state.sp - hd.low).toNat) hfl x htl
    have hl := hmem_fold evs 0 hle ev hev
    change (e1.state.sp - ev.low).toNat ≤ 528 at hl
    rw [hSp] at hl
    exact hl
  have hTgt : ∀ ev ∈ evs, ∀ t, ev.target = some t → t = E1Inner.shaEntry e := by
    rcases hsha with ⟨evsSha, obsActual, sSha, outSha, hevs_eq, hevsSha_eq, _⟩
    intro ev hev t ht
    rw [hevs_eq] at hev
    simp only [List.mem_append] at hev
    rcases hev with ((h1 | h2) | h3) | h4
    · dsimp only [E1Inner.preEvents] at h1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp at ht
    · simp only [List.mem_singleton] at h2
      rw [h2] at ht
      simp only [Option.some.injEq] at ht
      rw [← ht]
      exact he1Base
    · rw [hevsSha_eq, List.mem_map] at h3
      obtain ⟨_, _, rfl⟩ := h3
      simp [E1Inner.obsToEvent] at ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with rfl | rfl <;> simp at ht
  have hTrace : E1Trace e spFrame a1 evs := by
    rcases hsha with ⟨evsSha, obsActual, sSha, outSha, hevs_eq, hevsSha_eq, hci, hs_pc, hs_sp,
      hs_x0, hs_x1, hs_x30, hs_off, hobs⟩
    have hs_sp' : sSha.sp = spFrame - 112#64 := by simpa [e1, hSp] using hs_sp
    have hs_x0' : sSha.readReg64 .x0 = spFrame - 88#64 := by simpa [e1, hSp] using hs_x0
    have hsz : (bytesAt mCall a1.left 32 ++ bytesAt mCall a1.right 32).size = 64 := by
      rw [ByteArray.size_append, bytesAt_size, bytesAt_size]
    rw [he1Base] at hs_pc hci
    refine ⟨evsSha, obsActual, sSha, outSha,
      bytesAt mCall a1.left 32 ++ bytesAt mCall a1.right 32, hsz, ?_, hevsSha_eq, hci,
      hs_pc, hs_sp', hs_x0', hs_x1, hs_x30, hs_off, hobs⟩
    rw [hevs_eq]
    have hpreEq : E1Inner.preEvents e1 e1.state.sp a1 =
        E1Inner.preEvents { e with state := { e.state with sp := spFrame }, base := e.base + 224#64 } spFrame a1 := by
      simp [E1Inner.preEvents, e1, hSp]
    rw [hpreEq, he1Base]
    dsimp only [e1]
    rw [hSp]
  have hf_pc' : f.pc = retAddr := by
    have hpc1 := hret.1
    change f.pc = Contract.ret e1 at hpc1
    simpa [Contract.ret, e1, hX30] using hpc1
  have hf_sp' : f.sp = spFrame := by
    have hsp1 := hret.2.1
    change f.sp = e1.state.sp at hsp1
    simpa [e1, hSp] using hsp1
  have hRes' : HoldsBytes (fun p => f.mem.read8 p) a1.out
      (DepositTreeRoot.hashPairBytes (bytesAt (fun p => sCall.mem.read8 p) a1.left 32)
        (bytesAt (fun p => sCall.mem.read8 p) a1.right 32)) := by
    rw [E1Hash2.hashPairDigest_eq_sha256] at hRes
    exact hRes
  have hUnch' : ∀ p, ¬Within a1.out 32 p → ¬Within (spFrame.toNat - 528) 528 p →
      f.mem.read8 p = sCall.mem.read8 p := by
    intro p hnw hns
    have hnw1 : ¬E1Hash2.spec.writable mCall a1 p := by
      simpa [E1Hash2.spec, E1Hash2.writable] using hnw
    have hrf1 : ¬E1Hash2.spec.resourceFootprint mCall a1 p := by simp [E1Hash2.spec]
    have hns1 : ¬stack e1 p := fun hs => hns ((hstk_e1_iff p).mp hs)
    exact hUnch p hnw1 hrf1 hns1
  have hWr' : ∀ p ∈ dataBytes e true evs, Within a1.out 32 p := by
    intro p hp
    have hw := hWr p (hDataSub true p hp)
    simpa [E1Hash2.spec, E1Hash2.writable] using hw
  have hRd' : ∀ p ∈ dataBytes e false evs, Within a1.left 32 p ∨ Within a1.right 32 p ∨ Within a1.out 32 p := by
    intro p hp
    have hr := hRd p (hDataSub false p hp)
    simpa [E1Hash2.spec, E1Hash2.readable, E1Hash2.writable, or_assoc] using hr
  exact
    { f := f
      evs := evs
      walk := hDWalk
      running := hwalk.alive
      pc := hf_pc'
      sp := hf_sp'
      nv := fun k hk1 hk2 => hret.2.2.1 k hk1 hk2
      x18 := hret.2.2.2
      res := hRes'
      unchanged := hUnch'
      perm := hPermLazy.1
      lazy := hPermLazy.2
      writes := hWr'
      reads := hRd'
      targets := hTgt
      lowBound := hLow
      len := by change evs.length ≤ 9000 at hlen; exact hlen
      trace := hTrace }

/-! ## Prologue, Loop Iteration, Loop, and Epilogue -/

private structure LoopInv (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (spFrame retAddr : BitVec 64) (h : Nat) (s : Arm64.State) : Prop where
  running : s.status = .Running
  pc : s.pc = if h < 32 then e.base + 64#64 else e.base + 160#64
  sp : s.sp = spFrame
  x19 : s.readReg64 (argReg 19) = addr a.tree
  x20 : s.readReg64 (argReg 20) = addr a.out
  x21 : s.readReg64 (argReg 21) = BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2
  x22 : s.readReg64 (argReg 22) = BitVec.ofNat 64 h
  x18 : s.readReg64 (argReg 18) = e.state.readReg64 (argReg 18)
  nodeBytes : HoldsBytes (fun p => s.mem.read8 p) (spFrame.toNat + 96)
    (DepositTreeRoot.loopRun m a.tree h).1
  zeroBytes : HoldsBytes (fun p => s.mem.read8 p) (spFrame.toNat + 128)
    (DepositTreeRoot.loopRun m a.tree h).2.1
  savedX19 : s.mem.read64 (spFrame + 16#64) = e.state.readReg64 (argReg 19)
  savedX20 : s.mem.read64 (spFrame + 24#64) = e.state.readReg64 (argReg 20)
  savedX21 : s.mem.read64 (spFrame + 32#64) = e.state.readReg64 (argReg 21)
  savedX22 : s.mem.read64 (spFrame + 40#64) = e.state.readReg64 (argReg 22)
  savedX23 : s.mem.read64 (spFrame + 48#64) = e.state.readReg64 (argReg 23)
  savedX24 : s.mem.read64 (spFrame + 56#64) = e.state.readReg64 (argReg 24)
  savedX25 : s.mem.read64 (spFrame + 64#64) = e.state.readReg64 (argReg 25)
  savedX26 : s.mem.read64 (spFrame + 72#64) = e.state.readReg64 (argReg 26)
  savedX27 : s.mem.read64 (spFrame + 80#64) = e.state.readReg64 (argReg 27)
  savedX28 : s.mem.read64 (spFrame + 88#64) = e.state.readReg64 (argReg 28)
  savedX29 : s.mem.read64 spFrame = e.state.readReg64 (argReg 29)
  savedX30 : s.mem.read64 (spFrame + 8#64) = retAddr
  treePres : ∀ p, Within a.tree 1032 p → s.mem.read8 p = m p
  imgPres : ∀ p, image e p → s.mem.read8 p = e.state.mem.read8 p
  unchanged : ∀ p, ¬stack e p → ¬Within a.out 32 p → s.mem.read8 p = e.state.mem.read8 p
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false

private theorem read64_write64_same (mem : Arm64.Memory) (base : Nat) (hfit : Fits base 8)
    (v : BitVec 64) :
    (mem.write64 (addr base) v).read64 (addr base) = v := by
  simp only [Arm64.Memory.read64]
  have ha : ∀ j < 8, addr base + BitVec.ofNat 64 j = addr (base + j) := fun j hj =>
    addr_add_nat base j (by unfold Fits at hfit; omega)
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, ha 0 (by omega), read8_write64_byte mem base hfit v 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ha 1 (by omega), read8_write64_byte mem base hfit v 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, ha 2 (by omega), read8_write64_byte mem base hfit v 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ha 3 (by omega), read8_write64_byte mem base hfit v 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ha 4 (by omega), read8_write64_byte mem base hfit v 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, ha 5 (by omega), read8_write64_byte mem base hfit v 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, ha 6 (by omega), read8_write64_byte mem base hfit v 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ha 7 (by omega), read8_write64_byte mem base hfit v 7 (by omega)]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  by_cases h0 : i < 8
  · simp [h0, BitVec.getLsbD_eq_getElem, hi]
  · by_cases h1 : i - 8 < 8
    · simp [h0, h1, show 8 * 1 + (i - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
    · by_cases h2 : i - 8 - 8 < 8
      · simp [h0, h1, h2, show 8 * 2 + (i - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
      · by_cases h3 : i - 8 - 8 - 8 < 8
        · simp [h0, h1, h2, h3, show 8 * 3 + (i - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
        · by_cases h4 : i - 8 - 8 - 8 - 8 < 8
          · simp [h0, h1, h2, h3, h4, show 8 * 4 + (i - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
          · by_cases h5 : i - 8 - 8 - 8 - 8 - 8 < 8
            · simp [h0, h1, h2, h3, h4, h5, show 8 * 5 + (i - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
            · by_cases h6 : i - 8 - 8 - 8 - 8 - 8 - 8 < 8
              · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 6 + (i - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]
              · simp [h0, h1, h2, h3, h4, h5, h6, show 8 * 7 + (i - 8 - 8 - 8 - 8 - 8 - 8 - 8) = i by omega, BitVec.getLsbD_eq_getElem, hi]

private theorem read64_write64_disj (mem : Arm64.Memory) (b1 b2 : Nat) (h1 : Fits b1 8) (h2 : Fits b2 8)
    (hdisj : b1 + 8 ≤ b2 ∨ b2 + 8 ≤ b1) (v : BitVec 64) :
    (mem.write64 (addr b1) v).read64 (addr b2) = mem.read64 (addr b2) := by
  unfold Fits at h1 h2
  simp only [Arm64.Memory.read64]
  have hr : ∀ k < 8, (mem.write64 (addr b1) v).read8 (addr b2 + BitVec.ofNat 64 k) =
      mem.read8 (addr b2 + BitVec.ofNat 64 k) := fun k hk => by
    rw [addr_add_nat b2 k (by omega)]
    exact read8_write64_outside_range mem b1 (by unfold Fits; omega) v (fun hw => by
      unfold Within at hw; rw [addr_toNat_ofNat (by omega)] at hw; omega)
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hr 7 (by omega)]

private theorem read64_of_read8_eq (m1 m2 : Arm64.Memory) (base : Nat) (hfit : Fits base 8)
    (h : ∀ p, Within base 8 p → m1.read8 p = m2.read8 p) :
    m1.read64 (addr base) = m2.read64 (addr base) := by
  unfold Fits at hfit
  simp only [Arm64.Memory.read64]
  have hr : ∀ k < 8, m1.read8 (addr base + BitVec.ofNat 64 k) = m2.read8 (addr base + BitVec.ofNat 64 k) :=
    fun k hk => by
      rw [addr_add_nat base k (by omega)]
      exact h _ (within_sub_range (by omega) (by omega))
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hr 0 (by omega),
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hr 1 (by omega),
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, hr 2 (by omega),
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hr 3 (by omega),
    show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hr 4 (by omega),
    show (5#64 : BitVec 64) = BitVec.ofNat 64 5 from rfl, hr 5 (by omega),
    show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, hr 6 (by omega),
    show (7#64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, hr 7 (by omega)]

private theorem addr_spFrame_off {spFrame : BitVec 64} {off : Nat} (hlt : spFrame.toNat + off < 2 ^ 64) :
    addr (spFrame.toNat + off) = spFrame + BitVec.ofNat 64 off := by
  apply BitVec.eq_of_toNat_eq
  rw [addr_toNat_ofNat hlt, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem write64_spFrame_read8_outside (mem : Arm64.Memory) (spFrame : BitVec 64)
    (off : Nat) (hoff : off + 8 ≤ 192) (hlt : spFrame.toNat + 192 ≤ 2 ^ 64)
    (v : BitVec 64) {p : BitVec 64} (hout : ¬Within spFrame.toNat 192 p) :
    (mem.write64 (spFrame + BitVec.ofNat 64 off) v).read8 p = mem.read8 p := by
  rw [← addr_spFrame_off (by omega)]
  apply read8_write64_outside_range mem (spFrame.toNat + off) (by unfold Fits; omega) v
  intro hw
  exact hout (within_of_within_sub (by omega) (by omega) hw)

private theorem dwalk_flat_step' (e : Contract.Env) (inst : Arm64.Instr) (s fEnd : Arm64.State)
    (evsTail : List Event)
    (hrun : s.status = .Running)
    (hfetch : e.prog.fetchMem s.mem s.pc = some inst)
    (hnr : isReturn inst = false)
    (hnc : isCall inst = false)
    (hrest : DWalk e.prog e.mkEvent 0 (e.prog.evalInst inst s) fEnd evsTail) :
    DWalk e.prog e.mkEvent 0 s fEnd (e.mkEvent inst s :: evsTail) := by
  refine .step hrun hfetch (fun ⟨hr, _⟩ => by rw [hr] at hnr; cases hnr) ?_
  rw [depthAfter_flat 0 hnr hnc]
  exact hrest

private def prologueEvs (e : Contract.Env) (spFrame : BitVec 64) (a : Args) : List Event :=
  [ { pc := e.base + 0#64, low := e.state.sp, accesses := [⟨true, spFrame, 8⟩, ⟨true, spFrame + 8#64, 8⟩], target := none },
    { pc := e.base + 4#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 8#64, low := spFrame, accesses := [⟨true, spFrame + 16#64, 8⟩, ⟨true, spFrame + 24#64, 8⟩], target := none },
    { pc := e.base + 12#64, low := spFrame, accesses := [⟨true, spFrame + 32#64, 8⟩, ⟨true, spFrame + 40#64, 8⟩], target := none },
    { pc := e.base + 16#64, low := spFrame, accesses := [⟨true, spFrame + 48#64, 8⟩, ⟨true, spFrame + 56#64, 8⟩], target := none },
    { pc := e.base + 20#64, low := spFrame, accesses := [⟨true, spFrame + 64#64, 8⟩, ⟨true, spFrame + 72#64, 8⟩], target := none },
    { pc := e.base + 24#64, low := spFrame, accesses := [⟨true, spFrame + 80#64, 8⟩, ⟨true, spFrame + 88#64, 8⟩], target := none },
    { pc := e.base + 28#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 32#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 36#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 40#64, low := spFrame, accesses := [⟨true, spFrame + 96#64, 8⟩, ⟨true, spFrame + 104#64, 8⟩], target := none },
    { pc := e.base + 44#64, low := spFrame, accesses := [⟨true, spFrame + 112#64, 8⟩, ⟨true, spFrame + 120#64, 8⟩], target := none },
    { pc := e.base + 48#64, low := spFrame, accesses := [⟨true, spFrame + 128#64, 8⟩, ⟨true, spFrame + 136#64, 8⟩], target := none },
    { pc := e.base + 52#64, low := spFrame, accesses := [⟨true, spFrame + 144#64, 8⟩, ⟨true, spFrame + 152#64, 8⟩], target := none },
    { pc := e.base + 56#64, low := spFrame, accesses := [⟨false, addr a.tree, 8⟩], target := none },
    { pc := e.base + 60#64, low := spFrame, accesses := [], target := none } ]

private theorem prologueEvs_props (e : Contract.Env) (spFrame : BitVec 64) (a : Args)
    (hsb : e.stackBytes = 720) (hroom : 720 ≤ e.state.sp.toNat)
    (hspF : spFrame = e.state.sp - 192#64) (hTreeFit : Fits a.tree 1032) :
    (∀ p ∈ dataBytes e true (prologueEvs e spFrame a), False) ∧
    (∀ p ∈ dataBytes e false (prologueEvs e spFrame a), Within a.tree 1032 p) ∧
    (∀ ev ∈ prologueEvs e spFrame a, ev.target = none) ∧
    (∀ ev ∈ prologueEvs e spFrame a, (e.state.sp - ev.low).toNat ≤ 720) := by
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hstkOff : ∀ off j, off + 8 ≤ 192 → j < 8 → stack e (spFrame + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off j hoff hj
    have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
    have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
    rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
    have hwt : Within (spFrame.toNat + (off + j)) 1 (addr (spFrame.toNat + off + j)) := by
      unfold Within
      rw [addr_toNat_ofNat (by omega)]
      omega
    exact stack_of_spFrame_within e hsb hroom spFrame hspF (off + j) 1 (by omega) hwt
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, prologueEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hw⟩, hp_mem⟩, hnotStk, _⟩
    rw [DataAccess.addresses, List.mem_map] at hp_mem
    rcases hp_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hwt : acc.write = true := by simpa using hw
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    · rcases hacc with rfl | rfl
      · exact absurd (by simpa using hstkOff 0 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 8 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 16 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 24 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 32 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 40 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 48 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 56 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 64 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 72 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 80 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 88 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 96 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 104 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 112 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 120 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 128 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 136 j (by omega) hj) hnotStk
    · rcases hacc with rfl | rfl
      · exact absurd (hstkOff 144 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 152 j (by omega) hj) hnotStk
    · subst hacc; simp at hwt
  · intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, prologueEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hw⟩, hp_mem⟩, _, _⟩
    rw [DataAccess.addresses, List.mem_map] at hp_mem
    rcases hp_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hwf : acc.write = false := by simpa using hw
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · subst hacc
      dsimp only at hj ⊢
      rw [addr_add_nat a.tree j (by unfold Fits at hTreeFit; omega)]
      exact within_of_add hTreeFit (by omega)
  · intro ev hev
    simp only [prologueEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · intro ev hev
    simp only [prologueEvs, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [BitVec.sub_self]; decide
    all_goals (rw [hspF]; bv_omega)

private structure PrologueMid (e : Contract.Env) (a : Args) (spFrame retAddr : BitVec 64)
    (s8 : Arm64.State) : Prop where
  running : s8.status = .Running
  pc : s8.pc = e.base + 32#64
  sp : s8.sp = spFrame
  x1 : s8.readReg64 (.gpr 1#5) = addr a.out
  x18 : s8.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5)
  x19 : s8.readReg64 (.gpr 19#5) = addr a.tree
  savedX19 : s8.mem.read64 (spFrame + 16#64) = e.state.readReg64 (argReg 19)
  savedX20 : s8.mem.read64 (spFrame + 24#64) = e.state.readReg64 (argReg 20)
  savedX21 : s8.mem.read64 (spFrame + 32#64) = e.state.readReg64 (argReg 21)
  savedX22 : s8.mem.read64 (spFrame + 40#64) = e.state.readReg64 (argReg 22)
  savedX23 : s8.mem.read64 (spFrame + 48#64) = e.state.readReg64 (argReg 23)
  savedX24 : s8.mem.read64 (spFrame + 56#64) = e.state.readReg64 (argReg 24)
  savedX25 : s8.mem.read64 (spFrame + 64#64) = e.state.readReg64 (argReg 25)
  savedX26 : s8.mem.read64 (spFrame + 72#64) = e.state.readReg64 (argReg 26)
  savedX27 : s8.mem.read64 (spFrame + 80#64) = e.state.readReg64 (argReg 27)
  savedX28 : s8.mem.read64 (spFrame + 88#64) = e.state.readReg64 (argReg 28)
  savedX29 : s8.mem.read64 spFrame = e.state.readReg64 (argReg 29)
  savedX30 : s8.mem.read64 (spFrame + 8#64) = retAddr
  out : ∀ p, ¬Within spFrame.toNat 192 p → s8.mem.read8 p = e.state.mem.read8 p
  perm : ∀ p, s8.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s8.mem.isLazyFree p = false

private def prologueSaveEvs (e : Contract.Env) (spFrame : BitVec 64) : List Event :=
  [ { pc := e.base + 0#64, low := e.state.sp,
      accesses := [⟨true, spFrame, 8⟩, ⟨true, spFrame + 8#64, 8⟩], target := none },
    { pc := e.base + 4#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 8#64, low := spFrame,
      accesses := [⟨true, spFrame + 16#64, 8⟩, ⟨true, spFrame + 24#64, 8⟩], target := none },
    { pc := e.base + 12#64, low := spFrame,
      accesses := [⟨true, spFrame + 32#64, 8⟩, ⟨true, spFrame + 40#64, 8⟩], target := none },
    { pc := e.base + 16#64, low := spFrame,
      accesses := [⟨true, spFrame + 48#64, 8⟩, ⟨true, spFrame + 56#64, 8⟩], target := none },
    { pc := e.base + 20#64, low := spFrame,
      accesses := [⟨true, spFrame + 64#64, 8⟩, ⟨true, spFrame + 72#64, 8⟩], target := none },
    { pc := e.base + 24#64, low := spFrame,
      accesses := [⟨true, spFrame + 80#64, 8⟩, ⟨true, spFrame + 88#64, 8⟩], target := none },
    { pc := e.base + 28#64, low := spFrame, accesses := [], target := none } ]

private def prologueInitEvs (e : Contract.Env) (spFrame : BitVec 64) (a : Args) : List Event :=
  [ { pc := e.base + 32#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 36#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 40#64, low := spFrame,
      accesses := [⟨true, spFrame + 96#64, 8⟩, ⟨true, spFrame + 104#64, 8⟩], target := none },
    { pc := e.base + 44#64, low := spFrame,
      accesses := [⟨true, spFrame + 112#64, 8⟩, ⟨true, spFrame + 120#64, 8⟩], target := none },
    { pc := e.base + 48#64, low := spFrame,
      accesses := [⟨true, spFrame + 128#64, 8⟩, ⟨true, spFrame + 136#64, 8⟩], target := none },
    { pc := e.base + 52#64, low := spFrame,
      accesses := [⟨true, spFrame + 144#64, 8⟩, ⟨true, spFrame + 152#64, 8⟩], target := none },
    { pc := e.base + 56#64, low := spFrame,
      accesses := [⟨false, addr a.tree, 8⟩], target := none },
    { pc := e.base + 60#64, low := spFrame, accesses := [], target := none } ]

private theorem prologueEvs_eq_split (e : Contract.Env) (spFrame : BitVec 64) (a : Args) :
    prologueEvs e spFrame a = prologueSaveEvs e spFrame ++ prologueInitEvs e spFrame a := rfl

set_option maxHeartbeats 1600000 in
private theorem run_prologue_save
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64) (hretAddr : retAddr = ret e) :
    ∃ s8, PrologueMid e a spFrame retAddr s8 ∧
      (∀ {fEnd : Arm64.State} {evsTail : List Event},
        DWalk e.prog e.mkEvent 0 s8 fEnd evsTail →
        DWalk e.prog e.mkEvent 0 e.state fEnd (prologueSaveEvs e spFrame ++ evsTail)) := by
  rcases hfix with ⟨htext, hentOff, hmk, hprog, _hce1, _hcsha, _he1L, _hshaL⟩
  have hcl : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hroom := hadm.stackRoom
  have hspAl : e.state.spAligned = true := E1Inner.spAligned_of_mod16 hadm.spAligned
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by
    have := e.state.sp.isLt; omega
  have hspFAl : spFrame.toNat % 16 = 0 := by
    rw [hspF_toNat]; have := hadm.spAligned; omega
  have hspSub : e.state.sp + (-192#64) = spFrame := by rw [hspF]; bv_omega
  have hpc0 : e.state.pc = e.base := by simpa [hentOff] using hadm.pc
  have hx0 : e.state.readReg64 (argReg 0) = addr a.tree := by
    simpa [argsList, DepositTreeRoot.argsList] using hadm.argRegs 0 (by simp [argsList, DepositTreeRoot.argsList])
  have hx1 : e.state.readReg64 (argReg 1) = addr a.out := by
    simpa [argsList, DepositTreeRoot.argsList] using hadm.argRegs 1 (by simp [argsList, DepositTreeRoot.argsList])
  have hcw_stack : ∀ (mem' : Arm64.Memory),
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      ∀ off, off + 8 ≤ 192 → mem'.canWrite (spFrame + BitVec.ofNat 64 off) 8 = true :=
    fun mem' hp hl off hoff =>
      canWrite8_of_perm_lazy e.state.mem mem' _ hp hl (fun j hj => by
        have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
        have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
        rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
        exact (hadm.stackPerm _ (by
          have hwt : Within (spFrame.toNat + (off + j)) 1 (addr (spFrame.toNat + off + j)) := by
            unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          simpa [hadm.stackBytes] using
            stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF (off + j) 1 (by omega) hwt)).2)
  have hcl_of_mem : ∀ mem' : Arm64.Memory,
      (∀ p, ¬stack e p → mem'.read8 p = e.state.mem.read8 p) →
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' := fun mem' hnr hp hl => by
    apply codeLoaded_of_read8_perm_lazy hcl
    · intro p hwithin
      apply hnr p
      intro hstk
      have hw' : Within e.base.toNat 224 p := by
        have hlen192 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 224 := by
          rw [ofWords_code_len, linkedWords_length]
        have hbase : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
        rw [hlen192, hbase] at hwithin; exact hwithin
      exact (hadm.stackApart p (by simpa [hadm.stackBytes] using hstk)).1
        (by unfold image; exact within_of_within_sub (le_refl _) (by have := htext.1; unfold e1Text at this; omega) hw')
    · exact hp
    · exact hl
  have hf : ∀ (mem' : Arm64.Memory),
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' →
      ∀ k : Fin 56, ∀ inst, decode linkedArr[k.val] = some inst →
      e.prog.fetchMem mem' (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := fun mem' hcl' k inst hdec => by
    rw [hprog]; exact fetch_caller e.base mem' hcl' k inst hdec
  let s0 := e.state
  obtain ⟨s1, hs1_def⟩ : ∃ x, x = e.prog.evalInst i0 s0 := ⟨_, rfl⟩
  have hev0 : s1 = (((s0.setMem ((s0.mem.write64 spFrame (s0.readReg64 (.gpr 29#5))).write64
      (spFrame + 8#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp spFrame).advancePC) := by
    rw [hs1_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i0 s0 = _
    rw [i0, exec_stp_sp_pre_x64 _ _ _ s0 hspAl
      (by rw [hspSub, ← BitVec.add_zero spFrame]; exact hcw_stack s0.mem (fun _ => rfl) (fun _ h => h) 0 (by omega))
      (by rw [hspSub]; exact hcw_stack s0.mem (fun _ => rfl) (fun _ h => h) 8 (by omega)), hspSub]
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev0, mem_advancePC, mem_writeReg64, mem_setMem, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := by
    intro p hp; rw [hev0, mem_advancePC, mem_writeReg64, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hs1_out : ∀ p, ¬Within spFrame.toNat 192 p → s1.mem.read8 p = s0.mem.read8 p := by
    intro p hp; rw [hev0, mem_advancePC, mem_writeReg64, mem_setMem]
    have h1 := write64_spFrame_read8_outside (s0.mem.write64 spFrame (s0.readReg64 (.gpr 29#5))) spFrame 8 (by omega) hspF_lt (s0.readReg64 (.gpr 30#5)) hp
    have h0 := write64_spFrame_read8_outside s0.mem spFrame 0 (by omega) hspF_lt (s0.readReg64 (.gpr 29#5)) hp
    change (Arm64.Memory.write64 _ (spFrame + BitVec.ofNat 64 8) _).read8 p = _ at h1
    change (Arm64.Memory.write64 _ (spFrame + BitVec.ofNat 64 0) _).read8 p = _ at h0
    rw [h1]; simpa using h0
  obtain ⟨s2, hs2_def⟩ : ∃ x, x = e.prog.evalInst i1 s1 := ⟨_, rfl⟩
  have hev1 : s2 = (s1.writeReg64 (.gpr 29#5) spFrame).advancePC := by
    rw [hs2_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i1 s1 = _
    rw [i1, exec_add_sp_imm64 _ 0#12 s1, show s1.sp = spFrame by rw [hev0]; rfl]; simp
  obtain ⟨s3, hs3_def⟩ : ∃ x, x = e.prog.evalInst i2 s2 := ⟨_, rfl⟩
  have hs2_sp : s2.sp = spFrame := by rw [hev1, sp_advancePC, sp_writeReg64_gpr, hev0]; rfl
  have hs2_spAl : s2.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs2_sp]; exact hspFAl)
  have hs2_mem : s2.mem = s1.mem := by rw [hev1, mem_advancePC, mem_writeReg64]
  have hev2 : s3 = (s2.setMem ((s2.mem.write64 (spFrame + 16#64) (s2.readReg64 (.gpr 19#5))).write64
      (spFrame + 24#64) (s2.readReg64 (.gpr 20#5)))).advancePC := by
    rw [hs3_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i2 s2 = _
    rw [i2, exec_stp_sp_off_x64 _ _ 16#64 s2 hs2_spAl
      (by rw [hs2_sp]; exact hcw_stack s2.mem (fun p => by rw [hs2_mem, hs1_perm]) (fun p hp => by rw [hs2_mem]; exact hs1_lazy p hp) 16 (by omega))
      (by rw [hs2_sp, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
          exact hcw_stack s2.mem (fun p => by rw [hs2_mem, hs1_perm]) (fun p hp => by rw [hs2_mem]; exact hs1_lazy p hp) 24 (by omega)),
      hs2_sp, BitVec.add_assoc, show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl]
  obtain ⟨s4, hs4_def⟩ : ∃ x, x = e.prog.evalInst i3 s3 := ⟨_, rfl⟩
  have hs3_sp : s3.sp = spFrame := by rw [hev2, sp_advancePC, sp_setMem, hs2_sp]
  have hs3_spAl : s3.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs3_sp]; exact hspFAl)
  have hs3_perm : ∀ p, s3.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev2, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs2_mem, hs1_perm]
  have hs3_lazy : ∀ p, s0.mem.isLazyFree p = false → s3.mem.isLazyFree p = false := by
    intro p hp; rw [hev2, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs2_mem ▸ hs1_lazy p hp))
  have hev3 : s4 = (s3.setMem ((s3.mem.write64 (spFrame + 32#64) (s3.readReg64 (.gpr 21#5))).write64
      (spFrame + 40#64) (s3.readReg64 (.gpr 22#5)))).advancePC := by
    rw [hs4_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i3 s3 = _
    rw [i3, exec_stp_sp_off_x64 _ _ 32#64 s3 hs3_spAl
      (by rw [hs3_sp]; exact hcw_stack s3.mem hs3_perm hs3_lazy 32 (by omega))
      (by rw [hs3_sp, BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
          exact hcw_stack s3.mem hs3_perm hs3_lazy 40 (by omega)),
      hs3_sp, BitVec.add_assoc, show (32#64 : BitVec 64) + 8#64 = 40#64 from rfl]
  obtain ⟨s5, hs5_def⟩ : ∃ x, x = e.prog.evalInst i4 s4 := ⟨_, rfl⟩
  have hs4_sp : s4.sp = spFrame := by rw [hev3, sp_advancePC, sp_setMem, hs3_sp]
  have hs4_spAl : s4.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs4_sp]; exact hspFAl)
  have hs4_perm : ∀ p, s4.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev3, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs3_perm]
  have hs4_lazy : ∀ p, s0.mem.isLazyFree p = false → s4.mem.isLazyFree p = false := by
    intro p hp; rw [hev3, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs3_lazy p hp))
  have hev4 : s5 = (s4.setMem ((s4.mem.write64 (spFrame + 48#64) (s4.readReg64 (.gpr 23#5))).write64
      (spFrame + 56#64) (s4.readReg64 (.gpr 24#5)))).advancePC := by
    rw [hs5_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i4 s4 = _
    rw [i4, exec_stp_sp_off_x64 _ _ 48#64 s4 hs4_spAl
      (by rw [hs4_sp]; exact hcw_stack s4.mem hs4_perm hs4_lazy 48 (by omega))
      (by rw [hs4_sp, BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
          exact hcw_stack s4.mem hs4_perm hs4_lazy 56 (by omega)),
      hs4_sp, BitVec.add_assoc, show (48#64 : BitVec 64) + 8#64 = 56#64 from rfl]
  obtain ⟨s6, hs6_def⟩ : ∃ x, x = e.prog.evalInst i5 s5 := ⟨_, rfl⟩
  have hs5_sp : s5.sp = spFrame := by rw [hev4, sp_advancePC, sp_setMem, hs4_sp]
  have hs5_spAl : s5.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs5_sp]; exact hspFAl)
  have hs5_perm : ∀ p, s5.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev4, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs4_perm]
  have hs5_lazy : ∀ p, s0.mem.isLazyFree p = false → s5.mem.isLazyFree p = false := by
    intro p hp; rw [hev4, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs4_lazy p hp))
  have hev5 : s6 = (s5.setMem ((s5.mem.write64 (spFrame + 64#64) (s5.readReg64 (.gpr 25#5))).write64
      (spFrame + 72#64) (s5.readReg64 (.gpr 26#5)))).advancePC := by
    rw [hs6_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i5 s5 = _
    rw [i5, exec_stp_sp_off_x64 _ _ 64#64 s5 hs5_spAl
      (by rw [hs5_sp]; exact hcw_stack s5.mem hs5_perm hs5_lazy 64 (by omega))
      (by rw [hs5_sp, BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl]
          exact hcw_stack s5.mem hs5_perm hs5_lazy 72 (by omega)),
      hs5_sp, BitVec.add_assoc, show (64#64 : BitVec 64) + 8#64 = 72#64 from rfl]
  obtain ⟨s7, hs7_def⟩ : ∃ x, x = e.prog.evalInst i6 s6 := ⟨_, rfl⟩
  have hs6_sp : s6.sp = spFrame := by rw [hev5, sp_advancePC, sp_setMem, hs5_sp]
  have hs6_spAl : s6.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs6_sp]; exact hspFAl)
  have hs6_perm : ∀ p, s6.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev5, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs5_perm]
  have hs6_lazy : ∀ p, s0.mem.isLazyFree p = false → s6.mem.isLazyFree p = false := by
    intro p hp; rw [hev5, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs5_lazy p hp))
  have hev6 : s7 = (s6.setMem ((s6.mem.write64 (spFrame + 80#64) (s6.readReg64 (.gpr 27#5))).write64
      (spFrame + 88#64) (s6.readReg64 (.gpr 28#5)))).advancePC := by
    rw [hs7_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i6 s6 = _
    rw [i6, exec_stp_sp_off_x64 _ _ 80#64 s6 hs6_spAl
      (by rw [hs6_sp]; exact hcw_stack s6.mem hs6_perm hs6_lazy 80 (by omega))
      (by rw [hs6_sp, BitVec.add_assoc, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl]
          exact hcw_stack s6.mem hs6_perm hs6_lazy 88 (by omega)),
      hs6_sp, BitVec.add_assoc, show (80#64 : BitVec 64) + 8#64 = 88#64 from rfl]
  obtain ⟨s8, hs8_def⟩ : ∃ x, x = e.prog.evalInst i7 s7 := ⟨_, rfl⟩
  have hx0_7 : s7.readReg64 (.gpr 0#5) = addr a.tree := by
    rw [hev6, readReg64_advancePC, readReg64_setMem, hev5, readReg64_advancePC, readReg64_setMem,
      hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem,
      hev2, readReg64_advancePC, readReg64_setMem,
      hev1, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev0, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
    exact hx0
  have hev7 : s8 = (s7.writeReg64 (.gpr 19#5) (addr a.tree)).advancePC := by
    rw [hs8_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i7 s7 = _
    rw [i7, exec_orr_mov_64, hx0_7]
  have hs7_sp : s7.sp = spFrame := by rw [hev6, sp_advancePC, sp_setMem, hs6_sp]
  have hs7_perm : ∀ p, s7.mem.perm p = s0.mem.perm p := by
    intro p; rw [hev6, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs6_perm]
  have hs7_lazy : ∀ p, s0.mem.isLazyFree p = false → s7.mem.isLazyFree p = false := by
    intro p hp; rw [hev6, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs6_lazy p hp))
  have hs8_mem : s8.mem = s7.mem := by rw [hev7, mem_advancePC, mem_writeReg64]
  have hdisj_off : ∀ (mem' : Arm64.Memory) off1 off2 v, off1 + 8 ≤ 192 → off2 + 8 ≤ 192 →
      (off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) →
      (mem'.write64 (spFrame + BitVec.ofNat 64 off1) v).read64 (spFrame + BitVec.ofNat 64 off2) =
        mem'.read64 (spFrame + BitVec.ofNat 64 off2) := fun mem' off1 off2 v _ _ hd => by
    rw [← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega)]
    exact read64_write64_disj mem' (spFrame.toNat + off1) (spFrame.toNat + off2)
      (by unfold Fits; omega) (by unfold Fits; omega) (by omega) v
  have hsame_off : ∀ (mem' : Arm64.Memory) off v, off + 8 ≤ 192 →
      (mem'.write64 (spFrame + BitVec.ofNat 64 off) v).read64 (spFrame + BitVec.ofNat 64 off) = v := fun mem' off v _ => by
    rw [← addr_spFrame_off (by omega)]
    exact read64_write64_same mem' (spFrame.toNat + off) (by unfold Fits; omega) v
  have hreg_s1 : ∀ k, 19 ≤ k → k ≤ 28 → s1.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k _hk1 _hk2; rw [hev0, readReg64_advancePC]
    change (Arm64.State.writeReg64 _ .sp spFrame).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [readReg64_writeReg64_sp, readReg64_setMem]; rfl
  have hreg_s2 : ∀ k, 19 ≤ k → k ≤ 28 → s2.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2; rw [hev1, readReg64_advancePC]
    change (s1.writeReg64 (.gpr 29#5) spFrame).readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
    exact hreg_s1 k hk1 hk2
  have hmid : PrologueMid e a spFrame retAddr s8 :=
    { running := by rw [hev7, hev6, hev5, hev4, hev3, hev2, hev1, hev0]; exact hadm.running
      pc := by
        rw [hev7, pc_advancePC, pc_writeReg64, hev6, pc_advancePC, pc_setMem, hev5, pc_advancePC, pc_setMem,
          hev4, pc_advancePC, pc_setMem, hev3, pc_advancePC, pc_setMem, hev2, pc_advancePC, pc_setMem,
          hev1, pc_advancePC, pc_writeReg64, hev0, pc_advancePC, pc_writeReg64, pc_setMem, hpc0]
        bv_omega
      sp := by rw [hev7, sp_advancePC, sp_writeReg64_gpr, hs7_sp]
      x1 := by
        rw [hev7, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev6, readReg64_advancePC, readReg64_setMem, hev5, readReg64_advancePC, readReg64_setMem,
          hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem,
          hev2, readReg64_advancePC, readReg64_setMem,
          hev1, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev0, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
        exact hx1
      x18 := by
        rw [hev7, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev6, readReg64_advancePC, readReg64_setMem, hev5, readReg64_advancePC, readReg64_setMem,
          hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem,
          hev2, readReg64_advancePC, readReg64_setMem,
          hev1, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev0, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
      x19 := by rw [hev7, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 19#5]
      savedX19 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 16 _ (by omega) (by omega) (by omega), hdisj_off _ 80 16 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 16 _ (by omega) (by omega) (by omega), hdisj_off _ 64 16 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 16 _ (by omega) (by omega) (by omega), hdisj_off _ 48 16 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hdisj_off _ 40 16 _ (by omega) (by omega) (by omega), hdisj_off _ 32 16 _ (by omega) (by omega) (by omega),
          hev2, mem_advancePC, mem_setMem, hdisj_off _ 24 16 _ (by omega) (by omega) (by omega), hsame_off _ 16 _ (by omega)]
        exact hreg_s2 19 (by omega) (by omega)
      savedX20 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 24 _ (by omega) (by omega) (by omega), hdisj_off _ 80 24 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 24 _ (by omega) (by omega) (by omega), hdisj_off _ 64 24 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 24 _ (by omega) (by omega) (by omega), hdisj_off _ 48 24 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hdisj_off _ 40 24 _ (by omega) (by omega) (by omega), hdisj_off _ 32 24 _ (by omega) (by omega) (by omega),
          hev2, mem_advancePC, mem_setMem, hsame_off _ 24 _ (by omega)]
        exact hreg_s2 20 (by omega) (by omega)
      savedX21 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 32 _ (by omega) (by omega) (by omega), hdisj_off _ 80 32 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 32 _ (by omega) (by omega) (by omega), hdisj_off _ 64 32 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 32 _ (by omega) (by omega) (by omega), hdisj_off _ 48 32 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hdisj_off _ 40 32 _ (by omega) (by omega) (by omega), hsame_off _ 32 _ (by omega),
          hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 21 (by omega) (by omega)
      savedX22 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 40 _ (by omega) (by omega) (by omega), hdisj_off _ 80 40 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 40 _ (by omega) (by omega) (by omega), hdisj_off _ 64 40 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 40 _ (by omega) (by omega) (by omega), hdisj_off _ 48 40 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hsame_off _ 40 _ (by omega), hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 22 (by omega) (by omega)
      savedX23 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 48 _ (by omega) (by omega) (by omega), hdisj_off _ 80 48 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 48 _ (by omega) (by omega) (by omega), hdisj_off _ 64 48 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 48 _ (by omega) (by omega) (by omega), hsame_off _ 48 _ (by omega),
          hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 23 (by omega) (by omega)
      savedX24 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 56 _ (by omega) (by omega) (by omega), hdisj_off _ 80 56 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 56 _ (by omega) (by omega) (by omega), hdisj_off _ 64 56 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hsame_off _ 56 _ (by omega),
          hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 24 (by omega) (by omega)
      savedX25 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 64 _ (by omega) (by omega) (by omega), hdisj_off _ 80 64 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 64 _ (by omega) (by omega) (by omega), hsame_off _ 64 _ (by omega),
          hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 25 (by omega) (by omega)
      savedX26 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 72 _ (by omega) (by omega) (by omega), hdisj_off _ 80 72 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hsame_off _ 72 _ (by omega),
          hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 26 (by omega) (by omega)
      savedX27 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 80 _ (by omega) (by omega) (by omega), hsame_off _ 80 _ (by omega),
          hev5, readReg64_advancePC, readReg64_setMem, hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 27 (by omega) (by omega)
      savedX28 := by
        dsimp only [argReg]
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hsame_off _ 88 _ (by omega),
          hev5, readReg64_advancePC, readReg64_setMem, hev4, readReg64_advancePC, readReg64_setMem, hev3, readReg64_advancePC, readReg64_setMem, hev2, readReg64_advancePC, readReg64_setMem]
        exact hreg_s2 28 (by omega) (by omega)
      savedX29 := by
        dsimp only [argReg]
        have hz : s8.mem.read64 spFrame = s8.mem.read64 (spFrame + BitVec.ofNat 64 0) := by simp
        have h0mem : (s0.mem.write64 spFrame (s0.readReg64 (.gpr 29#5))).write64 (spFrame + 8#64) (s0.readReg64 (.gpr 30#5)) =
            (s0.mem.write64 (spFrame + BitVec.ofNat 64 0) (s0.readReg64 (.gpr 29#5))).write64 (spFrame + BitVec.ofNat 64 8) (s0.readReg64 (.gpr 30#5)) := by simp
        rw [hz, hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 0 _ (by omega) (by omega) (by omega), hdisj_off _ 80 0 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 0 _ (by omega) (by omega) (by omega), hdisj_off _ 64 0 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 0 _ (by omega) (by omega) (by omega), hdisj_off _ 48 0 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hdisj_off _ 40 0 _ (by omega) (by omega) (by omega), hdisj_off _ 32 0 _ (by omega) (by omega) (by omega),
          hev2, mem_advancePC, mem_setMem, hdisj_off _ 24 0 _ (by omega) (by omega) (by omega), hdisj_off _ 16 0 _ (by omega) (by omega) (by omega),
          hs2_mem, hev0, mem_advancePC, mem_writeReg64, mem_setMem, h0mem,
          hdisj_off _ 8 0 _ (by omega) (by omega) (by omega), hsame_off _ 0 _ (by omega)]
      savedX30 := by
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem, hdisj_off _ 88 8 _ (by omega) (by omega) (by omega), hdisj_off _ 80 8 _ (by omega) (by omega) (by omega),
          hev5, mem_advancePC, mem_setMem, hdisj_off _ 72 8 _ (by omega) (by omega) (by omega), hdisj_off _ 64 8 _ (by omega) (by omega) (by omega),
          hev4, mem_advancePC, mem_setMem, hdisj_off _ 56 8 _ (by omega) (by omega) (by omega), hdisj_off _ 48 8 _ (by omega) (by omega) (by omega),
          hev3, mem_advancePC, mem_setMem, hdisj_off _ 40 8 _ (by omega) (by omega) (by omega), hdisj_off _ 32 8 _ (by omega) (by omega) (by omega),
          hev2, mem_advancePC, mem_setMem, hdisj_off _ 24 8 _ (by omega) (by omega) (by omega), hdisj_off _ 16 8 _ (by omega) (by omega) (by omega),
          hs2_mem, hev0, mem_advancePC, mem_writeReg64, mem_setMem,
          hsame_off _ 8 _ (by omega)]
        exact hretAddr.symm
      out := fun p hp => by
        rw [hs8_mem, hev6, mem_advancePC, mem_setMem,
          write64_spFrame_read8_outside _ spFrame 88 (by omega) hspF_lt _ hp,
          write64_spFrame_read8_outside _ spFrame 80 (by omega) hspF_lt _ hp,
          hev5, mem_advancePC, mem_setMem,
          write64_spFrame_read8_outside _ spFrame 72 (by omega) hspF_lt _ hp,
          write64_spFrame_read8_outside _ spFrame 64 (by omega) hspF_lt _ hp,
          hev4, mem_advancePC, mem_setMem,
          write64_spFrame_read8_outside _ spFrame 56 (by omega) hspF_lt _ hp,
          write64_spFrame_read8_outside _ spFrame 48 (by omega) hspF_lt _ hp,
          hev3, mem_advancePC, mem_setMem,
          write64_spFrame_read8_outside _ spFrame 40 (by omega) hspF_lt _ hp,
          write64_spFrame_read8_outside _ spFrame 32 (by omega) hspF_lt _ hp,
          hev2, mem_advancePC, mem_setMem,
          write64_spFrame_read8_outside _ spFrame 24 (by omega) hspF_lt _ hp,
          write64_spFrame_read8_outside _ spFrame 16 (by omega) hspF_lt _ hp,
          hs2_mem]
        exact hs1_out p hp
      perm := fun p => by rw [hs8_mem, hs7_perm p]
      lazy := fun p hp => hs8_mem ▸ hs7_lazy p hp }
  refine ⟨s8, hmid, ?_⟩
  intro fEnd evsTail hw8
  have hrun0 : s0.status = .Running := hadm.running
  have hrun1 : s1.status = .Running := by rw [hev0]; exact hrun0
  have hrun2 : s2.status = .Running := by rw [hev1]; exact hrun1
  have hrun3 : s3.status = .Running := by rw [hev2]; exact hrun2
  have hrun4 : s4.status = .Running := by rw [hev3]; exact hrun3
  have hrun5 : s5.status = .Running := by rw [hev4]; exact hrun4
  have hrun6 : s6.status = .Running := by rw [hev5]; exact hrun5
  have hrun7 : s7.status = .Running := by rw [hev6]; exact hrun6
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hev0, pc_advancePC, pc_writeReg64, pc_setMem, hpc0]
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hev1, pc_advancePC, pc_writeReg64, hs1_pc]; bv_omega
  have hs3_pc : s3.pc = e.base + 12#64 := by rw [hev2, pc_advancePC, pc_setMem, hs2_pc]; bv_omega
  have hs4_pc : s4.pc = e.base + 16#64 := by rw [hev3, pc_advancePC, pc_setMem, hs3_pc]; bv_omega
  have hs5_pc : s5.pc = e.base + 20#64 := by rw [hev4, pc_advancePC, pc_setMem, hs4_pc]; bv_omega
  have hs6_pc : s6.pc = e.base + 24#64 := by rw [hev5, pc_advancePC, pc_setMem, hs5_pc]; bv_omega
  have hs7_pc : s7.pc = e.base + 28#64 := by rw [hev6, pc_advancePC, pc_setMem, hs6_pc]; bv_omega
  have hfetch : ∀ (s : Arm64.State) (k : Fin 56) (inst : Arm64.Instr),
      decode linkedArr[k.val] = some inst → s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      (∀ p, ¬Within spFrame.toNat 192 p → s.mem.read8 p = s0.mem.read8 p) →
      (∀ p, s.mem.perm p = s0.mem.perm p) →
      (∀ p, s0.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      e.prog.fetchMem s.mem s.pc = some inst := fun s k inst hd hpc hout hp hl => by
    rw [hpc]
    exact hf s.mem (hcl_of_mem s.mem (fun p hns => hout p (fun hw => hns (stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 0 192 (by omega) (by simpa using hw)))) hp hl) k inst hd
  have hout2 : ∀ p, ¬Within spFrame.toNat 192 p → s2.mem.read8 p = s0.mem.read8 p := fun p hp => by rw [hs2_mem]; exact hs1_out p hp
  have hout3 : ∀ p, ¬Within spFrame.toNat 192 p → s3.mem.read8 p = s0.mem.read8 p := fun p hp => by
    rw [hev2, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 24 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 16 (by omega) hspF_lt _ hp]
    exact hout2 p hp
  have hout4 : ∀ p, ¬Within spFrame.toNat 192 p → s4.mem.read8 p = s0.mem.read8 p := fun p hp => by
    rw [hev3, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 40 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 32 (by omega) hspF_lt _ hp]
    exact hout3 p hp
  have hout5 : ∀ p, ¬Within spFrame.toNat 192 p → s5.mem.read8 p = s0.mem.read8 p := fun p hp => by
    rw [hev4, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 56 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 48 (by omega) hspF_lt _ hp]
    exact hout4 p hp
  have hout6 : ∀ p, ¬Within spFrame.toNat 192 p → s6.mem.read8 p = s0.mem.read8 p := fun p hp => by
    rw [hev5, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 72 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 64 (by omega) hspF_lt _ hp]
    exact hout5 p hp
  have hout7 : ∀ p, ¬Within spFrame.toNat 192 p → s7.mem.read8 p = s0.mem.read8 p := fun p hp => by
    rw [hev6, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 88 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 80 (by omega) hspF_lt _ hp]
    exact hout6 p hp
  have hw7 : DWalk e.prog e.mkEvent 0 s7 fEnd (e.mkEvent i7 s7 :: evsTail) :=
    dwalk_flat_step' e i7 s7 fEnd evsTail hrun7
      (hfetch s7 7 i7 dec7 (by rw [hs7_pc]; rfl) hout7 hs7_perm hs7_lazy) rfl rfl (by rw [← hs8_def]; exact hw8)
  have hw6 : DWalk e.prog e.mkEvent 0 s6 fEnd (e.mkEvent i6 s6 :: _) :=
    dwalk_flat_step' e i6 s6 fEnd _ hrun6
      (hfetch s6 6 i6 dec6 (by rw [hs6_pc]; rfl) hout6 hs6_perm hs6_lazy) rfl rfl (by rw [← hs7_def]; exact hw7)
  have hw5 : DWalk e.prog e.mkEvent 0 s5 fEnd (e.mkEvent i5 s5 :: _) :=
    dwalk_flat_step' e i5 s5 fEnd _ hrun5
      (hfetch s5 5 i5 dec5 (by rw [hs5_pc]; rfl) hout5 hs5_perm hs5_lazy) rfl rfl (by rw [← hs6_def]; exact hw6)
  have hw4 : DWalk e.prog e.mkEvent 0 s4 fEnd (e.mkEvent i4 s4 :: _) :=
    dwalk_flat_step' e i4 s4 fEnd _ hrun4
      (hfetch s4 4 i4 dec4 (by rw [hs4_pc]; rfl) hout4 hs4_perm hs4_lazy) rfl rfl (by rw [← hs5_def]; exact hw5)
  have hw3 : DWalk e.prog e.mkEvent 0 s3 fEnd (e.mkEvent i3 s3 :: _) :=
    dwalk_flat_step' e i3 s3 fEnd _ hrun3
      (hfetch s3 3 i3 dec3 (by rw [hs3_pc]; rfl) hout3 hs3_perm hs3_lazy) rfl rfl (by rw [← hs4_def]; exact hw4)
  have hw2 : DWalk e.prog e.mkEvent 0 s2 fEnd (e.mkEvent i2 s2 :: _) :=
    dwalk_flat_step' e i2 s2 fEnd _ hrun2
      (hfetch s2 2 i2 dec2 (by rw [hs2_pc]; rfl) hout2 (fun p => by rw [hs2_mem, hs1_perm]) (fun p h => by rw [hs2_mem]; exact hs1_lazy p h)) rfl rfl (by rw [← hs3_def]; exact hw3)
  have hw1 : DWalk e.prog e.mkEvent 0 s1 fEnd (e.mkEvent i1 s1 :: _) :=
    dwalk_flat_step' e i1 s1 fEnd _ hrun1
      (hfetch s1 1 i1 dec1 (by rw [hs1_pc]; rfl) hs1_out hs1_perm hs1_lazy) rfl rfl (by rw [← hs2_def]; exact hw2)
  have hw0 : DWalk e.prog e.mkEvent 0 s0 fEnd (e.mkEvent i0 s0 :: _) :=
    dwalk_flat_step' e i0 s0 fEnd _ hrun0 (by rw [hpc0]; simpa using hf s0.mem hcl 0 i0 dec0) rfl rfl (by rw [← hs1_def]; exact hw1)
  have hevs_eq : [e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
      e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7] = prologueSaveEvs e spFrame := by
    have hsp1 : s1.sp = spFrame := by rw [hev0]; rfl
    have hs0_pc : s0.pc = e.base := hpc0
    have hs0_sp : s0.sp = e.state.sp := rfl
    have hread_sp (st : Arm64.State) : st.readReg64 Reg.sp = st.sp := rfl
    have he0 : e.mkEvent i0 s0 = { pc := e.base + 0#64, low := e.state.sp, accesses := [⟨true, spFrame, 8⟩, ⟨true, spFrame + 8#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i0, hs0_pc, hs0_sp, hspSub]
      simp only [BitVec.add_zero]
    have he1 : e.mkEvent i1 s1 = { pc := e.base + 4#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i1, hs1_pc, hsp1]
    have he2 : e.mkEvent i2 s2 = { pc := e.base + 8#64, low := spFrame, accesses := [⟨true, spFrame + 16#64, 8⟩, ⟨true, spFrame + 24#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i2, hs2_pc, hs2_sp]
      rw [show spFrame + 16#64 + 8#64 = spFrame + 24#64 from by bv_omega]
    have he3 : e.mkEvent i3 s3 = { pc := e.base + 12#64, low := spFrame, accesses := [⟨true, spFrame + 32#64, 8⟩, ⟨true, spFrame + 40#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i3, hs3_pc, hs3_sp]
      rw [show spFrame + 32#64 + 8#64 = spFrame + 40#64 from by bv_omega]
    have he4 : e.mkEvent i4 s4 = { pc := e.base + 16#64, low := spFrame, accesses := [⟨true, spFrame + 48#64, 8⟩, ⟨true, spFrame + 56#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i4, hs4_pc, hs4_sp]
      rw [show spFrame + 48#64 + 8#64 = spFrame + 56#64 from by bv_omega]
    have he5 : e.mkEvent i5 s5 = { pc := e.base + 20#64, low := spFrame, accesses := [⟨true, spFrame + 64#64, 8⟩, ⟨true, spFrame + 72#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i5, hs5_pc, hs5_sp]
      rw [show spFrame + 64#64 + 8#64 = spFrame + 72#64 from by bv_omega]
    have he6 : e.mkEvent i6 s6 = { pc := e.base + 24#64, low := spFrame, accesses := [⟨true, spFrame + 80#64, 8⟩, ⟨true, spFrame + 88#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i6, hs6_pc, hs6_sp]
      rw [show spFrame + 80#64 + 8#64 = spFrame + 88#64 from by bv_omega]
    have he7 : e.mkEvent i7 s7 = { pc := e.base + 28#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i7, hs7_pc, hs7_sp]
    rw [he0, he1, he2, he3, he4, he5, he6, he7]; rfl
  have hw0' : DWalk e.prog e.mkEvent 0 s0 fEnd
      ([e.mkEvent i0 s0, e.mkEvent i1 s1, e.mkEvent i2 s2, e.mkEvent i3 s3,
        e.mkEvent i4 s4, e.mkEvent i5 s5, e.mkEvent i6 s6, e.mkEvent i7 s7] ++ evsTail) := by
    simpa only [List.cons_append, List.nil_append] using hw0
  rw [hevs_eq] at hw0'
  exact hw0'

set_option maxHeartbeats 4000000 in
private theorem run_prologue_init
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    (s8 : Arm64.State) (hmid : PrologueMid e a spFrame retAddr s8) :
    ∃ s16, LoopInv e m a spFrame retAddr 0 s16 ∧
      (∀ {fEnd : Arm64.State} {evsTail : List Event},
        DWalk e.prog e.mkEvent 0 s16 fEnd evsTail →
        DWalk e.prog e.mkEvent 0 s8 fEnd (prologueInitEvs e spFrame a ++ evsTail)) := by
  rcases hent with ⟨_htree8, hTreeFit, _hout8, _hOutFit, _hDisj⟩
  rcases hfix with ⟨htext, _hentOff, hmk, hprog, _hce1, _hcsha, _he1L, _hshaL⟩
  have hcl : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hroom := hadm.stackRoom
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hcw_stack : ∀ (mem' : Arm64.Memory),
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      ∀ off, off + 8 ≤ 192 → mem'.canWrite (spFrame + BitVec.ofNat 64 off) 8 = true :=
    fun mem' hp hl off hoff =>
      canWrite8_of_perm_lazy e.state.mem mem' _ hp hl (fun j hj => by
        have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
        have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
        rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
        exact (hadm.stackPerm _ (by
          have hwt : Within (spFrame.toNat + (off + j)) 1 (addr (spFrame.toNat + off + j)) := by
            unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          simpa [hadm.stackBytes] using
            stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF (off + j) 1 (by omega) hwt)).2)
  have hcr_tree : ∀ (mem' : Arm64.Memory),
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      mem'.canRead (addr a.tree) 8 = true := fun mem' hp hl =>
    canRead8_of_perm_lazy e.state.mem mem' _ hp hl (fun j hj => by
      rw [addr_add_nat a.tree j (by unfold Fits at hTreeFit; omega)]
      exact hadm.readPerm _ (within_of_add hTreeFit (by omega)))
  have hcl_of_mem : ∀ mem' : Arm64.Memory,
      (∀ p, ¬stack e p → mem'.read8 p = e.state.mem.read8 p) →
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' := fun mem' hnr hp hl => by
    apply codeLoaded_of_read8_perm_lazy hcl
    · intro p hwithin; apply hnr p; intro hstk
      have hw' : Within e.base.toNat 224 p := by
        have hlen192 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 224 := by
          rw [ofWords_code_len, linkedWords_length]
        have hbase : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
        rw [hlen192, hbase] at hwithin; exact hwithin
      exact (hadm.stackApart p (by simpa [hadm.stackBytes] using hstk)).1
        (by unfold image; exact within_of_within_sub (le_refl _) (by have := htext.1; unfold e1Text at this; omega) hw')
    · exact hp
    · exact hl
  have hf : ∀ (mem' : Arm64.Memory),
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' →
      ∀ k : Fin 56, ∀ inst, decode linkedArr[k.val] = some inst →
      e.prog.fetchMem mem' (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := fun mem' hcl' k inst hdec => by
    rw [hprog]; exact fetch_caller e.base mem' hcl' k inst hdec
  obtain ⟨s9, hs9_def⟩ : ∃ x, x = e.prog.evalInst i8 s8 := ⟨_, rfl⟩
  have hev8 : s9 = (s8.writeReg64 (.gpr 20#5) (addr a.out)).advancePC := by
    rw [hs9_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i8 s8 = _
    rw [i8, exec_orr_mov_64, hmid.x1]
  obtain ⟨s10, hs10_def⟩ : ∃ x, x = e.prog.evalInst i9 s9 := ⟨_, rfl⟩
  have hs9_sp : s9.sp = spFrame := by rw [hev8, sp_advancePC, sp_writeReg64_gpr, hmid.sp]
  have hev9 : s10 = (s9.writeReg64 (.gpr 9#5) (spFrame + 96#64)).advancePC := by
    rw [hs10_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i9 s9 = _
    rw [i9, exec_add_sp_imm64 _ 0x60#12 s9, hs9_sp]; rfl
  obtain ⟨s11, hs11_def⟩ : ∃ x, x = e.prog.evalInst i10 s10 := ⟨_, rfl⟩
  have hs10_sp : s10.sp = spFrame := by rw [hev9, sp_advancePC, sp_writeReg64_gpr, hs9_sp]
  have hs10_x9 : s10.readReg64 (.gpr 9#5) = spFrame + 96#64 := by
    rw [hev9, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 9#5]
  have hs10_mem : s10.mem = s8.mem := by
    rw [hev9, mem_advancePC, mem_writeReg64, hev8, mem_advancePC, mem_writeReg64]
  have hs10_perm : ∀ p, s10.mem.perm p = e.state.mem.perm p := fun p => by rw [hs10_mem, hmid.perm p]
  have hs10_lazy : ∀ p, e.state.mem.isLazyFree p = false → s10.mem.isLazyFree p = false := fun p hp => by
    rw [hs10_mem]; exact hmid.lazy p hp
  have hev10 : s11 = (s10.setMem ((s10.mem.write64 (spFrame + 96#64) 0#64).write64 (spFrame + 104#64) 0#64)).advancePC := by
    rw [hs11_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i10 s10 = _
    rw [i10]
    exact exec_stp_gpr_spFrame (.gpr 9#5) .xzr .xzr 0#64 s10 (spFrame + 96#64) (spFrame + 96#64) (spFrame + 104#64) 0#64 0#64
      (by decide) hs10_x9 (by bv_omega) (by bv_omega) (readReg64_xzr s10) (readReg64_xzr s10)
      (hcw_stack s10.mem hs10_perm hs10_lazy 96 (by omega))
      (hcw_stack s10.mem hs10_perm hs10_lazy 104 (by omega))
  obtain ⟨s12, hs12_def⟩ : ∃ x, x = e.prog.evalInst i11 s11 := ⟨_, rfl⟩
  have hs11_x9 : s11.readReg64 (.gpr 9#5) = spFrame + 96#64 := by rw [hev10, readReg64_advancePC, readReg64_setMem, hs10_x9]
  have hs11_perm : ∀ p, s11.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev10, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs10_perm]
  have hs11_lazy : ∀ p, e.state.mem.isLazyFree p = false → s11.mem.isLazyFree p = false := by
    intro p hp; rw [hev10, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs10_lazy p hp))
  have hev11 : s12 = (s11.setMem ((s11.mem.write64 (spFrame + 112#64) 0#64).write64 (spFrame + 120#64) 0#64)).advancePC := by
    rw [hs12_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i11 s11 = _
    rw [i11]
    exact exec_stp_gpr_spFrame (.gpr 9#5) .xzr .xzr 16#64 s11 (spFrame + 96#64) (spFrame + 112#64) (spFrame + 120#64) 0#64 0#64
      (by decide) hs11_x9 (by bv_omega) (by bv_omega) (readReg64_xzr s11) (readReg64_xzr s11)
      (hcw_stack s11.mem hs11_perm hs11_lazy 112 (by omega))
      (hcw_stack s11.mem hs11_perm hs11_lazy 120 (by omega))
  obtain ⟨s13, hs13_def⟩ : ∃ x, x = e.prog.evalInst i12 s12 := ⟨_, rfl⟩
  have hs12_x9 : s12.readReg64 (.gpr 9#5) = spFrame + 96#64 := by rw [hev11, readReg64_advancePC, readReg64_setMem, hs11_x9]
  have hs12_perm : ∀ p, s12.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev11, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs11_perm]
  have hs12_lazy : ∀ p, e.state.mem.isLazyFree p = false → s12.mem.isLazyFree p = false := by
    intro p hp; rw [hev11, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs11_lazy p hp))
  have hev12 : s13 = (s12.setMem ((s12.mem.write64 (spFrame + 128#64) 0#64).write64 (spFrame + 136#64) 0#64)).advancePC := by
    rw [hs13_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i12 s12 = _
    rw [i12]
    exact exec_stp_gpr_spFrame (.gpr 9#5) .xzr .xzr 32#64 s12 (spFrame + 96#64) (spFrame + 128#64) (spFrame + 136#64) 0#64 0#64
      (by decide) hs12_x9 (by bv_omega) (by bv_omega) (readReg64_xzr s12) (readReg64_xzr s12)
      (hcw_stack s12.mem hs12_perm hs12_lazy 128 (by omega))
      (hcw_stack s12.mem hs12_perm hs12_lazy 136 (by omega))
  obtain ⟨s14, hs14_def⟩ : ∃ x, x = e.prog.evalInst i13 s13 := ⟨_, rfl⟩
  have hs13_x9 : s13.readReg64 (.gpr 9#5) = spFrame + 96#64 := by rw [hev12, readReg64_advancePC, readReg64_setMem, hs12_x9]
  have hs13_perm : ∀ p, s13.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev12, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs12_perm]
  have hs13_lazy : ∀ p, e.state.mem.isLazyFree p = false → s13.mem.isLazyFree p = false := by
    intro p hp; rw [hev12, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs12_lazy p hp))
  have hev13 : s14 = (s13.setMem ((s13.mem.write64 (spFrame + 144#64) 0#64).write64 (spFrame + 152#64) 0#64)).advancePC := by
    rw [hs14_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i13 s13 = _
    rw [i13]
    exact exec_stp_gpr_spFrame (.gpr 9#5) .xzr .xzr 48#64 s13 (spFrame + 96#64) (spFrame + 144#64) (spFrame + 152#64) 0#64 0#64
      (by decide) hs13_x9 (by bv_omega) (by bv_omega) (readReg64_xzr s13) (readReg64_xzr s13)
      (hcw_stack s13.mem hs13_perm hs13_lazy 144 (by omega))
      (hcw_stack s13.mem hs13_perm hs13_lazy 152 (by omega))
  obtain ⟨s15, hs15_def⟩ : ∃ x, x = e.prog.evalInst i14 s14 := ⟨_, rfl⟩
  have hs14_x19 : s14.readReg64 (.gpr 19#5) = addr a.tree := by
    rw [hev13, readReg64_advancePC, readReg64_setMem, hev12, readReg64_advancePC, readReg64_setMem,
      hev11, readReg64_advancePC, readReg64_setMem, hev10, readReg64_advancePC, readReg64_setMem,
      hev9, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev8, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hmid.x19]
  have hs14_perm : ∀ p, s14.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev13, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs13_perm]
  have hs14_lazy : ∀ p, e.state.mem.isLazyFree p = false → s14.mem.isLazyFree p = false := by
    intro p hp; rw [hev13, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs13_lazy p hp))
  have hev14 : s15 = (s14.writeReg64 (.gpr 21#5) (s14.mem.read64 (addr a.tree))).advancePC := by
    rw [hs15_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i14 s14 = _
    rw [i14, exec_ldr_gpr_x64 _ _ 0#64 s14 (by decide)
      (by rw [hs14_x19, BitVec.add_zero]; exact hcr_tree s14.mem hs14_perm hs14_lazy),
      hs14_x19, BitVec.add_zero]
  obtain ⟨s16, hs16_def⟩ : ∃ x, x = e.prog.evalInst i15 s15 := ⟨_, rfl⟩
  have hev15 : s16 = (s15.writeReg64 (.gpr 22#5) 0#64).advancePC := by
    rw [hs16_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i15 s15 = _
    rw [i15, exec_movz_64]; rfl
  have hs14_out : ∀ p, ¬Within spFrame.toNat 192 p → s14.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    rw [hev13, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 152 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 144 (by omega) hspF_lt _ hp,
      hev12, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 136 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 128 (by omega) hspF_lt _ hp,
      hev11, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 120 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 112 (by omega) hspF_lt _ hp,
      hev10, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 104 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 96 (by omega) hspF_lt _ hp,
      hs10_mem]
    exact hmid.out p hp
  have hs16_mem : s16.mem = s14.mem := by
    rw [hev15, hev14, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]
  have hdisj_stack : ∀ p, ¬stack e p → ¬Within spFrame.toNat 192 p := fun p hns hw =>
    hns (stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 0 192 (by omega) (by simpa using hw))
  have hdisj_tree : ∀ p, Within a.tree 1032 p → ¬Within spFrame.toNat 192 p := fun p htr =>
    hdisj_stack p (fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).2.1 htr)
  have hdisj_img : ∀ p, image e p → ¬Within spFrame.toNat 192 p := fun p himg =>
    hdisj_stack p (fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 himg)
  have htree14 : ∀ p, Within a.tree 1032 p → s14.mem.read8 p = m p := fun p hp =>
    (hs14_out p (hdisj_tree p hp)).trans (hadm.memory p)
  have hcount14 : (s14.mem.read64 (addr a.tree)).toNat = DepositTreeRoot.countAt m a.tree :=
    read64_addr_eq_countAt s14.mem m a.tree (by unfold Fits at hTreeFit ⊢; omega)
      (fun p hp => htree14 p (within_of_within_sub (by omega) (by omega) hp))
  have hs16_sp : s16.sp = spFrame := by
    rw [hev15, sp_advancePC, sp_writeReg64_gpr, hev14, sp_advancePC, sp_writeReg64_gpr,
      hev13, sp_advancePC, sp_setMem, hev12, sp_advancePC, sp_setMem,
      hev11, sp_advancePC, sp_setMem, hev10, sp_advancePC, sp_setMem, hs10_sp]
  have hdisj_off : ∀ (mem' : Arm64.Memory) off1 off2 v, off1 + 8 ≤ 192 → off2 + 8 ≤ 192 →
      (off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) →
      (mem'.write64 (spFrame + BitVec.ofNat 64 off1) v).read64 (spFrame + BitVec.ofNat 64 off2) =
        mem'.read64 (spFrame + BitVec.ofNat 64 off2) := fun mem' off1 off2 v _ _ hd => by
    rw [← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega)]
    exact read64_write64_disj mem' (spFrame.toNat + off1) (spFrame.toNat + off2)
      (by unfold Fits; omega) (by unfold Fits; omega) (by omega) v
  have hpres_low96 : ∀ off, off + 8 ≤ 96 → s16.mem.read64 (spFrame + BitVec.ofNat 64 off) =
      s8.mem.read64 (spFrame + BitVec.ofNat 64 off) := fun off hoff => by
    rw [hs16_mem, hev13, mem_advancePC, mem_setMem,
      hdisj_off _ 152 off _ (by omega) (by omega) (by omega),
      hdisj_off _ 144 off _ (by omega) (by omega) (by omega),
      hev12, mem_advancePC, mem_setMem,
      hdisj_off _ 136 off _ (by omega) (by omega) (by omega),
      hdisj_off _ 128 off _ (by omega) (by omega) (by omega),
      hev11, mem_advancePC, mem_setMem,
      hdisj_off _ 120 off _ (by omega) (by omega) (by omega),
      hdisj_off _ 112 off _ (by omega) (by omega) (by omega),
      hev10, mem_advancePC, mem_setMem,
      hdisj_off _ 104 off _ (by omega) (by omega) (by omega),
      hdisj_off _ 96 off _ (by omega) (by omega) (by omega), hs10_mem]
  have hs15_x20 : s15.readReg64 (.gpr 20#5) = addr a.out := by
    rw [hev14, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev13, readReg64_advancePC, readReg64_setMem, hev12, readReg64_advancePC, readReg64_setMem,
      hev11, readReg64_advancePC, readReg64_setMem, hev10, readReg64_advancePC, readReg64_setMem,
      hev9, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev8, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 20#5]
  have hinv16 : LoopInv e m a spFrame retAddr 0 s16 :=
    { running := by rw [hev15, hev14, hev13, hev12, hev11, hev10, hev9, hev8]; exact hmid.running
      pc := by
        rw [hev15, pc_advancePC, pc_writeReg64, hev14, pc_advancePC, pc_writeReg64,
          hev13, pc_advancePC, pc_setMem, hev12, pc_advancePC, pc_setMem,
          hev11, pc_advancePC, pc_setMem, hev10, pc_advancePC, pc_setMem,
          hev9, pc_advancePC, pc_writeReg64, hev8, pc_advancePC, pc_writeReg64, hmid.pc]
        simp only [show (0 : Nat) < 32 from by decide, ↓reduceIte]; bv_omega
      sp := hs16_sp
      x19 := by
        dsimp only [argReg]
        rw [hev15, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev14, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hs14_x19]
      x20 := by
        dsimp only [argReg]
        rw [hev15, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hs15_x20]
      x21 := by
        dsimp only [argReg]
        rw [hev15, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev14, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 21#5, DepositTreeRoot.loopRun]
        apply BitVec.eq_of_toNat_eq; rw [hcount14]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((s14.mem.read64 (addr a.tree)).isLt.trans_le' (by rw [hcount14]))]
      x22 := by
        dsimp only [argReg]
        rw [hev15, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 22#5]
      x18 := by
        dsimp only [argReg]
        rw [hev15, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev14, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev13, readReg64_advancePC, readReg64_setMem, hev12, readReg64_advancePC, readReg64_setMem,
          hev11, readReg64_advancePC, readReg64_setMem, hev10, readReg64_advancePC, readReg64_setMem,
          hev9, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
          hev8, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hmid.x18]
      nodeBytes := by
        have h10_11 : s11.mem = (s10.mem.write64 (spFrame + 96#64) 0#64).write64 (spFrame + 104#64) 0#64 := by rw [hev10, mem_advancePC, mem_setMem]
        have h11_12 : s12.mem = (s11.mem.write64 (spFrame + 112#64) 0#64).write64 (spFrame + 120#64) 0#64 := by rw [hev11, mem_advancePC, mem_setMem]
        have hz := holdsBytes_zero32_of_stp_xzr s10.mem (spFrame.toNat + 96) (by unfold Fits; omega)
        have ha96 : addr (spFrame.toNat + 96) = spFrame + 96#64 := addr_spFrame_off (by omega)
        rw [ha96] at hz
        have hdisj12 : ∀ j < 32,
            s16.mem.read8 (addr (spFrame.toNat + 96 + j)) = s12.mem.read8 (addr (spFrame.toNat + 96 + j)) := by
          intro j hj
          rw [hs16_mem, hev13, mem_advancePC, mem_setMem, hev12, mem_advancePC, mem_setMem,
            ← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega),
            ← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega)]
          have hw1 : ¬Within (spFrame.toNat + 152) 8 (addr (spFrame.toNat + 96 + j)) := by unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          have hw2 : ¬Within (spFrame.toNat + 144) 8 (addr (spFrame.toNat + 96 + j)) := by unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          have hw3 : ¬Within (spFrame.toNat + 136) 8 (addr (spFrame.toNat + 96 + j)) := by unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          have hw4 : ¬Within (spFrame.toNat + 128) 8 (addr (spFrame.toNat + 96 + j)) := by unfold Within; rw [addr_toNat_ofNat (by omega)]; omega
          rw [read8_write64_outside_range _ (spFrame.toNat + 152) (by unfold Fits; omega) 0#64 hw1,
            read8_write64_outside_range _ (spFrame.toNat + 144) (by unfold Fits; omega) 0#64 hw2,
            read8_write64_outside_range _ (spFrame.toNat + 136) (by unfold Fits; omega) 0#64 hw3,
            read8_write64_outside_range _ (spFrame.toNat + 128) (by unfold Fits; omega) 0#64 hw4]
        refine holdsBytes_congr ?_ hdisj12
        simpa [DepositTreeRoot.loopRun, h11_12, h10_11,
          show spFrame + 96#64 + 8#64 = spFrame + 104#64 from by bv_omega,
          show spFrame + 96#64 + 16#64 = spFrame + 112#64 from by bv_omega,
          show spFrame + 96#64 + 24#64 = spFrame + 120#64 from by bv_omega] using hz
      zeroBytes := by
        have h12_13 : s13.mem = (s12.mem.write64 (spFrame + 128#64) 0#64).write64 (spFrame + 136#64) 0#64 := by rw [hev12, mem_advancePC, mem_setMem]
        have h13_14 : s14.mem = (s13.mem.write64 (spFrame + 144#64) 0#64).write64 (spFrame + 152#64) 0#64 := by rw [hev13, mem_advancePC, mem_setMem]
        have hz := holdsBytes_zero32_of_stp_xzr s12.mem (spFrame.toNat + 128) (by unfold Fits; omega)
        have ha128 : addr (spFrame.toNat + 128) = spFrame + 128#64 := addr_spFrame_off (by omega)
        rw [ha128] at hz; rw [hs16_mem]
        simpa [DepositTreeRoot.loopRun, h13_14, h12_13,
          show spFrame + 128#64 + 8#64 = spFrame + 136#64 from by bv_omega,
          show spFrame + 128#64 + 16#64 = spFrame + 144#64 from by bv_omega,
          show spFrame + 128#64 + 24#64 = spFrame + 152#64 from by bv_omega] using hz
      savedX19 := (hpres_low96 16 (by omega)).trans hmid.savedX19
      savedX20 := (hpres_low96 24 (by omega)).trans hmid.savedX20
      savedX21 := (hpres_low96 32 (by omega)).trans hmid.savedX21
      savedX22 := (hpres_low96 40 (by omega)).trans hmid.savedX22
      savedX23 := (hpres_low96 48 (by omega)).trans hmid.savedX23
      savedX24 := (hpres_low96 56 (by omega)).trans hmid.savedX24
      savedX25 := (hpres_low96 64 (by omega)).trans hmid.savedX25
      savedX26 := (hpres_low96 72 (by omega)).trans hmid.savedX26
      savedX27 := (hpres_low96 80 (by omega)).trans hmid.savedX27
      savedX28 := (hpres_low96 88 (by omega)).trans hmid.savedX28
      savedX29 := by have hz := hpres_low96 0 (by omega); simp only [BitVec.add_zero] at hz; exact hz.trans hmid.savedX29
      savedX30 := (hpres_low96 8 (by omega)).trans hmid.savedX30
      treePres := fun p hp => hs16_mem ▸ htree14 p hp
      imgPres := fun p hp => hs16_mem ▸ hs14_out p (hdisj_img p hp)
      unchanged := fun p hns _ => hs16_mem ▸ hs14_out p (hdisj_stack p hns)
      perm := fun p => by rw [hs16_mem, hs14_perm p]
      lazy := fun p hp => hs16_mem ▸ hs14_lazy p hp }
  refine ⟨s16, hinv16, ?_⟩
  intro fEnd evsTail hw16
  have hs9_run : s9.status = .Running := by rw [hev8]; exact hmid.running
  have hs10_run : s10.status = .Running := by rw [hev9]; exact hs9_run
  have hs11_run : s11.status = .Running := by rw [hev10]; exact hs10_run
  have hs12_run : s12.status = .Running := by rw [hev11]; exact hs11_run
  have hs13_run : s13.status = .Running := by rw [hev12]; exact hs12_run
  have hs14_run : s14.status = .Running := by rw [hev13]; exact hs13_run
  have hs15_run : s15.status = .Running := by rw [hev14]; exact hs14_run
  have hs9_pc : s9.pc = e.base + 36#64 := by rw [hev8, pc_advancePC, pc_writeReg64, hmid.pc]; bv_omega
  have hs10_pc : s10.pc = e.base + 40#64 := by rw [hev9, pc_advancePC, pc_writeReg64, hs9_pc]; bv_omega
  have hs11_pc : s11.pc = e.base + 44#64 := by rw [hev10, pc_advancePC, pc_setMem, hs10_pc]; bv_omega
  have hs12_pc : s12.pc = e.base + 48#64 := by rw [hev11, pc_advancePC, pc_setMem, hs11_pc]; bv_omega
  have hs13_pc : s13.pc = e.base + 52#64 := by rw [hev12, pc_advancePC, pc_setMem, hs12_pc]; bv_omega
  have hs14_pc : s14.pc = e.base + 56#64 := by rw [hev13, pc_advancePC, pc_setMem, hs13_pc]; bv_omega
  have hs15_pc : s15.pc = e.base + 60#64 := by rw [hev14, pc_advancePC, pc_writeReg64, hs14_pc]; bv_omega
  have hfetch : ∀ (s : Arm64.State) (k : Fin 56) (inst : Arm64.Instr),
      decode linkedArr[k.val] = some inst → s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      (∀ p, ¬Within spFrame.toNat 192 p → s.mem.read8 p = e.state.mem.read8 p) →
      (∀ p, s.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      e.prog.fetchMem s.mem s.pc = some inst := fun s k inst hd hpc hout hp hl => by
    rw [hpc]
    exact hf s.mem (hcl_of_mem s.mem (fun p hns => hout p (hdisj_stack p hns)) hp hl) k inst hd
  have hout11 : ∀ p, ¬Within spFrame.toNat 192 p → s11.mem.read8 p = e.state.mem.read8 p := fun p hp => by
    rw [hev10, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 104 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 96 (by omega) hspF_lt _ hp, hs10_mem]
    exact hmid.out p hp
  have hout12 : ∀ p, ¬Within spFrame.toNat 192 p → s12.mem.read8 p = e.state.mem.read8 p := fun p hp => by
    rw [hev11, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 120 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 112 (by omega) hspF_lt _ hp]
    exact hout11 p hp
  have hout13 : ∀ p, ¬Within spFrame.toNat 192 p → s13.mem.read8 p = e.state.mem.read8 p := fun p hp => by
    rw [hev12, mem_advancePC, mem_setMem,
      write64_spFrame_read8_outside _ spFrame 136 (by omega) hspF_lt _ hp,
      write64_spFrame_read8_outside _ spFrame 128 (by omega) hspF_lt _ hp]
    exact hout12 p hp
  have hw15 : DWalk e.prog e.mkEvent 0 s15 fEnd (e.mkEvent i15 s15 :: evsTail) :=
    dwalk_flat_step' e i15 s15 fEnd evsTail hs15_run
      (hfetch s15 15 i15 dec15 (by rw [hs15_pc]; rfl) (fun p hp => by rw [hev14, mem_advancePC, mem_writeReg64]; exact hs14_out p hp)
        (fun p => by rw [hev14, mem_advancePC, mem_writeReg64]; exact hs14_perm p)
        (fun p hp => by rw [hev14, mem_advancePC, mem_writeReg64]; exact hs14_lazy p hp)) rfl rfl (by rw [← hs16_def]; exact hw16)
  have hw14 : DWalk e.prog e.mkEvent 0 s14 fEnd (e.mkEvent i14 s14 :: _) :=
    dwalk_flat_step' e i14 s14 fEnd _ hs14_run
      (hfetch s14 14 i14 dec14 (by rw [hs14_pc]; rfl) hs14_out hs14_perm hs14_lazy) rfl rfl (by rw [← hs15_def]; exact hw15)
  have hw13 : DWalk e.prog e.mkEvent 0 s13 fEnd (e.mkEvent i13 s13 :: _) :=
    dwalk_flat_step' e i13 s13 fEnd _ hs13_run
      (hfetch s13 13 i13 dec13 (by rw [hs13_pc]; rfl) hout13 hs13_perm hs13_lazy) rfl rfl (by rw [← hs14_def]; exact hw14)
  have hw12 : DWalk e.prog e.mkEvent 0 s12 fEnd (e.mkEvent i12 s12 :: _) :=
    dwalk_flat_step' e i12 s12 fEnd _ hs12_run
      (hfetch s12 12 i12 dec12 (by rw [hs12_pc]; rfl) hout12 hs12_perm hs12_lazy) rfl rfl (by rw [← hs13_def]; exact hw13)
  have hw11 : DWalk e.prog e.mkEvent 0 s11 fEnd (e.mkEvent i11 s11 :: _) :=
    dwalk_flat_step' e i11 s11 fEnd _ hs11_run
      (hfetch s11 11 i11 dec11 (by rw [hs11_pc]; rfl) hout11 hs11_perm hs11_lazy) rfl rfl (by rw [← hs12_def]; exact hw12)
  have hw10 : DWalk e.prog e.mkEvent 0 s10 fEnd (e.mkEvent i10 s10 :: _) :=
    dwalk_flat_step' e i10 s10 fEnd _ hs10_run
      (hfetch s10 10 i10 dec10 (by rw [hs10_pc]; rfl) (fun p hp => by rw [hs10_mem]; exact hmid.out p hp) hs10_perm hs10_lazy) rfl rfl (by rw [← hs11_def]; exact hw11)
  have hw9 : DWalk e.prog e.mkEvent 0 s9 fEnd (e.mkEvent i9 s9 :: _) :=
    dwalk_flat_step' e i9 s9 fEnd _ hs9_run
      (hfetch s9 9 i9 dec9 (by rw [hs9_pc]; rfl) (fun p hp => by rw [hev8, mem_advancePC, mem_writeReg64]; exact hmid.out p hp)
        (fun p => by rw [hev8, mem_advancePC, mem_writeReg64]; exact hmid.perm p)
        (fun p hp => by rw [hev8, mem_advancePC, mem_writeReg64]; exact hmid.lazy p hp)) rfl rfl (by rw [← hs10_def]; exact hw10)
  have hw8 : DWalk e.prog e.mkEvent 0 s8 fEnd (e.mkEvent i8 s8 :: _) :=
    dwalk_flat_step' e i8 s8 fEnd _ hmid.running
      (hfetch s8 8 i8 dec8 (by rw [hmid.pc]; rfl) hmid.out hmid.perm hmid.lazy) rfl rfl (by rw [← hs9_def]; exact hw9)
  have hevs_eq : [e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
      e.mkEvent i12 s12, e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15] = prologueInitEvs e spFrame a := by
    have hsp11 : s11.sp = spFrame := by rw [hev10, sp_advancePC, sp_setMem]; exact hs10_sp
    have hsp12 : s12.sp = spFrame := by rw [hev11, sp_advancePC, sp_setMem]; exact hsp11
    have hsp13 : s13.sp = spFrame := by rw [hev12, sp_advancePC, sp_setMem]; exact hsp12
    have hsp14 : s14.sp = spFrame := by rw [hev13, sp_advancePC, sp_setMem]; exact hsp13
    have hsp15 : s15.sp = spFrame := by rw [hev14, sp_advancePC, sp_writeReg64_gpr]; exact hsp14
    have he8 : e.mkEvent i8 s8 = { pc := e.base + 32#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i8, hmid.pc, hmid.sp]
    have he9 : e.mkEvent i9 s9 = { pc := e.base + 36#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i9, hs9_pc, hs9_sp]
    have he10 : e.mkEvent i10 s10 = { pc := e.base + 40#64, low := spFrame, accesses := [⟨true, spFrame + 96#64, 8⟩, ⟨true, spFrame + 104#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i10, hs10_pc, hs10_sp, hs10_x9, BitVec.add_zero]
      rw [show spFrame + 96#64 + 8#64 = spFrame + 104#64 from by bv_omega]
    have he11 : e.mkEvent i11 s11 = { pc := e.base + 44#64, low := spFrame, accesses := [⟨true, spFrame + 112#64, 8⟩, ⟨true, spFrame + 120#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i11, hs11_pc, hsp11, hs11_x9]
      rw [show spFrame + 96#64 + 16#64 = spFrame + 112#64 from by bv_omega, show spFrame + 112#64 + 8#64 = spFrame + 120#64 from by bv_omega]
    have he12 : e.mkEvent i12 s12 = { pc := e.base + 48#64, low := spFrame, accesses := [⟨true, spFrame + 128#64, 8⟩, ⟨true, spFrame + 136#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i12, hs12_pc, hsp12, hs12_x9]
      rw [show spFrame + 96#64 + 32#64 = spFrame + 128#64 from by bv_omega, show spFrame + 128#64 + 8#64 = spFrame + 136#64 from by bv_omega]
    have he13 : e.mkEvent i13 s13 = { pc := e.base + 52#64, low := spFrame, accesses := [⟨true, spFrame + 144#64, 8⟩, ⟨true, spFrame + 152#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i13, hs13_pc, hsp13, hs13_x9]
      rw [show spFrame + 96#64 + 48#64 = spFrame + 144#64 from by bv_omega, show spFrame + 144#64 + 8#64 = spFrame + 152#64 from by bv_omega]
    have he14 : e.mkEvent i14 s14 = { pc := e.base + 56#64, low := spFrame, accesses := [⟨false, addr a.tree, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i14, hs14_pc, hsp14, hs14_x19, BitVec.add_zero]
    have he15 : e.mkEvent i15 s15 = { pc := e.base + 60#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i15, hs15_pc, hsp15]
    rw [he8, he9, he10, he11, he12, he13, he14, he15]; rfl
  have hw8' : DWalk e.prog e.mkEvent 0 s8 fEnd
      ([e.mkEvent i8 s8, e.mkEvent i9 s9, e.mkEvent i10 s10, e.mkEvent i11 s11,
        e.mkEvent i12 s12, e.mkEvent i13 s13, e.mkEvent i14 s14, e.mkEvent i15 s15] ++ evsTail) := by
    simpa only [List.cons_append, List.nil_append] using hw8
  rw [hevs_eq] at hw8'
  exact hw8'

private theorem run_prologue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64) (hretAddr : retAddr = ret e) :
    ∃ s7, LoopInv e m a spFrame retAddr 0 s7 ∧
      (∀ {fEnd : Arm64.State} {evsTail : List Event},
        DWalk e.prog e.mkEvent 0 s7 fEnd evsTail →
        DWalk e.prog e.mkEvent 0 e.state fEnd (prologueEvs e spFrame a ++ evsTail)) := by
  obtain ⟨s8, hmid, hwSave⟩ := run_prologue_save e m a hfix hadm spFrame retAddr hspF hretAddr
  obtain ⟨s16, hinv, hwInit⟩ := run_prologue_init e m a hent hfix hadm spFrame retAddr hspF s8 hmid
  refine ⟨s16, hinv, fun htail => ?_⟩
  rw [prologueEvs_eq_split, List.append_assoc]
  exact hwSave (hwInit htail)

private theorem loopRun_sizes (m : Lantern.Reference.Memory) (treeAddr : Nat) :
    ∀ h, (DepositTreeRoot.loopRun m treeAddr h).1.size = 32 ∧
         (DepositTreeRoot.loopRun m treeAddr h).2.1.size = 32
  | 0 => by simp [DepositTreeRoot.loopRun, ByteArray.size]
  | h + 1 => by
    unfold DepositTreeRoot.loopRun DepositTreeRoot.loopStep
    dsimp only
    split
    · exact ⟨DepositTreeRoot.hashPairBytes_size _ _, DepositTreeRoot.hashPairBytes_size _ _⟩
    · exact ⟨DepositTreeRoot.hashPairBytes_size _ _, DepositTreeRoot.hashPairBytes_size _ _⟩

private theorem loopInv_pres_of_e1 (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (spFrame _retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    (hroom : 720 ≤ e.state.sp.toNat) (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (_hTreeFit : Fits a.tree 1032) (_hOutFit : Fits a.out 32)
    (s0 f : Arm64.State)
    (outOff : Nat) (hOutOff : outOff = 96 ∨ outOff = 128)
    (hUnch : ∀ p, ¬Within (spFrame.toNat + outOff) 32 p → ¬Within (spFrame.toNat + 160) 32 p →
      ¬Within (spFrame.toNat - 528) 528 p →
      f.mem.read8 p = s0.mem.read8 p)
    (htree0 : ∀ p, Within a.tree 1032 p → s0.mem.read8 p = m p)
    (himg0 : ∀ p, image e p → s0.mem.read8 p = e.state.mem.read8 p)
    (hunch0 : ∀ p, ¬stack e p → ¬Within a.out 32 p → s0.mem.read8 p = e.state.mem.read8 p) :
    (∀ off, off + 8 ≤ 96 → f.mem.read64 (spFrame + BitVec.ofNat 64 off) =
      s0.mem.read64 (spFrame + BitVec.ofNat 64 off)) ∧
    (∀ p, Within a.tree 1032 p → f.mem.read8 p = m p) ∧
    (∀ p, image e p → f.mem.read8 p = e.state.mem.read8 p) ∧
    (∀ p, ¬stack e p → ¬Within a.out 32 p → f.mem.read8 p = e.state.mem.read8 p) := by
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hdisjOut : ∀ p, ¬stack e p → ¬Within (spFrame.toNat + outOff) 32 p := fun p hns hw =>
    hns (stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF outOff 32 (by rcases hOutOff with rfl | rfl <;> omega) hw)
  have hdisjTemp : ∀ p, ¬stack e p → ¬Within (spFrame.toNat + 160) 32 p :=
    fun p hns hw => hns (stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 160 32 (by decide) hw)
  have hdisjE1 : ∀ p, ¬stack e p → ¬Within (spFrame.toNat - 528) 528 p := fun p hns hw => by
    unfold Within at hw
    exact hns (stack_e1_to_caller e hadm.stackBytes hroom spFrame hspF ⟨hw.1, by omega⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro off hoff
    rw [← addr_spFrame_off (by omega)]
    apply read64_of_read8_eq f.mem s0.mem (spFrame.toNat + off) (by unfold Fits; omega)
    intro p hp
    unfold Within at hp
    exact hUnch p (fun hw => by unfold Within at hw; rcases hOutOff with rfl | rfl <;> omega)
      (fun hw => by unfold Within at hw; omega)
      (fun hw => by unfold Within at hw; omega)
  · intro p hp
    have hns : ¬stack e p := fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).2.1 hp
    rw [hUnch p (hdisjOut p hns) (hdisjTemp p hns) (hdisjE1 p hns)]
    exact htree0 p hp
  · intro p hp
    have hns : ¬stack e p := fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 hp
    rw [hUnch p (hdisjOut p hns) (hdisjTemp p hns) (hdisjE1 p hns)]
    exact himg0 p hp
  · intro p hns hno
    rw [hUnch p (hdisjOut p hns) (hdisjTemp p hns) (hdisjE1 p hns)]
    exact hunch0 p hns hno

private def pairCopy (mem : Arm64.Memory) (src dst : Nat) : Arm64.Memory :=
  let m0 := mem.write64 (addr dst) (mem.read64 (addr src))
  let m1 := m0.write64 (addr (dst + 8)) (mem.read64 (addr (src + 8)))
  let m2 := m1.write64 (addr (dst + 16)) (mem.read64 (addr (src + 16)))
  m2.write64 (addr (dst + 24)) (mem.read64 (addr (src + 24)))

private theorem pairCopy_frame (mem : Arm64.Memory) (src dst : Nat) (hd : Fits dst 32) :
    ∀ p, ¬Within dst 32 p → (pairCopy mem src dst).read8 p = mem.read8 p := by
  unfold Fits at hd
  intro p hp
  have hno (off : Nat) (hle : off ≤ 24) : ¬Within (dst + off) 8 p := by
    unfold Within at hp ⊢
    omega
  unfold pairCopy
  rw [read8_write64_outside_range _ _ (by unfold Fits; omega) _ (hno 24 (by decide)),
    read8_write64_outside_range _ _ (by unfold Fits; omega) _ (hno 16 (by decide)),
    read8_write64_outside_range _ _ (by unfold Fits; omega) _ (hno 8 (by decide)),
    read8_write64_outside_range _ _ (by unfold Fits; omega) _ (by simpa using hno 0 (by decide))]

private theorem pairCopy_perm (mem : Arm64.Memory) (src dst : Nat) (p : BitVec 64) :
    (pairCopy mem src dst).perm p = mem.perm p := by
  unfold pairCopy
  rw [perm_write64, perm_write64, perm_write64, perm_write64]

private theorem pairCopy_lazy (mem : Arm64.Memory) (src dst : Nat) (p : BitVec 64)
    (h : mem.isLazyFree p = false) : (pairCopy mem src dst).isLazyFree p = false := by
  unfold pairCopy
  exact isLazyFree_write64_false _ _ _ _
    (isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _
      (isLazyFree_write64_false _ _ _ _ h)))

private theorem pairCopy_byte (mem : Arm64.Memory) (src dst : Nat) (hs : Fits src 32)
    (hd : Fits dst 32) (j : Nat) (hj : j < 32) :
    (pairCopy mem src dst).read8 (addr (dst + j)) = mem.read8 (addr (src + j)) := by
  unfold Fits at hs hd
  have away (off : Nat) (h : j < off ∨ off + 8 ≤ j) :
      ¬Within (dst + off) 8 (addr (dst + j)) := by
    unfold Within
    rw [addr_toNat_ofNat (by omega)]
    omega
  have copyWord (m : Arm64.Memory) (off : Nat) (ho : off ≤ 24) (hj0 : off ≤ j) (hj1 : j < off + 8) :
      (m.write64 (addr (dst + off)) (mem.read64 (addr (src + off)))).read8 (addr (dst + j)) =
        mem.read8 (addr (src + j)) := by
    have hdst : dst + j = (dst + off) + (j - off) := by omega
    have hsrc : (src + off) + (j - off) = src + j := by omega
    conv_lhs => rw [hdst]
    rw [E1Inner.read8_write64_read64 _ _ _ _ (by unfold Fits; omega) (by unfold Fits; omega) _ (by omega), hsrc]
  unfold pairCopy
  by_cases h8 : j < 8
  · rw [read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 24 (by omega)),
        read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 16 (by omega)),
        read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 8 (by omega))]
    simpa using copyWord mem 0 (by omega) (by omega) (by omega)
  by_cases h16 : j < 16
  · rw [read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 24 (by omega)),
        read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 16 (by omega))]
    exact copyWord _ 8 (by omega) (by omega) (by omega)
  by_cases h24 : j < 24
  · rw [read8_write64_outside_range _ _ (by unfold Fits; omega) _ (away 24 (by omega))]
    exact copyWord _ 16 (by omega) (by omega) (by omega)
  exact copyWord _ 24 (by omega) (by omega) (by omega)

private def copyEvents (e : Contract.Env) (sp : BitVec 64) (pc dst : Nat) : List Event :=
  [ { pc := e.base + BitVec.ofNat 64 pc, low := sp,
      accesses := [⟨false, sp + 160#64, 8⟩, ⟨false, sp + 168#64, 8⟩], target := none },
    { pc := e.base + BitVec.ofNat 64 (pc + 4), low := sp,
      accesses := [⟨false, sp + 176#64, 8⟩, ⟨false, sp + 184#64, 8⟩], target := none },
    { pc := e.base + BitVec.ofNat 64 (pc + 8), low := sp,
      accesses := [⟨true, sp + BitVec.ofNat 64 dst, 8⟩, ⟨true, sp + BitVec.ofNat 64 (dst + 8), 8⟩], target := none },
    { pc := e.base + BitVec.ofNat 64 (pc + 12), low := sp,
      accesses := [⟨true, sp + BitVec.ofNat 64 (dst + 16), 8⟩, ⟨true, sp + BitVec.ofNat 64 (dst + 24), 8⟩], target := none } ]

private structure CopyResult (e : Contract.Env) (s f : Arm64.State) (sp : BitVec 64) (pc dst : Nat) : Prop where
  running : f.status = .Running
  spPres : f.sp = sp
  pcNext : f.pc = e.base + BitVec.ofNat 64 (pc + 16)
  regPres : ∀ k, 18 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)
  memory : f.mem = pairCopy s.mem (sp.toNat + 160) (sp.toNat + dst)
  walk : ∀ fEnd tail, DWalk e.prog e.mkEvent 0 f fEnd tail →
    DWalk e.prog e.mkEvent 0 s fEnd (copyEvents e sp pc dst ++ tail)

set_option maxHeartbeats 1000000 in
private theorem run_digest_copy (e : Contract.Env) (s : Arm64.State) (sp : BitVec 64) (pc dst : Nat)
    (hMk : e.mkEvent = mkEvent)
    (hRun : s.status = .Running) (hSp : s.sp = sp) (hPc : s.pc = e.base + BitVec.ofNat 64 pc)
    (hAlign : sp.toNat % 16 = 0) (hFit : sp.toNat + 192 ≤ 2 ^ 64) (hDst : dst ≤ 160)
    (hRead : ∀ off, off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184 →
      s.mem.canRead (sp + BitVec.ofNat 64 off) 8 = true)
    (hWrite : ∀ mem : Arm64.Memory, (∀ p, mem.perm p = s.mem.perm p) →
      (∀ p, s.mem.isLazyFree p = false → mem.isLazyFree p = false) →
      ∀ off, off = dst ∨ off = dst + 8 ∨ off = dst + 16 ∨ off = dst + 24 →
        mem.canWrite (sp + BitVec.ofNat 64 off) 8 = true)
    (hFetch : ∀ (u : Arm64.State) off inst, u.pc = e.base + BitVec.ofNat 64 (pc + off) →
      (∀ p, ¬Within (sp.toNat + dst) 32 p → u.mem.read8 p = s.mem.read8 p) →
      (∀ p, u.mem.perm p = s.mem.perm p) →
      (∀ p, s.mem.isLazyFree p = false → u.mem.isLazyFree p = false) →
      (off = 0 ∧ inst = i24 ∨ off = 4 ∧ inst = i25 ∨
        off = 8 ∧ inst = .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset .sp (BitVec.ofNat 64 dst)) ∨
        off = 12 ∧ inst = .stp .W64 (.gpr 11#5) (.gpr 12#5) (.Offset .sp (BitVec.ofNat 64 (dst + 16)))) →
      e.prog.fetchMem u.mem u.pc = some inst) :
    ∃ f, CopyResult e s f sp pc dst := by
  let store0 : Arm64.Instr := .stp .W64 (.gpr 9#5) (.gpr 10#5) (.Offset .sp (BitVec.ofNat 64 dst))
  let store1 : Arm64.Instr := .stp .W64 (.gpr 11#5) (.gpr 12#5) (.Offset .sp (BitVec.ofNat 64 (dst + 16)))
  let v0 := s.mem.read64 (sp + 160#64)
  let v1 := s.mem.read64 (sp + 168#64)
  let v2 := s.mem.read64 (sp + 176#64)
  let v3 := s.mem.read64 (sp + 184#64)
  let s1 := ((s.writeReg64 (.gpr 9#5) v0).writeReg64 (.gpr 10#5) v1).advancePC
  let s2 := ((s1.writeReg64 (.gpr 11#5) v2).writeReg64 (.gpr 12#5) v3).advancePC
  let m3 := (s.mem.write64 (addr (sp.toNat + dst)) v0).write64 (addr (sp.toNat + dst + 8)) v1
  let s3 := (s2.setMem m3).advancePC
  let f := (s3.setMem (pairCopy s.mem (sp.toNat + 160) (sp.toNat + dst))).advancePC
  have hspAlign (u : Arm64.State) (hu : u.sp = sp) : u.spAligned = true := by
    exact E1Inner.spAligned_of_mod16 (by rw [hu]; exact hAlign)
  have hpcAdd (off : Nat) : e.base + BitVec.ofNat 64 (pc + off) + 4#64 =
      e.base + BitVec.ofNat 64 (pc + off + 4) := by
    rw [BitVec.ofNat_add (x := pc + off) (y := 4), BitVec.add_assoc]
  have hspAdd (off : Nat) : sp + BitVec.ofNat 64 off + 8#64 =
      sp + BitVec.ofNat 64 (off + 8) := by
    rw [BitVec.ofNat_add (x := off) (y := 8), BitVec.add_assoc]
  have hs1_sp : s1.sp = sp := by dsimp [s1]; rw [sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hSp]
  have hs2_sp : s2.sp = sp := by dsimp [s2]; rw [sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs1_sp]
  have hs3_sp : s3.sp = sp := by dsimp [s3]; rw [sp_advancePC, sp_setMem, hs2_sp]
  have hs1_pc : s1.pc = e.base + BitVec.ofNat 64 (pc + 4) := by
    dsimp [s1]; rw [pc_advancePC, pc_writeReg64, pc_writeReg64, hPc]; exact hpcAdd 0
  have hs2_pc : s2.pc = e.base + BitVec.ofNat 64 (pc + 8) := by
    dsimp [s2]; rw [pc_advancePC, pc_writeReg64, pc_writeReg64, hs1_pc]; exact hpcAdd 4
  have hs3_pc : s3.pc = e.base + BitVec.ofNat 64 (pc + 12) := by
    dsimp [s3]; rw [pc_advancePC, pc_setMem, hs2_pc]; exact hpcAdd 8
  have hs1_mem : s1.mem = s.mem := by dsimp [s1]; rw [mem_advancePC, mem_writeReg64, mem_writeReg64]
  have hs2_mem : s2.mem = s.mem := by dsimp [s2]; rw [mem_advancePC, mem_writeReg64, mem_writeReg64, hs1_mem]
  have hs3_mem : s3.mem = m3 := by dsimp [s3]; rw [mem_advancePC, mem_setMem]
  have h1 : e.prog.evalInst i24 s = s1 := by
    change Arm64.execInstWithSvc Arm64.noSyscalls i24 s = _
    rw [i24, exec_ldp_sp_off_x64 _ _ _ s (hspAlign s hSp) (by rw [hSp]; exact hRead 160 (by simp))
        (by rw [hSp, show (160#64 : BitVec 64) = BitVec.ofNat 64 160 by rfl, hspAdd]; exact hRead 168 (by simp))]
    rw [hSp, show sp + 160#64 + 8#64 = sp + 168#64 from by bv_omega]
  have h2 : e.prog.evalInst i25 s1 = s2 := by
    change Arm64.execInstWithSvc Arm64.noSyscalls i25 s1 = _
    rw [i25, exec_ldp_sp_off_x64 _ _ _ s1 (hspAlign s1 hs1_sp) (by rw [hs1_sp, hs1_mem]; exact hRead 176 (by simp))
        (by rw [hs1_sp, hs1_mem, show (176#64 : BitVec 64) = BitVec.ofNat 64 176 by rfl, hspAdd]; exact hRead 184 (by simp))]
    rw [hs1_sp, hs1_mem, show sp + 176#64 + 8#64 = sp + 184#64 from by bv_omega]
  have h3 : e.prog.evalInst store0 s2 = s3 := by
    change Arm64.execInstWithSvc Arm64.noSyscalls store0 s2 = _
    dsimp only [store0]
    rw [exec_stp_sp_off_x64 _ _ _ s2 (hspAlign s2 hs2_sp)
        (by rw [hs2_sp, hs2_mem]; exact hWrite _ (fun _ => rfl) (fun _ h => h) dst (by simp))
        (by rw [hs2_sp, hs2_mem, hspAdd]; exact hWrite _ (fun _ => rfl) (fun _ h => h) (dst+8) (by simp))]
    rw [hs2_sp, hs2_mem, hspAdd, ← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega)]
    have hx9 : s2.readReg64 (.gpr 9#5) = v0 := by
      dsimp [s2, s1]
      simp only [readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 9#5 ≠ 12#5),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 9#5 ≠ 11#5),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 9#5 ≠ 10#5)]
      rw [readReg64_writeReg64_gpr_same _ 9#5]
    have hx10 : s2.readReg64 (.gpr 10#5) = v1 := by
      dsimp [s2, s1]
      simp only [readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 10#5 ≠ 12#5),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 10#5 ≠ 11#5)]
      rw [readReg64_writeReg64_gpr_same _ 10#5]
    rw [hx9, hx10, ← Nat.add_assoc]
  have hm3_perm : ∀ p, m3.perm p = s.mem.perm p := by intro p; dsimp [m3]; rw [perm_write64, perm_write64]
  have hm3_lazy : ∀ p, s.mem.isLazyFree p = false → m3.isLazyFree p = false := by
    intro p hp; dsimp [m3]; exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have hm3_frame : ∀ p, ¬Within (sp.toNat + dst) 32 p → m3.read8 p = s.mem.read8 p := by
    intro p hp; dsimp [m3]
    rw [read8_write64_outside_range _ _ (by unfold Fits; omega) _ (by unfold Within at hp ⊢; omega),
      read8_write64_outside_range _ _ (by unfold Fits; omega) _ (by unfold Within at hp ⊢; omega)]
  have h4 : e.prog.evalInst store1 s3 = f := by
    change Arm64.execInstWithSvc Arm64.noSyscalls store1 s3 = _
    dsimp only [store1]
    rw [exec_stp_sp_off_x64 _ _ _ s3 (hspAlign s3 hs3_sp)
        (by rw [hs3_sp, hs3_mem]; exact hWrite _ hm3_perm hm3_lazy (dst+16) (by simp))
        (by rw [hs3_sp, hs3_mem, hspAdd]; exact hWrite _ hm3_perm hm3_lazy (dst+24) (by simp))]
    rw [hs3_sp, hs3_mem, hspAdd, ← addr_spFrame_off (by omega), ← addr_spFrame_off (by omega)]
    have hx11 : s3.readReg64 (.gpr 11#5) = v2 := by
      dsimp [s3, s2]
      simp only [readReg64_advancePC, readReg64_setMem,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide : 11#5 ≠ 12#5)]
      rw [readReg64_writeReg64_gpr_same _ 11#5]
    have hx12 : s3.readReg64 (.gpr 12#5) = v3 := by
      dsimp [s3, s2]; simp only [readReg64_advancePC, readReg64_setMem]
      rw [readReg64_writeReg64_gpr_same _ 12#5]
    rw [hx11, hx12]
    simp only [← Nat.add_assoc]
    dsimp [f, pairCopy, m3, v0, v1, v2, v3]
    rw [addr_spFrame_off (off := 160) (by omega), addr_spFrame_off (off := 168) (by omega),
      addr_spFrame_off (off := 176) (by omega), addr_spFrame_off (off := 184) (by omega)]
  have hf0 := hFetch s 0 i24 (by simpa using hPc) (fun _ _ => rfl) (fun _ => rfl) (fun _ h => h) (by simp)
  have hf1 := hFetch s1 4 i25 hs1_pc (fun _ _ => by rw [hs1_mem]) (fun _ => by rw [hs1_mem])
    (fun _ h => by rwa [hs1_mem]) (by simp)
  have hf2 := hFetch s2 8 store0 hs2_pc (fun _ _ => by rw [hs2_mem]) (fun _ => by rw [hs2_mem])
    (fun _ h => by rwa [hs2_mem]) (by simp [store0])
  have hf3 := hFetch s3 12 store1 hs3_pc (by rw [hs3_mem]; exact hm3_frame)
    (by rw [hs3_mem]; exact hm3_perm) (by rw [hs3_mem]; exact hm3_lazy) (by simp [store1])
  have hEvents : copyEvents e sp pc dst =
      [e.mkEvent i24 s, e.mkEvent i25 s1, e.mkEvent store0 s2, e.mkEvent store1 s3] := by
    simp only [copyEvents, hMk, mkEvent, E1Inner.mkEvent, i24, i25, store0, store1,
      hPc, hs1_pc, hs2_pc, hs3_pc, hSp, hs1_sp, hs2_sp, hs3_sp]
    simp [dataAccesses, Arm64.evalAddrMode, hSp, hs1_sp, hs2_sp, hs3_sp, hspAdd]
  refine ⟨f, ⟨hRun, by dsimp [f]; rw [sp_advancePC, sp_setMem, hs3_sp],
    by dsimp [f]; rw [pc_advancePC, pc_setMem, hs3_pc]; exact hpcAdd 12, ?_,
    by dsimp [f]; rw [mem_advancePC, mem_setMem], ?_⟩⟩
  · intro k hlo hhi
    have hk (r : Nat) (hr : r < 18) :
        BitVec.ofNat 5 k ≠ BitVec.ofNat 5 r := by
      intro he; have e := congrArg BitVec.toNat he
      simp only [BitVec.toNat_ofNat] at e
      omega
    dsimp [f, s3, s2, s1, argReg]
    rw [readReg64_advancePC, readReg64_setMem, readReg64_advancePC, readReg64_setMem,
      readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (hk 12 (by decide)),
      readReg64_writeReg64_gpr_diff _ _ _ _ (hk 11 (by decide)),
      readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (hk 10 (by decide)),
      readReg64_writeReg64_gpr_diff _ _ _ _ (hk 9 (by decide))]
  · intro fEnd tail htail
    rw [hEvents]
    apply dwalk_flat_step' e i24 _ _ _ hRun hf0 rfl rfl
    rw [h1]
    apply dwalk_flat_step' e i25 _ _ _ (by dsimp [s1]; exact hRun) hf1 rfl rfl
    rw [h2]
    apply dwalk_flat_step' e store0 _ _ _ (by dsimp [s2, s1]; exact hRun) hf2 rfl rfl
    rw [h3]
    apply dwalk_flat_step' e store1 _ _ _ (by dsimp [s3, s2, s1]; exact hRun) hf3 rfl rfl
    rw [h4]
    exact htail

private def BufferedTrace (e : Contract.Env) (sp : BitVec 64) (a1 : E1Hash2.Args)
    (pc dst : Nat) (evs : List Event) : Prop :=
  ∃ hashEvents, E1Trace e sp a1 hashEvents ∧ evs = hashEvents ++ copyEvents e sp pc dst

private theorem bufferedTrace_eq (e1 e2 : Contract.Env) (sp1 sp2 : BitVec 64)
    (a1 : E1Hash2.Args) (pc dst : Nat) (evs1 evs2 : List Event)
    (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes) (hsp : sp1 = sp2)
    (ht1 : BufferedTrace e1 sp1 a1 pc dst evs1) (ht2 : BufferedTrace e2 sp2 a1 pc dst evs2) :
    evs1 = evs2 := by
  rcases ht1 with ⟨hash1, h1, rfl⟩
  rcases ht2 with ⟨hash2, h2, rfl⟩
  have hh := e1Trace_eq e1 e2 sp1 sp2 a1 hash1 hash2 hbase htext hsp h1 h2
  simp only [hh, copyEvents, hbase, hsp]

private structure BufferedCall (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (spFrame : BitVec 64) (startOff dst : Nat) (s : Arm64.State) (left right : Nat) where
  raw : E1CallRes e m a spFrame (e.base + BitVec.ofNat 64 startOff) s ⟨left, right, spFrame.toNat + 160⟩
  f : Arm64.State
  copy : CopyResult e raw.f f spFrame startOff dst
  running : f.status = .Running
  sp : f.sp = spFrame
  pc : f.pc = e.base + BitVec.ofNat 64 (startOff + 16)
  nv : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s.readReg64 (argReg k)
  x18 : f.readReg64 (argReg 18) = s.readReg64 (argReg 18)
  res : HoldsBytes (fun p => f.mem.read8 p) (spFrame.toNat + dst)
    (DepositTreeRoot.hashPairBytes (bytesAt (fun p => s.mem.read8 p) left 32)
      (bytesAt (fun p => s.mem.read8 p) right 32))
  unchanged : ∀ p, ¬Within (spFrame.toNat + dst) 32 p → ¬Within (spFrame.toNat + 160) 32 p →
    ¬Within (spFrame.toNat - 528) 528 p → f.mem.read8 p = s.mem.read8 p
  perm : ∀ p, f.mem.perm p = s.mem.perm p
  lazy : ∀ p, s.mem.isLazyFree p = false → f.mem.isLazyFree p = false
  writes : ∀ p ∈ dataBytes e true (raw.evs ++ copyEvents e spFrame startOff dst), Within (spFrame.toNat + dst) 32 p
  reads : ∀ p ∈ dataBytes e false (raw.evs ++ copyEvents e spFrame startOff dst),
    Within left 32 p ∨ Within right 32 p ∨ Within (spFrame.toNat + dst) 32 p
  targets : ∀ ev ∈ raw.evs ++ copyEvents e spFrame startOff dst, ∀ t, ev.target = some t → t = E1Inner.shaEntry e
  lowBound : ∀ ev ∈ raw.evs ++ copyEvents e spFrame startOff dst, (spFrame - ev.low).toNat ≤ 528
  len : (raw.evs ++ copyEvents e spFrame startOff dst).length ≤ 9004
  trace : BufferedTrace e spFrame ⟨left, right, spFrame.toNat + 160⟩ startOff dst (raw.evs ++ copyEvents e spFrame startOff dst)

private def BufferedCall.evs {e m a sp pc dst s left right}
    (result : BufferedCall e m a sp pc dst s left right) : List Event :=
  result.raw.evs ++ copyEvents e sp pc dst

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
private noncomputable def buffer_e1_result
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hfix : fixEnv e) (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (sp : BitVec 64) (hspF : sp = e.state.sp - 192#64)
    (pc dst : Nat) (layout : (pc = 96 ∧ dst = 96) ∨ (pc = 128 ∧ dst = 128))
    (s : Arm64.State) (left right : Nat)
    (raw : E1CallRes e m a sp (e.base + BitVec.ofNat 64 pc) s ⟨left, right, sp.toNat + 160⟩)
    (hPerm : ∀ p, s.mem.perm p = e.state.mem.perm p)
    (hLazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false)
    (hImg : ∀ p, image e p → s.mem.read8 p = e.state.mem.read8 p) :
    BufferedCall e m a sp pc dst s left right := by
  rcases hfix with ⟨htext, _, hmk, hprog, _, _, _, _⟩
  have hroom := hadm.stackRoom
  have hsp := spFrame_toNat_eq e.state.sp sp hroom hspF
  have hFit : sp.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hAlign : sp.toNat % 16 = 0 := by have := hadm.spAligned; omega
  have hDst : dst + 32 ≤ 192 := by rcases layout with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  have hsFit : Fits (sp.toNat + 160) 32 := by unfold Fits; omega
  have hdFit : Fits (sp.toNat + dst) 32 := by unfold Fits; omega
  have hStack (off size : Nat) (hend : off + size ≤ 192) :
      ∀ p, Within (sp.toNat + off) size p → stack e p :=
    fun _ hp => stack_of_spFrame_within e hadm.stackBytes hroom sp hspF off size hend hp
  have hOutside (p : Lantern.Reference.Address) (hp : image e p) : ¬stack e p :=
    fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 hp
  have hRawPerm : ∀ p, raw.f.mem.perm p = e.state.mem.perm p := fun p =>
    (raw.perm p).trans (hPerm p)
  have hRawLazy : ∀ p, e.state.mem.isLazyFree p = false → raw.f.mem.isLazyFree p = false :=
    fun p hp => raw.lazy p (hLazy p hp)
  have hRawImg : ∀ p, image e p → raw.f.mem.read8 p = e.state.mem.read8 p := by
    intro p hp
    rw [raw.unchanged p (fun ht => hOutside p hp (hStack 160 32 (by decide) p ht)) ?_]
    · exact hImg p hp
    · intro hw
      apply hOutside p hp
      unfold Within at hw
      exact stack_e1_to_caller e hadm.stackBytes hroom sp hspF ⟨hw.1, by omega⟩
  have hBytePerm (off : Nat) (hoff : off + 8 ≤ 192) (j : Nat) (hj : j < 8) :=
    hadm.stackPerm (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j) (by
      rw [← addr_spFrame_off (spFrame := sp) (off := off) (by omega),
        addr_add_nat (sp.toNat + off) j (by omega)]
      have ht : Within (sp.toNat + (off + j)) 1 (addr (sp.toNat + off + j)) := by
        unfold Within
        rw [addr_toNat_ofNat (by omega)]
        omega
      simpa [hadm.stackBytes] using hStack (off + j) 1 (by omega) _ ht)
  have hRead (off : Nat) (hoff : off = 160 ∨ off = 168 ∨ off = 176 ∨ off = 184) :
      raw.f.mem.canRead (sp + BitVec.ofNat 64 off) 8 = true :=
    canRead8_of_perm_lazy e.state.mem raw.f.mem _ hRawPerm hRawLazy
      (fun j hj => (hBytePerm off (by rcases hoff with rfl | rfl | rfl | rfl <;> decide) j hj).1)
  have hWrite (mem : Arm64.Memory) (hp : ∀ p, mem.perm p = raw.f.mem.perm p)
      (hl : ∀ p, raw.f.mem.isLazyFree p = false → mem.isLazyFree p = false)
      (off : Nat) (hoff : off = dst ∨ off = dst + 8 ∨ off = dst + 16 ∨ off = dst + 24) :
      mem.canWrite (sp + BitVec.ofNat 64 off) 8 = true :=
    canWrite8_of_perm_lazy e.state.mem mem _
      (fun p => (hp p).trans (hRawPerm p)) (fun p h => hl p (hRawLazy p h))
      (fun j hj => (hBytePerm off (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) j hj).2)
  have fetch (u : Arm64.State) (k : Fin 56) (inst : Arm64.Instr)
      (hpc : u.pc = e.base + BitVec.ofNat 64 (4 * k.val))
      (hdec : decode linkedArr[k.val] = some inst)
      (hm : ∀ p, ¬Within (sp.toNat + dst) 32 p → u.mem.read8 p = raw.f.mem.read8 p)
      (hp : ∀ p, u.mem.perm p = raw.f.mem.perm p)
      (hl : ∀ p, raw.f.mem.isLazyFree p = false → u.mem.isLazyFree p = false) :
      e.prog.fetchMem u.mem u.pc = some inst := by
    have hc : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded u.mem := by
      apply codeLoaded_of_read8_perm_lazy (by rw [← hprog]; exact hadm.loaded)
      · intro p ht
        have ht' : Within e.base.toNat 224 p := by
          have hcLen : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 224 := by
            rw [ofWords_code_len, linkedWords_length]
          have hcBase : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
          simpa only [hcLen, hcBase] using ht
        have hi : image e p := by
          unfold image
          exact within_of_within_sub (Nat.le_refl _) (by
            have ht := htext.1; unfold e1Text at ht; omega) ht'
        rw [hm p (fun h => hOutside p hi (hStack dst 32 hDst p h))]
        exact hRawImg p hi
      · exact fun p => (hp p).trans (hRawPerm p)
      · exact fun p h => hl p (hRawLazy p h)
    rw [hprog, hpc]
    exact fetch_caller e.base u.mem hc k inst hdec
  have hex := run_digest_copy e raw.f sp pc dst hmk raw.running raw.sp raw.pc hAlign hFit
    (by omega) hRead hWrite (by
      intro u off inst hp hm hperm hlazy hi
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases layout with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact fetch u 24 i24 hp dec24 hm hperm hlazy
      · exact fetch u 32 i24 hp dec32 hm hperm hlazy
      · exact fetch u 25 i25 hp dec25 hm hperm hlazy
      · exact fetch u 33 i25 hp dec33 hm hperm hlazy
      · exact fetch u 26 i26 hp dec26 hm hperm hlazy
      · exact fetch u 34 i34 hp dec34 hm hperm hlazy
      · exact fetch u 27 i27 hp dec27 hm hperm hlazy
      · exact fetch u 35 i35 hp dec35 hm hperm hlazy)
  let f := Classical.choose hex
  have hc : CopyResult e raw.f f sp pc dst := Classical.choose_spec hex
  have hCopyAbsent (write : Bool) (p : Lantern.Reference.Address) : p ∈ dataBytes e write (copyEvents e sp pc dst) → False := by
    intro hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, _⟩, ha⟩, hns, _⟩
    have hWithin (off : Nat) (hoff : off + 8 ≤ 192)
        (ha : p ∈ DataAccess.addresses ⟨acc.write, sp + BitVec.ofNat 64 off, 8⟩) : False := by
      rw [DataAccess.addresses, List.mem_map] at ha
      obtain ⟨j, hj, rfl⟩ := ha
      rw [List.mem_range] at hj
      change j < 8 at hj
      apply hns
      apply hStack off 8 hoff
      rw [← addr_spFrame_off (spFrame := sp) (off := off) (by omega),
        addr_add_nat (sp.toNat + off) j (by omega)]
      exact within_sub_range (by omega) hj
    simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc <;>
      rcases hacc with rfl | rfl
    · exact hWithin 160 (by decide) ha
    · exact hWithin 168 (by decide) ha
    · exact hWithin 176 (by decide) ha
    · exact hWithin 184 (by decide) ha
    · exact hWithin dst (by omega) ha
    · exact hWithin (dst + 8) (by omega) ha
    · exact hWithin (dst + 16) (by omega) ha
    · exact hWithin (dst + 24) (by omega) ha
  have hData (w : Bool) (p : Lantern.Reference.Address)
      (hp : p ∈ dataBytes e w (raw.evs ++ copyEvents e sp pc dst)) : p ∈ dataBytes e w raw.evs := by
    simp only [dataBytes, List.flatMap_append, List.filter_append, List.mem_append] at hp ⊢
    exact hp.elim id (fun h => False.elim (hCopyAbsent w p h))
  have hNoTemp (w : Bool) (p : Lantern.Reference.Address) (hp : p ∈ dataBytes e w raw.evs) :
      ¬Within (sp.toNat + 160) 32 p := by
    simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hp
    exact fun ht => hp.2.1 (hStack 160 32 (by decide) p ht)
  refine
    { raw := raw
      f := f
      copy := hc
      running := hc.running
      sp := hc.spPres
      pc := hc.pcNext
      nv := fun k hk hk' => (hc.regPres k (by omega) hk').trans (raw.nv k hk hk')
      x18 := (hc.regPres 18 (by decide) (by decide)).trans raw.x18
      res := ?_
      unchanged := ?_
      perm := ?_
      lazy := ?_
      writes := ?_
      reads := ?_
      targets := ?_
      lowBound := ?_
      len := ?_
      trace := ⟨raw.evs, raw.trace, rfl⟩ }
  · have hb := raw.res
    have hn : (DepositTreeRoot.hashPairBytes (bytesAt (fun p => s.mem.read8 p) left 32)
        (bytesAt (fun p => s.mem.read8 p) right 32)).size = 32 :=
      DepositTreeRoot.hashPairBytes_size _ _
    intro ⟨j, hj⟩
    have hj' : j < 32 := by omega
    change (⟨f.mem.read8 (addr (sp.toNat + dst + j))⟩ : UInt8) = _
    rw [hc.memory, pairCopy_byte _ _ _ hsFit hdFit _ hj']
    exact hb ⟨j, hj⟩
  · intro p hd ht hs
    rw [hc.memory, pairCopy_frame _ _ _ hdFit _ hd, raw.unchanged p ht hs]
  · intro p
    rw [hc.memory, pairCopy_perm, raw.perm]
  · intro p hp
    rw [hc.memory]
    exact pairCopy_lazy _ _ _ _ (raw.lazy p hp)
  · intro p hp
    have hm := hData true p hp
    exact False.elim (hNoTemp true p hm (raw.writes p hm))
  · intro p hp
    have hm := hData false p hp
    rcases raw.reads p hm with hl | hr | ht
    · exact Or.inl hl
    · exact Or.inr (Or.inl hr)
    · exact False.elim (hNoTemp false p hm ht)
  · intro ev hev t ht
    rcases List.mem_append.mp hev with hev | hev
    · exact raw.targets ev hev t ht
    · simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> simp at ht
  · intro ev hev
    rcases List.mem_append.mp hev with hev | hev
    · exact raw.lowBound ev hev
    · simp only [copyEvents, List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.length_append, copyEvents, List.length_cons, List.length_nil]
    have h := raw.len
    omega

private def iterEvs (e : Contract.Env) (spFrame : BitVec 64) (oddBit : Bool)
    (evs1 evs2 : List Event) : List Event :=
  (if oddBit then
    [ { pc := e.base + 64#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 68#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 72#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 76#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 88#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 92#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ] ++ evs1
   else
    [ { pc := e.base + 64#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 68#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 72#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 76#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 80#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 84#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 88#64, low := spFrame, accesses := [], target := none },
      { pc := e.base + 92#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ] ++ evs1) ++
  [ { pc := e.base + 112#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 116#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 120#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 124#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ] ++ evs2 ++
  [ { pc := e.base + 144#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 148#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 152#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 156#64, low := spFrame, accesses := [], target := none } ]

private theorem apart32_of_disjoint (x y : Nat) (hx : Fits x 32) (hy : Fits y 32)
    (hd : ∀ p, Within x 32 p → ¬Within y 32 p) : Apart x 32 y 32 := by
  unfold Apart
  by_contra h
  push Not at h
  unfold Fits at hx hy
  have hn : max x y < 2 ^ 64 := by omega
  apply hd (addr (max x y))
  all_goals unfold Within; rw [addr_toNat_ofNat hn]; omega

private def IterTrace (e : Contract.Env) (spFrame : BitVec 64) (a : Args) (count h : Nat)
    (evs : List Event) : Prop :=
  ∃ evs1 evs2,
    let branchAddr := a.tree + 8 + 32 * h
    let nodeAddr := spFrame.toNat + 96
    let zeroAddr := spFrame.toNat + 128
    let tempAddr := spFrame.toNat + 160
    let oddBit := decide ((count >>> h) % 2 = 1)
    let a1 : E1Hash2.Args :=
      if oddBit then ⟨branchAddr, nodeAddr, tempAddr⟩ else ⟨nodeAddr, zeroAddr, tempAddr⟩
    BufferedTrace e spFrame a1 96 96 evs1 ∧
    BufferedTrace e spFrame ⟨zeroAddr, zeroAddr, tempAddr⟩ 128 128 evs2 ∧
    evs = iterEvs e spFrame oddBit evs1 evs2

private theorem iterTrace_eq (e1 e2 : Contract.Env) (sp1 sp2 : BitVec 64) (a : Args) (count h : Nat)
    (evs1 evs2 : List Event) (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes) (hsp : sp1 = sp2)
    (ht1 : IterTrace e1 sp1 a count h evs1) (ht2 : IterTrace e2 sp2 a count h evs2) :
    evs1 = evs2 := by
  rcases ht1 with ⟨e1a, e1b, h1a, h1b, rfl⟩
  rcases ht2 with ⟨e2a, e2b, h2a, h2b, rfl⟩
  have hspn : sp1.toNat = sp2.toNat := by rw [hsp]
  have ha1 : e1a = e2a := bufferedTrace_eq e1 e2 sp1 sp2 _ 96 96 e1a e2a hbase htext hsp h1a (by simpa [hspn] using h2a)
  have ha2 : e1b = e2b := bufferedTrace_eq e1 e2 sp1 sp2 _ 128 128 e1b e2b hbase htext hsp h1b (by simpa [hspn] using h2b)
  simp [iterEvs, ha1, ha2, hbase, hsp]

set_option maxHeartbeats 4000000 in
private theorem run_iter
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64)
    (h : Nat) (hh : h < 32) (s0 : Arm64.State) (hinv : LoopInv e m a spFrame retAddr h s0) :
    ∃ sNext evs,
      LoopInv e m a spFrame retAddr (h + 1) sNext ∧
      (∀ {fEnd : Arm64.State} {evsTail : List Event},
        DWalk e.prog e.mkEvent 0 sNext fEnd evsTail →
        DWalk e.prog e.mkEvent 0 s0 fEnd (evs ++ evsTail)) ∧
      IterTrace e spFrame a (DepositTreeRoot.countAt m a.tree) h evs ∧
      (∀ p ∈ dataBytes e true evs, False) ∧
      (∀ p ∈ dataBytes e false evs, Within a.tree 1032 p) ∧
      (∀ ev ∈ evs, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 720) ∧
      evs.length ≤ 18028 := by
  rcases hent with ⟨hTree8, hTreeFit, _hout8, hOutFit, _hDisj⟩
  have hfixCopy := hfix
  rcases hfix with ⟨htext, _hentOff, hmk, hprog, _hce1, _hcsha, _he1L, _hshaL⟩
  have hcl0 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hroom := hadm.stackRoom
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hspFAl : spFrame.toNat % 8 = 0 := by rw [hspF_toNat]; have := hadm.spAligned; omega
  have hcl_of_mem : ∀ mem' : Arm64.Memory,
      (∀ p, image e p → mem'.read8 p = e.state.mem.read8 p) →
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' := fun mem' himg hp hl => by
    apply codeLoaded_of_read8_perm_lazy hcl0
    · intro p hwithin
      have hw' : Within e.base.toNat 224 p := by
        have hlen192 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 224 := by
          rw [ofWords_code_len, linkedWords_length]
        have hbase : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
        rw [hlen192, hbase] at hwithin
        exact hwithin
      exact himg p (by unfold image; exact within_of_within_sub (le_refl _) (by have := htext.1; unfold e1Text at this; omega) hw')
    · exact hp
    · exact hl
  have hf : ∀ (s : Arm64.State) (k : Fin 56) (inst : Arm64.Instr),
      decode linkedArr[k.val] = some inst →
      s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      (∀ p, image e p → s.mem.read8 p = e.state.mem.read8 p) →
      (∀ p, s.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      e.prog.fetchMem s.mem s.pc = some inst := fun s k inst hdec hpc himg hp hl => by
    rw [hprog, hpc]; exact fetch_caller e.base s.mem (hcl_of_mem s.mem himg hp hl) k inst hdec
  have hpc0 : s0.pc = e.base + 64#64 := by simpa [hh] using hinv.pc
  let branchAddr := a.tree + 8 + 32 * h
  let nodeAddr := spFrame.toNat + 96
  let zeroAddr := spFrame.toNat + 128
  let tempAddr := spFrame.toNat + 160
  have hBranch8 : branchAddr % 8 = 0 := by dsimp [branchAddr]; omega
  have hBranchFit : Fits branchAddr 32 := by unfold Fits at hTreeFit ⊢; dsimp [branchAddr]; omega
  have hTemp8 : tempAddr % 8 = 0 := by dsimp [tempAddr]; omega
  have hTempFit : Fits tempAddr 32 := by unfold Fits; dsimp [tempAddr]; omega
  have hTempStk : ∀ p, Within tempAddr 32 p → stack e p := fun p hp =>
    stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 160 32 (by decide) hp
  have hTempDisjE1 : ∀ p, Within tempAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hp hs; dsimp [tempAddr] at hp; omega
  have hBranchTemp : Apart branchAddr 32 tempAddr 32 := by
    apply apart32_of_disjoint _ _ hBranchFit hTempFit
    intro p hb ht
    exact (hadm.stackApart p (by simpa [hadm.stackBytes] using hTempStk p ht)).2.1
      (within_of_within_sub (by dsimp [branchAddr]; omega) (by dsimp [branchAddr]; omega) hb)
  have hNodeTemp : Apart nodeAddr 32 tempAddr 32 := Or.inl (by dsimp [nodeAddr, tempAddr]; omega)
  have hZeroTemp : Apart zeroAddr 32 tempAddr 32 := Or.inl (by dsimp [zeroAddr, tempAddr]; omega)
  have hNode8 : nodeAddr % 8 = 0 := by dsimp [nodeAddr]; omega
  have hNodeFit : Fits nodeAddr 32 := by unfold Fits; dsimp [nodeAddr]; omega
  have hZero8 : zeroAddr % 8 = 0 := by dsimp [zeroAddr]; omega
  have hZeroFit : Fits zeroAddr 32 := by unfold Fits; dsimp [zeroAddr]; omega
  have hNodeStk : ∀ p, Within nodeAddr 32 p → stack e p := fun p hp =>
    stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 96 32 (by omega) hp
  have hZeroStk : ∀ p, Within zeroAddr 32 p → stack e p := fun p hp =>
    stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 128 32 (by omega) hp
  have hBranchFoot : ∀ p, Within branchAddr 32 p → stack e p ∨ Within a.tree 1032 p := fun p hp =>
    Or.inr (within_of_within_sub (by dsimp [branchAddr]; omega) (by dsimp [branchAddr]; omega) hp)
  have hNodeDisjE1 : ∀ p, Within nodeAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hp hs; dsimp [nodeAddr] at hp; omega
  have hZeroDisjE1 : ∀ p, Within zeroAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hp hs; dsimp [zeroAddr] at hp; omega
  have hBranchDisjE1 : ∀ p, Within branchAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hs
    exact (hadm.stackApart p (by
      simpa [hadm.stackBytes] using
        stack_e1_to_caller e hadm.stackBytes hroom spFrame hspF ⟨hs.1, by omega⟩)).2.1
      (within_of_within_sub (by dsimp [branchAddr]; omega) (by dsimp [branchAddr]; omega) hp)
  have hdisj_node_zero : ∀ p, Within zeroAddr 32 p → ¬Within nodeAddr 32 p := fun p hz hn => by
    unfold Within at hz hn; dsimp [nodeAddr, zeroAddr] at hz hn; omega
  have hdisj_zero_node : ∀ p, Within nodeAddr 32 p → ¬Within zeroAddr 32 p := fun p hn hz => by
    unfold Within at hz hn; dsimp [nodeAddr, zeroAddr] at hz hn; omega
  -- Step i16..i18
  obtain ⟨s1, hs1_def⟩ : ∃ x, x = e.prog.evalInst i16 s0 := ⟨_, rfl⟩
  have hev16 : s1 = (s0.writeReg64 (.gpr 9#5) (addr a.tree + 8#64)).advancePC := by
    rw [hs1_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i16 s0 = _
    rw [i16, exec_add_imm64 _ _ 8#12 s0, show s0.readReg64 (.gpr 19#5) = addr a.tree from hinv.x19]; rfl
  obtain ⟨s2, hs2_def⟩ : ∃ x, x = e.prog.evalInst i17 s1 := ⟨_, rfl⟩
  have hShift5 : (BitVec.ofNat 64 h <<< 5) = BitVec.ofNat 64 (32 * h) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : h < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 32 * h < 2 ^ 64)]
    rw [show (2 : Nat) ^ 5 = 32 from rfl, Nat.mod_eq_of_lt (by omega : h * 32 < 2 ^ 64)]
    omega
  have hBranchEq : addr a.tree + 8#64 + (BitVec.ofNat 64 h <<< 5) = addr branchAddr := by
    rw [hShift5, addr_add_nat a.tree 8 (by unfold Fits at hTreeFit; omega),
      addr_add_nat (a.tree + 8) (32 * h) (by unfold Fits at hTreeFit; omega)]
  have hev17 : s2 = (s1.writeReg64 (.gpr 0#5) (addr branchAddr)).advancePC := by
    rw [hs2_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i17 s1 = _
    rw [i17, exec_add_shift64, hev16, readReg64_advancePC, readReg64_writeReg64_gpr_same _ _ _ (by decide),
      readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), show s0.readReg64 (.gpr 22#5) = BitVec.ofNat 64 h from hinv.x22, hBranchEq]
  obtain ⟨s3, hs3_def⟩ : ∃ x, x = e.prog.evalInst i18 s2 := ⟨_, rfl⟩
  have hs2_sp : s2.sp = spFrame := by rw [hev17, sp_advancePC, sp_writeReg64_gpr, hev16, sp_advancePC, sp_writeReg64_gpr, hinv.sp]
  have hTempEq : spFrame + 160#64 = addr tempAddr := (addr_spFrame_off (by omega)).symm
  have hNodeEq : spFrame + 96#64 = addr nodeAddr := (addr_spFrame_off (by omega)).symm
  have hZeroEq : spFrame + 128#64 = addr zeroAddr := (addr_spFrame_off (by omega)).symm
  have hev18 : s3 = (s2.writeReg64 (.gpr 1#5) (addr nodeAddr)).advancePC := by
    rw [hs3_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i18 s2 = _
    rw [i18, exec_add_sp_imm64 _ 0x60#12 s2, hs2_sp, ← hNodeEq]; rfl
  obtain ⟨s4, hs4_def⟩ : ∃ x, x = e.prog.evalInst i19 s3 := ⟨_, rfl⟩
  have hs3_x21 : s3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2 := by
    rw [hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev17, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev16, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide)]
    exact hinv.x21
  have hlsb : (s3.readReg64 (.gpr 21#5)).getLsbD 0 =
      decide (((DepositTreeRoot.countAt m a.tree >>> h) % 2) = 1) := by
    rw [hs3_x21, countAt_div_pow m a.tree h, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat]
    have hlt : DepositTreeRoot.countAt m a.tree / 2 ^ h < 2 ^ 64 := by
      have hc : DepositTreeRoot.countAt m a.tree < 2 ^ 64 := countAt_lt m a.tree
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc
    rw [Nat.mod_eq_of_lt hlt, Nat.testBit_zero]
  have hs3_mem : s3.mem = s0.mem := by
    rw [hev18, mem_advancePC, mem_writeReg64, hev17, mem_advancePC, mem_writeReg64, hev16, mem_advancePC, mem_writeReg64]
  have hs3_pc : s3.pc = e.base + 76#64 := by
    rw [hev18, pc_advancePC, pc_writeReg64, hev17, pc_advancePC, pc_writeReg64, hev16, pc_advancePC, pc_writeReg64, hpc0]; bv_omega
  have hs3_run : s3.status = .Running := by
    rw [hev18, status_advancePC, status_writeReg64, hev17, status_advancePC, status_writeReg64, hev16, status_advancePC, status_writeReg64, hinv.running]
  have hs3_sp : s3.sp = spFrame := by rw [hev18, sp_advancePC, sp_writeReg64_gpr, hs2_sp]
  have hlow_spF : (e.state.sp - spFrame).toNat ≤ 720 := by rw [hspF]; bv_omega
  have hlow_e1 : ∀ {ev : Event}, (spFrame - ev.low).toNat ≤ 528 → (e.state.sp - ev.low).toNat ≤ 720 := by
    intro ev hev; rw [hspF] at hev
    have hsub : e.state.sp - ev.low = 192#64 + (e.state.sp - 192#64 - ev.low) := by bv_omega
    rw [hsub]
    have hlt : 192 + (e.state.sp - 192#64 - ev.low).toNat < 2 ^ 64 := by omega
    rw [bv_add_toNat (by simpa using hlt)]
    change 192 + (e.state.sp - 192#64 - ev.low).toNat ≤ 720
    omega
  -- Branch i19 -> i23 -> sAfter1 (`e.base + 112#64`)
  let a1 : E1Hash2.Args :=
    if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then
      ⟨branchAddr, nodeAddr, tempAddr⟩ else ⟨nodeAddr, zeroAddr, tempAddr⟩
  have hBranchStep : ∃ (sAfter1 : Arm64.State) (evsBr1 : List Event) (evs1 : List Event),
      (∀ fPost tail,
        DWalk e.prog e.mkEvent 0 sAfter1 fPost tail →
        DWalk e.prog e.mkEvent 0 s3 fPost (evsBr1 ++ tail)) ∧
      sAfter1.status = .Running ∧
      sAfter1.pc = e.base + 112#64 ∧
      sAfter1.sp = spFrame ∧
      sAfter1.readReg64 (argReg 19) = addr a.tree ∧
      sAfter1.readReg64 (argReg 20) = addr a.out ∧
      sAfter1.readReg64 (argReg 21) = BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2 ∧
      sAfter1.readReg64 (argReg 22) = BitVec.ofNat 64 h ∧
      sAfter1.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      HoldsBytes (fun p => sAfter1.mem.read8 p) nodeAddr (DepositTreeRoot.loopRun m a.tree (h + 1)).1 ∧
      HoldsBytes (fun p => sAfter1.mem.read8 p) zeroAddr (DepositTreeRoot.loopRun m a.tree h).2.1 ∧
      (∀ off, off + 8 ≤ 96 → sAfter1.mem.read64 (spFrame + BitVec.ofNat 64 off) =
        s0.mem.read64 (spFrame + BitVec.ofNat 64 off)) ∧
      (∀ p, Within a.tree 1032 p → sAfter1.mem.read8 p = m p) ∧
      (∀ p, image e p → sAfter1.mem.read8 p = e.state.mem.read8 p) ∧
      (∀ p, ¬stack e p → ¬Within a.out 32 p → sAfter1.mem.read8 p = e.state.mem.read8 p) ∧
      (∀ p, sAfter1.mem.perm p = e.state.mem.perm p) ∧
      (∀ p, e.state.mem.isLazyFree p = false → sAfter1.mem.isLazyFree p = false) ∧
      BufferedTrace e spFrame a1 96 96 evs1 ∧
      evsBr1 = (if decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1) then
        [ { pc := e.base + 76#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 88#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 92#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ] ++ evs1
       else
        [ { pc := e.base + 76#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 80#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 84#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 88#64, low := spFrame, accesses := [], target := none },
          { pc := e.base + 92#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ] ++ evs1) ∧
      (∀ p ∈ dataBytes e true evs1, False) ∧
      (∀ p ∈ dataBytes e false evs1, Within a.tree 1032 p) ∧
      (∀ ev ∈ evs1, ∀ t, ev.target = some t → t = E1Inner.shaEntry e) ∧
      (∀ ev ∈ evs1, (spFrame - ev.low).toNat ≤ 528) ∧
      evs1.length ≤ 9004 := by
    by_cases hodd : (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1
    · have ha1Eq : a1 = ⟨branchAddr, nodeAddr, tempAddr⟩ := by simp [a1, hodd]
      have hev19 : s4 = s3.setPC (e.base + 88#64) := by
        rw [hs4_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i19 s3 = _
        rw [i19, exec_tbz_w32_nz, hlsb]
        simp only [hodd, decide_true, beq_self_eq_true, ↓reduceIte, hs3_pc]
        congr 1; bv_omega
      obtain ⟨s5, hs5_def⟩ : ∃ x, x = e.prog.evalInst i22 s4 := ⟨_, rfl⟩
      have hev22 : s5 = (s4.writeReg64 (.gpr 2#5) (addr tempAddr)).advancePC := by
        rw [hs5_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i22 s4 = _
        rw [i22, exec_add_sp_imm64 _ 0xa0#12 s4, show s4.sp = spFrame by rw [hev19]; exact hs3_sp, ← hTempEq]; rfl
      obtain ⟨sBl, hsBl_def⟩ : ∃ x, x = e.prog.evalInst i23 s5 := ⟨_, rfl⟩
      have hev23 : sBl = (s5.writeReg64 (.gpr 30#5) (e.base + 96#64)).setPC (e.base + 224#64) := by
        rw [hsBl_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i23 s5 = _
        rw [i23, exec_bl, show s5.pc = e.base + 92#64 by
          rw [hev22, pc_advancePC, pc_writeReg64, hev19, pc_setPC]; bv_omega]
        simp only [show e.base + 92#64 + 4#64 = e.base + 96#64 from by bv_omega,
          show e.base + 92#64 + 132#64 = e.base + 224#64 from by bv_omega]
      have hsBl_mem : sBl.mem = s0.mem := by
        rw [hev23, mem_setPC, mem_writeReg64, hev22, mem_advancePC, mem_writeReg64, hev19, mem_setPC, hs3_mem]
      have raw1 := eval_e1_call e m a hfixCopy hadm spFrame (e.base + 96#64) hspF sBl ⟨branchAddr, nodeAddr, tempAddr⟩
        ⟨hBranch8, hBranchFit, hNode8, hNodeFit, hTemp8, hTempFit, hBranchTemp, hNodeTemp⟩
        hBranchFoot (fun p hp => Or.inl (hNodeStk p hp))
        (fun p hp => Or.inl (hTempStk p hp)) hBranchDisjE1 hNodeDisjE1 hTempDisjE1
        (by rw [hev23, status_setPC, status_writeReg64, hev22, status_advancePC, status_writeReg64, hev19, status_setPC, hs3_run])
        (by rw [hev23]; rfl)
        (by rw [hev23, sp_setPC, sp_writeReg64_gpr, hev22, sp_advancePC, sp_writeReg64_gpr, hev19]; exact hs3_sp)
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev19, readReg64_setPC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev17, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5])
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev19, readReg64_setPC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 1#5])
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 2#5])
        (by dsimp only [argReg]; rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_same _ 30#5])
        (fun p => by rw [hsBl_mem]; exact hinv.perm p)
        (fun p hp => by rw [hsBl_mem]; exact hinv.lazy p hp)
        (fun p hp => by rw [hsBl_mem]; exact hinv.imgPres p hp)
      have res1 := buffer_e1_result e m a hfixCopy hadm spFrame hspF 96 96 (Or.inl ⟨rfl, rfl⟩)
        sBl branchAddr nodeAddr raw1
        (fun p => by rw [hsBl_mem]; exact hinv.perm p)
        (fun p hp => by rw [hsBl_mem]; exact hinv.lazy p hp)
        (fun p hp => by rw [hsBl_mem]; exact hinv.imgPres p hp)
      have hNodeNew : HoldsBytes (fun p => res1.f.mem.read8 p) nodeAddr (DepositTreeRoot.loopRun m a.tree (h + 1)).1 := by
        have hbr : bytesAt (fun p => sBl.mem.read8 p) branchAddr 32 = bytesAt m branchAddr 32 := by
          apply bytesAt_congr; intro j hj
          rw [hsBl_mem]; exact hinv.treePres _ (within_of_within_sub (by dsimp [branchAddr]; omega)
            (by dsimp [branchAddr]; omega) (within_of_add hBranchFit hj))
        have hnd : bytesAt (fun p => sBl.mem.read8 p) nodeAddr 32 = (DepositTreeRoot.loopRun m a.tree h).1 := by
          have h1 := bytesAt_eq_of_holdsBytes hinv.nodeBytes
          rw [(loopRun_sizes m a.tree h).1] at h1
          rw [← h1]; apply bytesAt_congr; intro j _; rw [hsBl_mem]
        have hmod : (DepositTreeRoot.loopRun m a.tree h).2.2 % 2 = 1 := by
          rw [countAt_div_pow, ← Nat.shiftRight_eq_div_pow]; exact hodd
        have hres1 := res1.res
        rw [hbr, hnd] at hres1
        simpa [DepositTreeRoot.loopRun, DepositTreeRoot.loopStep, hmod] using hres1
      have hPres := loopInv_pres_of_e1 e m a spFrame retAddr hspF hroom hadm hTreeFit hOutFit sBl res1.f
        96 (Or.inl rfl) (by simpa [nodeAddr] using res1.unchanged)
        (by simpa [hsBl_mem] using hinv.treePres) (by simpa [hsBl_mem] using hinv.imgPres)
        (by simpa [hsBl_mem] using hinv.unchanged)
      have hnvBl : ∀ k, 19 ≤ k → k ≤ 22 → sBl.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hb1 : BitVec.ofNat 5 k ≠ 30#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb2 : BitVec.ofNat 5 k ≠ 2#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb3 : BitVec.ofNat 5 k ≠ 1#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb4 : BitVec.ofNat 5 k ≠ 0#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb5 : BitVec.ofNat 5 k ≠ 9#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        dsimp only [argReg]
        rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ hb1,
          hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb2,
          hev19, readReg64_setPC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb3,
          hev17, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb4,
          hev16, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb5]
      refine ⟨res1.f, [e.mkEvent i19 s3, e.mkEvent i22 s4, e.mkEvent i23 s5] ++ res1.evs, res1.evs, ?_, res1.running, res1.pc, res1.sp,
        by rw [res1.nv 19 (by omega) (by omega), hnvBl 19 (by omega) (by omega), hinv.x19],
        by rw [res1.nv 20 (by omega) (by omega), hnvBl 20 (by omega) (by omega), hinv.x20],
        by rw [res1.nv 21 (by omega) (by omega), hnvBl 21 (by omega) (by omega), hinv.x21],
        by rw [res1.nv 22 (by omega) (by omega), hnvBl 22 (by omega) (by omega), hinv.x22],
        by rw [res1.x18]; dsimp only [argReg]
           rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev19, readReg64_setPC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev17, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev16, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide)]
           have hx := hinv.x18; dsimp only [argReg] at hx; exact hx,
        hNodeNew,
        holdsBytes_congr hinv.zeroBytes (fun j hj => by
          have hj32 : j < 32 := by rw [(loopRun_sizes m a.tree h).2] at hj; exact hj
          have hw : Within zeroAddr 32 (addr (zeroAddr + j)) := within_sub_range (by unfold Fits at hZeroFit; exact hZeroFit) hj32
          rw [res1.unchanged _ (hdisj_node_zero _ hw)
            (fun ht => by unfold Within at hw ht; dsimp [zeroAddr, tempAddr] at hw ht; omega)
            (hZeroDisjE1 _ hw), hsBl_mem]),
        fun off hoff => by rw [hPres.1 off hoff, hsBl_mem],
        hPres.2.1, hPres.2.2.1, hPres.2.2.2,
        fun p => by rw [res1.perm, hsBl_mem]; exact hinv.perm p,
        fun p hp => res1.lazy p (hsBl_mem ▸ hinv.lazy p hp),
        by rw [ha1Eq]; exact res1.trace,
        by
          have hsp5 : s5.sp = spFrame := by rw [hev22, sp_advancePC, sp_writeReg64_gpr, hev19]; exact hs3_sp
          have hsp4 : s4.sp = spFrame := by rw [hev19]; exact hs3_sp
          have hpc4 : s4.pc = e.base + 88#64 := by rw [hev19, pc_setPC]
          have hpc5 : s5.pc = e.base + 92#64 := by rw [hev22, pc_advancePC, pc_writeReg64, hpc4]; bv_omega
          simp only [decide_eq_true hodd, ↓reduceIte, hmk, mkEvent, E1Inner.mkEvent, dataAccesses,
            i19, i22, i23, hs3_pc, hs3_sp, hpc4, hsp4, hpc5, hsp5]
          rw [show e.base + 92#64 + 132#64 = e.base + 224#64 from by bv_omega],
        fun p hp => by
          have hw := res1.writes p hp
          exact absurd (hNodeStk p hw) (by
            simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp; exact hp.2.1),
        fun p hp => by
          rcases res1.reads p hp with hl | hr | ho
          · exact within_of_within_sub (by dsimp [branchAddr]; omega) (by dsimp [branchAddr]; omega) hl
          · exact absurd (hNodeStk p hr) (by
              simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hp; exact hp.2.1)
          · exact absurd (hNodeStk p ho) (by
              simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hp; exact hp.2.1),
        res1.targets, res1.lowBound, res1.len⟩
      intro fPost tail htail
      have hwBl : DWalk e.prog e.mkEvent 0 s5 fPost (e.mkEvent i23 s5 :: (res1.evs ++ tail)) := by
        refine .step (by rw [hev22, hev19]; exact hs3_run)
          (hf s5 23 i23 dec23 (by rw [hev22, pc_advancePC, pc_writeReg64, hev19, pc_setPC]; bv_omega)
            (fun p hp => by rw [hev22, mem_advancePC, mem_writeReg64, hev19, mem_setPC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev22, mem_advancePC, mem_writeReg64, hev19, mem_setPC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev22, mem_advancePC, mem_writeReg64, hev19, mem_setPC, hs3_mem]; exact hinv.lazy p hp))
          (by decide) ?_
        rw [depthAfter_call 0 rfl, ← hsBl_def,
          show e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls from hprog, hmk]
        have hcopy := res1.copy.walk fPost _ htail
        rw [hmk, hprog] at hcopy
        simpa only [BufferedCall.evs, List.append_assoc] using
          dwalk_compose_call (k := 1) (by omega) res1.raw.walk hcopy
      have hw22 : DWalk e.prog e.mkEvent 0 s4 fPost (e.mkEvent i22 s4 :: _) :=
        dwalk_flat_step' e i22 s4 fPost _ (by rw [hev19]; exact hs3_run)
          (hf s4 22 i22 dec22 (by rw [hev19]; rfl)
            (fun p hp => by rw [hev19, mem_setPC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev19, mem_setPC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev19, mem_setPC, hs3_mem]; exact hinv.lazy p hp))
          rfl rfl (by rw [← hs5_def]; exact hwBl)
      exact dwalk_flat_step' e i19 s3 fPost _ hs3_run
        (hf s3 19 i19 dec19 hs3_pc (fun p hp => hs3_mem ▸ hinv.imgPres p hp)
          (fun p => hs3_mem ▸ hinv.perm p) (fun p hp => hs3_mem ▸ hinv.lazy p hp))
        rfl rfl (by rw [← hs4_def]; exact hw22)
    · -- Even branch: i19 falls through to i20 -> i21 -> i22 -> i23
      have ha1Eq : a1 = ⟨nodeAddr, zeroAddr, tempAddr⟩ := by simp [a1, hodd]
      have hlsbF : (s3.readReg64 (.gpr 21#5)).getLsbD 0 = false := by rw [hlsb]; simp [hodd]
      have hev19 : s4 = s3.advancePC := by
        rw [hs4_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i19 s3 = _
        rw [i19, exec_tbz_w32_nz, hlsbF]; rfl
      obtain ⟨s5, hs5_def⟩ : ∃ x, x = e.prog.evalInst i20 s4 := ⟨_, rfl⟩
      have hev20 : s5 = (s4.writeReg64 (.gpr 0#5) (addr nodeAddr)).advancePC := by
        rw [hs5_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i20 s4 = _
        rw [i20, exec_add_sp_imm64 _ 0x60#12 s4, show s4.sp = spFrame by rw [hev19, sp_advancePC]; exact hs3_sp, ← hNodeEq]; rfl
      obtain ⟨s6, hs6_def⟩ : ∃ x, x = e.prog.evalInst i21 s5 := ⟨_, rfl⟩
      have hev21 : s6 = (s5.writeReg64 (.gpr 1#5) (addr zeroAddr)).advancePC := by
        rw [hs6_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i21 s5 = _
        rw [i21, exec_add_sp_imm64 _ 0x80#12 s5,
          show s5.sp = spFrame by rw [hev20, sp_advancePC, sp_writeReg64_gpr, hev19, sp_advancePC]; exact hs3_sp, ← hZeroEq]; rfl
      obtain ⟨s7, hs7_def⟩ : ∃ x, x = e.prog.evalInst i22 s6 := ⟨_, rfl⟩
      have hev22 : s7 = (s6.writeReg64 (.gpr 2#5) (addr tempAddr)).advancePC := by
        rw [hs7_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i22 s6 = _
        rw [i22, exec_add_sp_imm64 _ 0xa0#12 s6,
          show s6.sp = spFrame by rw [hev21, sp_advancePC, sp_writeReg64_gpr, hev20, sp_advancePC, sp_writeReg64_gpr, hev19, sp_advancePC]; exact hs3_sp, ← hTempEq]; rfl
      obtain ⟨sBl, hsBl_def⟩ : ∃ x, x = e.prog.evalInst i23 s7 := ⟨_, rfl⟩
      have hev23 : sBl = (s7.writeReg64 (.gpr 30#5) (e.base + 96#64)).setPC (e.base + 224#64) := by
        rw [hsBl_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i23 s7 = _
        rw [i23, exec_bl, show s7.pc = e.base + 92#64 by
          rw [hev22, pc_advancePC, pc_writeReg64, hev21, pc_advancePC, pc_writeReg64,
            hev20, pc_advancePC, pc_writeReg64, hev19, pc_advancePC, hs3_pc]; bv_omega]
        simp only [show e.base + 92#64 + 4#64 = e.base + 96#64 from by bv_omega,
          show e.base + 92#64 + 132#64 = e.base + 224#64 from by bv_omega]
      have hsBl_mem : sBl.mem = s0.mem := by
        rw [hev23, mem_setPC, mem_writeReg64, hev22, mem_advancePC, mem_writeReg64,
          hev21, mem_advancePC, mem_writeReg64, hev20, mem_advancePC, mem_writeReg64,
          hev19, mem_advancePC, hs3_mem]
      have raw1 := eval_e1_call e m a hfixCopy hadm spFrame (e.base + 96#64) hspF sBl ⟨nodeAddr, zeroAddr, tempAddr⟩
        ⟨hNode8, hNodeFit, hZero8, hZeroFit, hTemp8, hTempFit, hNodeTemp, hZeroTemp⟩
        (fun p hp => Or.inl (hNodeStk p hp))
        (fun p hp => Or.inl (hZeroStk p hp)) (fun p hp => Or.inl (hTempStk p hp))
        hNodeDisjE1 hZeroDisjE1 hTempDisjE1
        (by rw [hev23, status_setPC, status_writeReg64, hev22, status_advancePC, status_writeReg64,
                hev21, status_advancePC, status_writeReg64, hev20, status_advancePC, status_writeReg64,
                hev19, status_advancePC, hs3_run])
        (by rw [hev23]; rfl)
        (by rw [hev23, sp_setPC, sp_writeReg64_gpr, hev22, sp_advancePC, sp_writeReg64_gpr,
                hev21, sp_advancePC, sp_writeReg64_gpr, hev20, sp_advancePC, sp_writeReg64_gpr,
                hev19, sp_advancePC]; exact hs3_sp)
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev21, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev20, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5])
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev21, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 1#5])
        (by dsimp only [argReg]
            rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
                hev22, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 2#5])
        (by dsimp only [argReg]; rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_same _ 30#5])
        (fun p => by rw [hsBl_mem]; exact hinv.perm p)
        (fun p hp => by rw [hsBl_mem]; exact hinv.lazy p hp)
        (fun p hp => by rw [hsBl_mem]; exact hinv.imgPres p hp)
      have res1 := buffer_e1_result e m a hfixCopy hadm spFrame hspF 96 96 (Or.inl ⟨rfl, rfl⟩)
        sBl nodeAddr zeroAddr raw1
        (fun p => by rw [hsBl_mem]; exact hinv.perm p)
        (fun p hp => by rw [hsBl_mem]; exact hinv.lazy p hp)
        (fun p hp => by rw [hsBl_mem]; exact hinv.imgPres p hp)
      have hNodeNew : HoldsBytes (fun p => res1.f.mem.read8 p) nodeAddr (DepositTreeRoot.loopRun m a.tree (h + 1)).1 := by
        have hnd : bytesAt (fun p => sBl.mem.read8 p) nodeAddr 32 = (DepositTreeRoot.loopRun m a.tree h).1 := by
          have h1 := bytesAt_eq_of_holdsBytes hinv.nodeBytes
          rw [(loopRun_sizes m a.tree h).1] at h1
          rw [← h1]; apply bytesAt_congr; intro j _; rw [hsBl_mem]
        have hzr : bytesAt (fun p => sBl.mem.read8 p) zeroAddr 32 = (DepositTreeRoot.loopRun m a.tree h).2.1 := by
          have h1 := bytesAt_eq_of_holdsBytes hinv.zeroBytes
          rw [(loopRun_sizes m a.tree h).2] at h1
          rw [← h1]; apply bytesAt_congr; intro j _; rw [hsBl_mem]
        have hmod : (DepositTreeRoot.loopRun m a.tree h).2.2 % 2 ≠ 1 := by
          rw [countAt_div_pow, ← Nat.shiftRight_eq_div_pow]; exact hodd
        have hres1 := res1.res
        rw [hnd, hzr] at hres1
        simpa [DepositTreeRoot.loopRun, DepositTreeRoot.loopStep, hmod] using hres1
      have hPres := loopInv_pres_of_e1 e m a spFrame retAddr hspF hroom hadm hTreeFit hOutFit sBl res1.f
        96 (Or.inl rfl) (by simpa [nodeAddr] using res1.unchanged)
        (by simpa [hsBl_mem] using hinv.treePres) (by simpa [hsBl_mem] using hinv.imgPres)
        (by simpa [hsBl_mem] using hinv.unchanged)
      have hnvBl : ∀ k, 19 ≤ k → k ≤ 22 → sBl.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
        intro k hk1 hk2
        have hb1 : BitVec.ofNat 5 k ≠ 30#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb2 : BitVec.ofNat 5 k ≠ 2#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb3 : BitVec.ofNat 5 k ≠ 1#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb4 : BitVec.ofNat 5 k ≠ 0#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        have hb5 : BitVec.ofNat 5 k ≠ 9#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
        dsimp only [argReg]
        rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ hb1,
          hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb2,
          hev21, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb3,
          hev20, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb4,
          hev19, readReg64_advancePC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb3,
          hev17, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb4,
          hev16, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb5]
      refine ⟨res1.f, [e.mkEvent i19 s3, e.mkEvent i20 s4, e.mkEvent i21 s5, e.mkEvent i22 s6, e.mkEvent i23 s7] ++ res1.evs, res1.evs, ?_, res1.running, res1.pc, res1.sp,
        by rw [res1.nv 19 (by omega) (by omega), hnvBl 19 (by omega) (by omega), hinv.x19],
        by rw [res1.nv 20 (by omega) (by omega), hnvBl 20 (by omega) (by omega), hinv.x20],
        by rw [res1.nv 21 (by omega) (by omega), hnvBl 21 (by omega) (by omega), hinv.x21],
        by rw [res1.nv 22 (by omega) (by omega), hnvBl 22 (by omega) (by omega), hinv.x22],
        by rw [res1.x18]; dsimp only [argReg]
           rw [hev23, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev22, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev21, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev20, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev19, readReg64_advancePC, hev18, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev17, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
               hev16, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide)]
           have hx := hinv.x18; dsimp only [argReg] at hx; exact hx,
        hNodeNew,
        holdsBytes_congr hinv.zeroBytes (fun j hj => by
          have hj32 : j < 32 := by rw [(loopRun_sizes m a.tree h).2] at hj; exact hj
          have hw : Within zeroAddr 32 (addr (zeroAddr + j)) := within_sub_range (by unfold Fits at hZeroFit; exact hZeroFit) hj32
          rw [res1.unchanged _ (hdisj_node_zero _ hw)
            (fun ht => by unfold Within at hw ht; dsimp [zeroAddr, tempAddr] at hw ht; omega)
            (hZeroDisjE1 _ hw), hsBl_mem]),
        fun off hoff => by rw [hPres.1 off hoff, hsBl_mem],
        hPres.2.1, hPres.2.2.1, hPres.2.2.2,
        fun p => by rw [res1.perm, hsBl_mem]; exact hinv.perm p,
        fun p hp => res1.lazy p (hsBl_mem ▸ hinv.lazy p hp),
        by rw [ha1Eq]; exact res1.trace,
        by
          have hsp4 : s4.sp = spFrame := by rw [hev19, sp_advancePC]; exact hs3_sp
          have hsp5 : s5.sp = spFrame := by rw [hev20, sp_advancePC, sp_writeReg64_gpr, hsp4]
          have hsp6 : s6.sp = spFrame := by rw [hev21, sp_advancePC, sp_writeReg64_gpr, hsp5]
          have hsp7 : s7.sp = spFrame := by rw [hev22, sp_advancePC, sp_writeReg64_gpr, hsp6]
          have hpc4 : s4.pc = e.base + 80#64 := by rw [hev19, pc_advancePC, hs3_pc]; bv_omega
          have hpc5 : s5.pc = e.base + 84#64 := by rw [hev20, pc_advancePC, pc_writeReg64, hpc4]; bv_omega
          have hpc6 : s6.pc = e.base + 88#64 := by rw [hev21, pc_advancePC, pc_writeReg64, hpc5]; bv_omega
          have hpc7 : s7.pc = e.base + 92#64 := by rw [hev22, pc_advancePC, pc_writeReg64, hpc6]; bv_omega
          simp only [decide_eq_false hodd, Bool.false_eq_true, ↓reduceIte, hmk, mkEvent, E1Inner.mkEvent, dataAccesses,
            i19, i20, i21, i22, i23, hs3_pc, hs3_sp, hpc4, hsp4, hpc5, hsp5, hpc6, hsp6, hpc7, hsp7]
          rw [show e.base + 92#64 + 132#64 = e.base + 224#64 from by bv_omega],
        fun p hp => by
          have hw := res1.writes p hp
          exact absurd (hNodeStk p hw) (by
            simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at hp; exact hp.2.1),
        fun p hp => by
          rcases res1.reads p hp with hl | hr | ho
          · exact absurd (hNodeStk p hl) (by
              simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hp; exact hp.2.1)
          · exact absurd (hZeroStk p hr) (by
              simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hp; exact hp.2.1)
          · exact absurd (hNodeStk p ho) (by
              simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hp; exact hp.2.1),
        res1.targets, res1.lowBound, res1.len⟩
      intro fPost tail htail
      have hwBl : DWalk e.prog e.mkEvent 0 s7 fPost (e.mkEvent i23 s7 :: (res1.evs ++ tail)) := by
        refine .step (by rw [hev22, hev21, hev20, hev19]; exact hs3_run)
          (hf s7 23 i23 dec23 (by rw [hev22, pc_advancePC, pc_writeReg64, hev21, pc_advancePC, pc_writeReg64, hev20, pc_advancePC, pc_writeReg64, hev19, pc_advancePC, hs3_pc]; bv_omega)
            (fun p hp => by rw [hev22, hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev22, hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev22, hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.lazy p hp))
          (by decide) ?_
        rw [depthAfter_call 0 rfl, ← hsBl_def,
          show e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls from hprog, hmk]
        have hcopy := res1.copy.walk fPost _ htail
        rw [hmk, hprog] at hcopy
        simpa only [BufferedCall.evs, List.append_assoc] using
          dwalk_compose_call (k := 1) (by omega) res1.raw.walk hcopy
      have hw22 : DWalk e.prog e.mkEvent 0 s6 fPost (e.mkEvent i22 s6 :: _) :=
        dwalk_flat_step' e i22 s6 fPost _ (by rw [hev21, hev20, hev19]; exact hs3_run)
          (hf s6 22 i22 dec22 (by rw [hev21, pc_advancePC, pc_writeReg64, hev20, pc_advancePC, pc_writeReg64, hev19, pc_advancePC, hs3_pc]; bv_omega)
            (fun p hp => by rw [hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev21, hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.lazy p hp))
          rfl rfl (by rw [← hs7_def]; exact hwBl)
      have hw21 : DWalk e.prog e.mkEvent 0 s5 fPost (e.mkEvent i21 s5 :: _) :=
        dwalk_flat_step' e i21 s5 fPost _ (by rw [hev20, hev19]; exact hs3_run)
          (hf s5 21 i21 dec21 (by rw [hev20, pc_advancePC, pc_writeReg64, hev19, pc_advancePC, hs3_pc]; bv_omega)
            (fun p hp => by rw [hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev20, hev19, mem_advancePC, mem_writeReg64, mem_advancePC, hs3_mem]; exact hinv.lazy p hp))
          rfl rfl (by rw [← hs6_def]; exact hw22)
      have hw20 : DWalk e.prog e.mkEvent 0 s4 fPost (e.mkEvent i20 s4 :: _) :=
        dwalk_flat_step' e i20 s4 fPost _ (by rw [hev19]; exact hs3_run)
          (hf s4 20 i20 dec20 (by rw [hev19, pc_advancePC, hs3_pc]; bv_omega)
            (fun p hp => by rw [hev19, mem_advancePC, hs3_mem]; exact hinv.imgPres p hp)
            (fun p => by rw [hev19, mem_advancePC, hs3_mem]; exact hinv.perm p)
            (fun p hp => by rw [hev19, mem_advancePC, hs3_mem]; exact hinv.lazy p hp))
          rfl rfl (by rw [← hs5_def]; exact hw21)
      exact dwalk_flat_step' e i19 s3 fPost _ hs3_run
        (hf s3 19 i19 dec19 hs3_pc (fun p hp => hs3_mem ▸ hinv.imgPres p hp)
          (fun p => hs3_mem ▸ hinv.perm p) (fun p hp => hs3_mem ▸ hinv.lazy p hp))
        rfl rfl (by rw [← hs4_def]; exact hw20)
  rcases hBranchStep with ⟨sA1, evsBr1, evs1, hwBr1, hA1_run, hA1_pc, hA1_sp, hA1_19, hA1_20, hA1_21, hA1_22,
    hA1_18, hA1_node, hA1_zero, hA1_low96, hA1_tree, hA1_img, hA1_unch, hA1_perm, hA1_lazy,
    hA1_tr, hA1_ev, hA1_wr, hA1_rd, hA1_tgt, hA1_low, hA1_len⟩
  -- Second call: i28..i31 -> e1(zero, zero) -> zero (`sA2` at `e.base + 144#64`)
  obtain ⟨s24, hs24_def⟩ : ∃ x, x = e.prog.evalInst i28 sA1 := ⟨_, rfl⟩
  have hev24 : s24 = (sA1.writeReg64 (.gpr 0#5) (addr zeroAddr)).advancePC := by
    rw [hs24_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i28 sA1 = _
    rw [i28, exec_add_sp_imm64 _ 0x80#12 sA1, hA1_sp, ← hZeroEq]; rfl
  obtain ⟨s25, hs25_def⟩ : ∃ x, x = e.prog.evalInst i29 s24 := ⟨_, rfl⟩
  have hev25 : s25 = (s24.writeReg64 (.gpr 1#5) (addr zeroAddr)).advancePC := by
    rw [hs25_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i29 s24 = _
    rw [i29, exec_orr_mov_64, hev24, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5]
  obtain ⟨s26, hs26_def⟩ : ∃ x, x = e.prog.evalInst i30 s25 := ⟨_, rfl⟩
  have hev26 : s26 = (s25.writeReg64 (.gpr 2#5) (addr tempAddr)).advancePC := by
    rw [hs26_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i30 s25 = _
    rw [i30, exec_add_sp_imm64 _ 0xa0#12 s25,
      show s25.sp = spFrame by
        rw [hev25, sp_advancePC, sp_writeReg64_gpr, hev24, sp_advancePC, sp_writeReg64_gpr, hA1_sp],
      ← hTempEq]
    rfl
  obtain ⟨sBl2, hsBl2_def⟩ : ∃ x, x = e.prog.evalInst i31 s26 := ⟨_, rfl⟩
  have hev27 : sBl2 = (s26.writeReg64 (.gpr 30#5) (e.base + 128#64)).setPC (e.base + 224#64) := by
    rw [hsBl2_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i31 s26 = _
    rw [i31, exec_bl, show s26.pc = e.base + 124#64 by
      rw [hev26, pc_advancePC, pc_writeReg64, hev25, pc_advancePC, pc_writeReg64,
        hev24, pc_advancePC, pc_writeReg64, hA1_pc]; bv_omega]
    simp only [show e.base + 124#64 + 4#64 = e.base + 128#64 from by bv_omega,
      show e.base + 124#64 + 100#64 = e.base + 224#64 from by bv_omega]
  have hsBl2_mem : sBl2.mem = sA1.mem := by
    rw [hev27, mem_setPC, mem_writeReg64, hev26, mem_advancePC, mem_writeReg64,
      hev25, mem_advancePC, mem_writeReg64, hev24, mem_advancePC, mem_writeReg64]
  have raw2 := eval_e1_call e m a hfixCopy hadm spFrame (e.base + 128#64) hspF sBl2 ⟨zeroAddr, zeroAddr, tempAddr⟩
    ⟨hZero8, hZeroFit, hZero8, hZeroFit, hTemp8, hTempFit, hZeroTemp, hZeroTemp⟩
    (fun p hp => Or.inl (hZeroStk p hp))
    (fun p hp => Or.inl (hZeroStk p hp)) (fun p hp => Or.inl (hTempStk p hp))
    hZeroDisjE1 hZeroDisjE1 hTempDisjE1
    (by rw [hev27, status_setPC, status_writeReg64, hev26, status_advancePC, status_writeReg64,
            hev25, status_advancePC, status_writeReg64, hev24, status_advancePC, status_writeReg64, hA1_run])
    (by rw [hev27]; rfl)
    (by rw [hev27, sp_setPC, sp_writeReg64_gpr, hev26, sp_advancePC, sp_writeReg64_gpr,
            hev25, sp_advancePC, sp_writeReg64_gpr, hev24, sp_advancePC, sp_writeReg64_gpr]; exact hA1_sp)
    (by dsimp only [argReg]
        rw [hev27, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev26, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev25, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev24, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5])
    (by dsimp only [argReg]
        rw [hev27, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev26, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev25, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 1#5])
    (by dsimp only [argReg]
        rw [hev27, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev26, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 2#5])
    (by dsimp only [argReg]; rw [hev27, readReg64_setPC, readReg64_writeReg64_gpr_same _ 30#5])
    (fun p => by rw [hsBl2_mem]; exact hA1_perm p)
    (fun p hp => by rw [hsBl2_mem]; exact hA1_lazy p hp)
    (fun p hp => by rw [hsBl2_mem]; exact hA1_img p hp)
  have res2 := buffer_e1_result e m a hfixCopy hadm spFrame hspF 128 128 (Or.inr ⟨rfl, rfl⟩)
    sBl2 zeroAddr zeroAddr raw2
    (fun p => by rw [hsBl2_mem]; exact hA1_perm p)
    (fun p hp => by rw [hsBl2_mem]; exact hA1_lazy p hp)
    (fun p hp => by rw [hsBl2_mem]; exact hA1_img p hp)
  have hZeroNew : HoldsBytes (fun p => res2.f.mem.read8 p) zeroAddr (DepositTreeRoot.loopRun m a.tree (h + 1)).2.1 := by
    have hzr : bytesAt (fun p => sBl2.mem.read8 p) zeroAddr 32 = (DepositTreeRoot.loopRun m a.tree h).2.1 := by
      have h1 := bytesAt_eq_of_holdsBytes hA1_zero
      rw [(loopRun_sizes m a.tree h).2] at h1
      rw [← h1]; apply bytesAt_congr; intro j _; rw [hsBl2_mem]
    have hres2 := res2.res
    rw [hzr] at hres2
    simpa [DepositTreeRoot.loopRun, DepositTreeRoot.loopStep] using hres2
  have hPres2 := loopInv_pres_of_e1 e m a spFrame retAddr hspF hroom hadm hTreeFit hOutFit sBl2 res2.f
    128 (Or.inr rfl) (by simpa [zeroAddr] using res2.unchanged)
    (by simpa [hsBl2_mem] using hA1_tree) (by simpa [hsBl2_mem] using hA1_img)
    (by simpa [hsBl2_mem] using hA1_unch)
  -- Step i36..i39 from res2.f
  let s28 := res2.f
  obtain ⟨s29, hs29_def⟩ : ∃ x, x = e.prog.evalInst i36 s28 := ⟨_, rfl⟩
  obtain ⟨s30, hs30_def⟩ : ∃ x, x = e.prog.evalInst i37 s29 := ⟨_, rfl⟩
  obtain ⟨s31, hs31_def⟩ : ∃ x, x = e.prog.evalInst i38 s30 := ⟨_, rfl⟩
  obtain ⟨sNext, hsNext_def⟩ : ∃ x, x = e.prog.evalInst i39 s31 := ⟨_, rfl⟩
  have hs28_nv : ∀ k, 19 ≤ k → k ≤ 22 → s28.readReg64 (argReg k) = sA1.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hb1 : BitVec.ofNat 5 k ≠ 30#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
    have hb2 : BitVec.ofNat 5 k ≠ 2#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
    have hb3 : BitVec.ofNat 5 k ≠ 1#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
    have hb4 : BitVec.ofNat 5 k ≠ 0#5 := fun hq => by have := congrArg BitVec.toNat hq; simp at this; omega
    rw [res2.nv k hk1 (by omega)]; dsimp only [argReg]
    rw [hev27, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ hb1,
      hev26, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb2,
      hev25, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb3,
      hev24, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hb4]
  have hev28 : s29 = (s28.writeReg64 (.gpr 21#5) (BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree (h + 1)).2.2)).advancePC := by
    rw [hs29_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i36 s28 = _
    have hs28_21 : s28.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2 :=
      (hs28_nv 21 (by omega) (by omega)).trans hA1_21
    rw [i36, exec_lsr1_64, hs28_21]
    have hsEq : (BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2 >>> 1) =
        BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree (h + 1)).2.2 := by
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 64 (DepositTreeRoot.loopRun m a.tree h).2.2).toNat >>> 1) =
        (BitVec.ofNat 64 ((DepositTreeRoot.loopRun m a.tree h).2.2 / 2)).toNat
      have hc : (DepositTreeRoot.loopRun m a.tree h).2.2 < 2 ^ 64 := by
        rw [countAt_div_pow]
        have hct : DepositTreeRoot.countAt m a.tree < 2 ^ 64 := countAt_lt m a.tree
        exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hct
      simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc)]
    rw [hsEq]
  have hev29 : s30 = (s29.writeReg64 (.gpr 22#5) (BitVec.ofNat 64 (h + 1))).advancePC := by
    rw [hs30_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i37 s29 = _
    have hs28_22 : s28.readReg64 (.gpr 22#5) = BitVec.ofNat 64 h := (hs28_nv 22 (by omega) (by omega)).trans hA1_22
    rw [i37, exec_add_imm64 _ _ 1#12 s29, hev28, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hs28_22]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hs30_x22 : s30.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (h + 1) := by
    rw [hev29, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 22#5]
  have hev30 : s31 = (s30.setPState ((Arm64.evalAddSub .W64 .SUBS (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 32)).2.getD s30.pstate)).advancePC := by
    rw [hs31_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i38 s30 = _
    have hcm := exec_cmp_imm64 (.gpr 22#5) 0x20#12 s30
    rw [hs30_x22] at hcm
    have h32 : (0x20#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 32 := rfl
    rw [h32] at hcm
    cases hopt : (Arm64.evalAddSub .W64 .SUBS (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 32)).2 with
    | none =>
      have hcc := conditionHolds_CC_cmp64 (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 32)
      simp [hopt] at hcc
    | some ps =>
      rw [i38]; simp only [hopt, Option.getD_some] at hcm ⊢; exact hcm
  have hcc_s31 : Arm64.ConditionHolds .CC s31.pstate = decide (h + 1 < 32) := by
    have hcc := conditionHolds_CC_cmp64 (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 32)
    rw [hev30]
    cases hopt : (Arm64.evalAddSub .W64 .SUBS (BitVec.ofNat 64 (h + 1)) (BitVec.ofNat 64 32)).2 with
    | none => simp [hopt] at hcc
    | some ps =>
      simp only [hopt, Option.getD_some] at hcc ⊢
      have hpst : ((s30.setPState ps).advancePC).pstate = ps := rfl
      rw [hpst, hcc]
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : h + 1 < 2 ^ 64)]
  have hs31_pc : s31.pc = e.base + 156#64 := by
    rw [hev30, pc_advancePC, pc_setPState, hev29, pc_advancePC, pc_writeReg64, hev28, pc_advancePC, pc_writeReg64, res2.pc]; bv_omega
  have hev31 : sNext = if h + 1 < 32 then s31.setPC (e.base + 64#64) else s31.advancePC := by
    rw [hsNext_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i39 s31 = _
    rw [i39, exec_bCond_cc, hcc_s31, hs31_pc]
    by_cases hlt : h + 1 < 32
    · simp only [hlt, decide_true, ↓reduceIte, show e.base + 156#64 + (-92#64) = e.base + 64#64 from by bv_omega]
    · simp [hlt]
  have hsNext_mem : sNext.mem = res2.f.mem := by
    by_cases hlt : h + 1 < 32 <;>
    · rw [hev31]; simp only [hlt, ↓reduceIte]
      first | rw [mem_setPC] | rw [mem_advancePC]
      rw [hev30, mem_advancePC, mem_setPState, hev29, mem_advancePC, mem_writeReg64, hev28, mem_advancePC, mem_writeReg64]
  have hinvNext : LoopInv e m a spFrame retAddr (h + 1) sNext :=
    { running := by
        by_cases hlt : h + 1 < 32
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rw [hev30, hev29, hev28]; exact res2.running
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rw [hev30, hev29, hev28]; exact res2.running
      pc := by
        by_cases hlt : h + 1 < 32
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rfl
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rw [pc_advancePC, hs31_pc]; bv_omega
      sp := by
        by_cases hlt : h + 1 < 32
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rw [hev30, hev29, hev28]; exact res2.sp
        · rw [hev31]; simp only [hlt, ↓reduceIte]; rw [hev30, hev29, hev28]; exact res2.sp
      x19 := by
        dsimp only [argReg]
        have hx19 := (hs28_nv 19 (by omega) (by omega)).trans hA1_19
        dsimp only [argReg] at hx19
        by_cases hlt : h + 1 < 32 <;> (
          rw [hev31]; simp only [hlt, ↓reduceIte]
          first | rw [readReg64_setPC] | rw [readReg64_advancePC]
          rw [hev30, readReg64_advancePC, readReg64_setPState,
            hev29, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev28, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hx19])
      x20 := by
        dsimp only [argReg]
        have hx20 := (hs28_nv 20 (by omega) (by omega)).trans hA1_20
        dsimp only [argReg] at hx20
        by_cases hlt : h + 1 < 32 <;> (
          rw [hev31]; simp only [hlt, ↓reduceIte]
          first | rw [readReg64_setPC] | rw [readReg64_advancePC]
          rw [hev30, readReg64_advancePC, readReg64_setPState,
            hev29, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev28, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hx20])
      x21 := by
        dsimp only [argReg]
        by_cases hlt : h + 1 < 32 <;> (
          rw [hev31]; simp only [hlt, ↓reduceIte]
          first | rw [readReg64_setPC] | rw [readReg64_advancePC]
          rw [hev30, readReg64_advancePC, readReg64_setPState,
            hev29, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev28, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 21#5])
      x22 := by
        dsimp only [argReg]
        by_cases hlt : h + 1 < 32 <;> (
          rw [hev31]; simp only [hlt, ↓reduceIte]
          first | rw [readReg64_setPC] | rw [readReg64_advancePC]
          rw [hev30, readReg64_advancePC, readReg64_setPState,
            hev29, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 22#5])
      x18 := by
        dsimp only [argReg]
        have h18 := res2.x18; dsimp only [argReg] at h18
        by_cases hlt : h + 1 < 32 <;> (
          rw [hev31]; simp only [hlt, ↓reduceIte]
          first | rw [readReg64_setPC] | rw [readReg64_advancePC]
          rw [hev30, readReg64_advancePC, readReg64_setPState,
            hev29, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev28, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), h18,
            hev27, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev26, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev25, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev24, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide)]
          exact hA1_18)
      nodeBytes := by
        rw [hsNext_mem]
        exact holdsBytes_congr hA1_node (fun j hj => by
          have hj32 : j < 32 := by rw [(loopRun_sizes m a.tree (h + 1)).1] at hj; exact hj
          have hw : Within nodeAddr 32 (addr (nodeAddr + j)) := within_sub_range (by unfold Fits at hNodeFit; exact hNodeFit) hj32
          rw [res2.unchanged _ (hdisj_zero_node _ hw)
            (fun ht => by unfold Within at hw ht; dsimp [nodeAddr, tempAddr] at hw ht; omega)
            (hNodeDisjE1 _ hw), hsBl2_mem])
      zeroBytes := hsNext_mem ▸ hZeroNew
      savedX19 := by rw [hsNext_mem, hPres2.1 16 (by omega), hsBl2_mem, hA1_low96 16 (by omega), hinv.savedX19]
      savedX20 := by rw [hsNext_mem, hPres2.1 24 (by omega), hsBl2_mem, hA1_low96 24 (by omega), hinv.savedX20]
      savedX21 := by rw [hsNext_mem, hPres2.1 32 (by omega), hsBl2_mem, hA1_low96 32 (by omega), hinv.savedX21]
      savedX22 := by rw [hsNext_mem, hPres2.1 40 (by omega), hsBl2_mem, hA1_low96 40 (by omega), hinv.savedX22]
      savedX23 := by rw [hsNext_mem, hPres2.1 48 (by omega), hsBl2_mem, hA1_low96 48 (by omega), hinv.savedX23]
      savedX24 := by rw [hsNext_mem, hPres2.1 56 (by omega), hsBl2_mem, hA1_low96 56 (by omega), hinv.savedX24]
      savedX25 := by rw [hsNext_mem, hPres2.1 64 (by omega), hsBl2_mem, hA1_low96 64 (by omega), hinv.savedX25]
      savedX26 := by rw [hsNext_mem, hPres2.1 72 (by omega), hsBl2_mem, hA1_low96 72 (by omega), hinv.savedX26]
      savedX27 := by rw [hsNext_mem, hPres2.1 80 (by omega), hsBl2_mem, hA1_low96 80 (by omega), hinv.savedX27]
      savedX28 := by rw [hsNext_mem, hPres2.1 88 (by omega), hsBl2_mem, hA1_low96 88 (by omega), hinv.savedX28]
      savedX29 := by
        have hz := hPres2.1 0 (by omega); simp only [BitVec.add_zero] at hz
        have h0 := hA1_low96 0 (by omega); simp only [BitVec.add_zero] at h0
        rw [hsNext_mem, hz, hsBl2_mem, h0, hinv.savedX29]
      savedX30 := by rw [hsNext_mem, hPres2.1 8 (by omega), hsBl2_mem, hA1_low96 8 (by omega), hinv.savedX30]
      treePres := fun p hp => hsNext_mem ▸ hPres2.2.1 p hp
      imgPres := fun p hp => hsNext_mem ▸ hPres2.2.2.1 p hp
      unchanged := fun p hns hno => hsNext_mem ▸ hPres2.2.2.2 p hns hno
      perm := fun p => by rw [hsNext_mem, res2.perm, hsBl2_mem, hA1_perm p]
      lazy := fun p hp => hsNext_mem ▸ res2.lazy p (hsBl2_mem ▸ hA1_lazy p hp) }
  let evsFull := iterEvs e spFrame (decide ((DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1)) evs1 res2.evs
  have hwWalk : ∀ {fEnd : Arm64.State} {evsTail : List Event},
      DWalk e.prog e.mkEvent 0 sNext fEnd evsTail →
      DWalk e.prog e.mkEvent 0 s0 fEnd (evsFull ++ evsTail) := by
    intro fEnd evsTail htail
    have hw31 : DWalk e.prog e.mkEvent 0 s31 fEnd (e.mkEvent i39 s31 :: evsTail) :=
      dwalk_flat_step' e i39 s31 fEnd evsTail
        (by rw [hev30, hev29, hev28]; exact res2.running)
        (hf s31 39 i39 dec39 hs31_pc
          (fun p hp => by rw [hev30, hev29, hev28, mem_advancePC, mem_setPState, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hPres2.2.2.1 p hp)
          (fun p => by rw [hev30, hev29, hev28, mem_advancePC, mem_setPState, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, res2.perm, hsBl2_mem]; exact hA1_perm p)
          (fun p hp => by rw [hev30, hev29, hev28, mem_advancePC, mem_setPState, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact res2.lazy p (hsBl2_mem ▸ hA1_lazy p hp)))
        rfl rfl (by rw [← hsNext_def]; exact htail)
    have hw30 : DWalk e.prog e.mkEvent 0 s30 fEnd (e.mkEvent i38 s30 :: _) :=
      dwalk_flat_step' e i38 s30 fEnd _
        (by rw [hev29, hev28]; exact res2.running)
        (hf s30 38 i38 dec38 (by rw [hev29, pc_advancePC, pc_writeReg64, hev28, pc_advancePC, pc_writeReg64, res2.pc]; bv_omega)
          (fun p hp => by rw [hev29, hev28, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hPres2.2.2.1 p hp)
          (fun p => by rw [hev29, hev28, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, res2.perm, hsBl2_mem]; exact hA1_perm p)
          (fun p hp => by rw [hev29, hev28, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact res2.lazy p (hsBl2_mem ▸ hA1_lazy p hp)))
        rfl rfl (by rw [← hs31_def]; exact hw31)
    have hw29 : DWalk e.prog e.mkEvent 0 s29 fEnd (e.mkEvent i37 s29 :: _) :=
      dwalk_flat_step' e i37 s29 fEnd _
        (by rw [hev28]; exact res2.running)
        (hf s29 37 i37 dec37 (by rw [hev28, pc_advancePC, pc_writeReg64, res2.pc]; bv_omega)
          (fun p hp => by rw [hev28, mem_advancePC, mem_writeReg64]; exact hPres2.2.2.1 p hp)
          (fun p => by rw [hev28, mem_advancePC, mem_writeReg64, res2.perm, hsBl2_mem]; exact hA1_perm p)
          (fun p hp => by rw [hev28, mem_advancePC, mem_writeReg64]; exact res2.lazy p (hsBl2_mem ▸ hA1_lazy p hp)))
        rfl rfl (by rw [← hs30_def]; exact hw30)
    have hw28 : DWalk e.prog e.mkEvent 0 s28 fEnd (e.mkEvent i36 s28 :: _) :=
      dwalk_flat_step' e i36 s28 fEnd _ res2.running
        (hf s28 36 i36 dec36 res2.pc hPres2.2.2.1 (fun p => by rw [res2.perm, hsBl2_mem]; exact hA1_perm p)
          (fun p hp => res2.lazy p (hsBl2_mem ▸ hA1_lazy p hp)))
        rfl rfl (by rw [← hs29_def]; exact hw29)
    have hwBl2 : DWalk e.prog e.mkEvent 0 s26 fEnd
        (e.mkEvent i31 s26 :: (res2.evs ++ [e.mkEvent i36 s28, e.mkEvent i37 s29, e.mkEvent i38 s30, e.mkEvent i39 s31] ++ evsTail)) := by
      rw [List.append_assoc]
      refine .step (by rw [hev26, hev25, hev24]; exact hA1_run)
        (hf s26 31 i31 dec31 (by rw [hev26, pc_advancePC, pc_writeReg64, hev25, pc_advancePC, pc_writeReg64, hev24, pc_advancePC, pc_writeReg64, hA1_pc]; bv_omega)
          (fun p hp => by rw [hev26, hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_img p hp)
          (fun p => by rw [hev26, hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_perm p)
          (fun p hp => by rw [hev26, hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_lazy p hp))
        (by decide) ?_
      rw [depthAfter_call 0 rfl, ← hsBl2_def,
        show e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls from hprog, hmk]
      have hcopy := res2.copy.walk fEnd _ hw28
      rw [hmk, hprog] at hcopy
      simpa only [BufferedCall.evs, List.append_assoc, List.cons_append, List.nil_append] using
        dwalk_compose_call (k := 1) (by omega) res2.raw.walk hcopy
    have hw26 : DWalk e.prog e.mkEvent 0 s25 fEnd (e.mkEvent i30 s25 :: _) :=
      dwalk_flat_step' e i30 s25 fEnd _ (by rw [hev25, hev24]; exact hA1_run)
        (hf s25 30 i30 dec30 (by rw [hev25, pc_advancePC, pc_writeReg64, hev24, pc_advancePC, pc_writeReg64, hA1_pc]; bv_omega)
          (fun p hp => by rw [hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_img p hp)
          (fun p => by rw [hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_perm p)
          (fun p hp => by rw [hev25, hev24, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hA1_lazy p hp))
        rfl rfl (by rw [← hs26_def]; exact hwBl2)
    have hw25 : DWalk e.prog e.mkEvent 0 s24 fEnd (e.mkEvent i29 s24 :: _) :=
      dwalk_flat_step' e i29 s24 fEnd _ (by rw [hev24]; exact hA1_run)
        (hf s24 29 i29 dec29 (by rw [hev24, pc_advancePC, pc_writeReg64, hA1_pc]; bv_omega)
          (fun p hp => by rw [hev24, mem_advancePC, mem_writeReg64]; exact hA1_img p hp)
          (fun p => by rw [hev24, mem_advancePC, mem_writeReg64]; exact hA1_perm p)
          (fun p hp => by rw [hev24, mem_advancePC, mem_writeReg64]; exact hA1_lazy p hp))
        rfl rfl (by rw [← hs25_def]; exact hw26)
    have hw24 : DWalk e.prog e.mkEvent 0 sA1 fEnd (e.mkEvent i28 sA1 :: _) :=
      dwalk_flat_step' e i28 sA1 fEnd _ hA1_run
        (hf sA1 28 i28 dec28 hA1_pc hA1_img hA1_perm hA1_lazy)
        rfl rfl (by rw [← hs24_def]; exact hw25)
    have hwMid := hwBr1 fEnd _ hw24
    have hw18 : DWalk e.prog e.mkEvent 0 s2 fEnd (e.mkEvent i18 s2 :: _) :=
      dwalk_flat_step' e i18 s2 fEnd _ (by rw [hev17, hev16]; exact hinv.running)
        (hf s2 18 i18 dec18 (by rw [hev17, pc_advancePC, pc_writeReg64, hev16, pc_advancePC, pc_writeReg64, hpc0]; bv_omega)
          (fun p hp => by rw [hev17, hev16, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hinv.imgPres p hp)
          (fun p => by rw [hev17, hev16, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hinv.perm p)
          (fun p hp => by rw [hev17, hev16, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hinv.lazy p hp))
        rfl rfl (by rw [← hs3_def]; exact hwMid)
    have hw17 : DWalk e.prog e.mkEvent 0 s1 fEnd (e.mkEvent i17 s1 :: _) :=
      dwalk_flat_step' e i17 s1 fEnd _ (by rw [hev16]; exact hinv.running)
        (hf s1 17 i17 dec17 (by rw [hev16, pc_advancePC, pc_writeReg64, hpc0]; bv_omega)
          (fun p hp => by rw [hev16, mem_advancePC, mem_writeReg64]; exact hinv.imgPres p hp)
          (fun p => by rw [hev16, mem_advancePC, mem_writeReg64]; exact hinv.perm p)
          (fun p hp => by rw [hev16, mem_advancePC, mem_writeReg64]; exact hinv.lazy p hp))
        rfl rfl (by rw [← hs2_def]; exact hw18)
    have hw16 : DWalk e.prog e.mkEvent 0 s0 fEnd (e.mkEvent i16 s0 :: _) :=
      dwalk_flat_step' e i16 s0 fEnd _ hinv.running
        (hf s0 16 i16 dec16 hpc0 hinv.imgPres hinv.perm hinv.lazy)
        rfl rfl (by rw [← hs1_def]; exact hw17)
    have hEvEq : [e.mkEvent i16 s0, e.mkEvent i17 s1, e.mkEvent i18 s2] ++
        (evsBr1 ++
          ([e.mkEvent i28 sA1, e.mkEvent i29 s24, e.mkEvent i30 s25, e.mkEvent i31 s26] ++
            (res2.evs ++ [e.mkEvent i36 s28, e.mkEvent i37 s29, e.mkEvent i38 s30, e.mkEvent i39 s31]))) =
        evsFull := by
      have hsp1 : s1.sp = spFrame := by rw [hev16, sp_advancePC, sp_writeReg64_gpr, hinv.sp]
      have hsp24 : s24.sp = spFrame := by rw [hev24, sp_advancePC, sp_writeReg64_gpr, hA1_sp]
      have hsp25 : s25.sp = spFrame := by rw [hev25, sp_advancePC, sp_writeReg64_gpr, hsp24]
      have hsp26 : s26.sp = spFrame := by rw [hev26, sp_advancePC, sp_writeReg64_gpr, hsp25]
      have hs28_sp : s28.sp = spFrame := res2.sp
      have hs28_pc : s28.pc = e.base + 144#64 := res2.pc
      have hsp29 : s29.sp = spFrame := by rw [hev28, sp_advancePC, sp_writeReg64_gpr, hs28_sp]
      have hsp30 : s30.sp = spFrame := by rw [hev29, sp_advancePC, sp_writeReg64_gpr, hsp29]
      have hsp31 : s31.sp = spFrame := by rw [hev30, sp_advancePC, sp_setPState, hsp30]
      have hpc1 : s1.pc = e.base + 68#64 := by rw [hev16, pc_advancePC, pc_writeReg64, hpc0]; bv_omega
      have hpc2 : s2.pc = e.base + 72#64 := by rw [hev17, pc_advancePC, pc_writeReg64, hpc1]; bv_omega
      have hpc24 : s24.pc = e.base + 116#64 := by rw [hev24, pc_advancePC, pc_writeReg64, hA1_pc]; bv_omega
      have hpc25 : s25.pc = e.base + 120#64 := by rw [hev25, pc_advancePC, pc_writeReg64, hpc24]; bv_omega
      have hpc26 : s26.pc = e.base + 124#64 := by rw [hev26, pc_advancePC, pc_writeReg64, hpc25]; bv_omega
      have hpc29 : s29.pc = e.base + 148#64 := by rw [hev28, pc_advancePC, pc_writeReg64, hs28_pc]; bv_omega
      have hpc30 : s30.pc = e.base + 152#64 := by rw [hev29, pc_advancePC, pc_writeReg64, hpc29]; bv_omega
      have he16 : e.mkEvent i16 s0 = { pc := e.base + 64#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i16, hpc0, hinv.sp]
      have he17 : e.mkEvent i17 s1 = { pc := e.base + 68#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i17, hpc1, hsp1]
      have he18 : e.mkEvent i18 s2 = { pc := e.base + 72#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i18, hpc2, hs2_sp]
      have he24 : e.mkEvent i28 sA1 = { pc := e.base + 112#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i28, hA1_pc, hA1_sp]
      have he25 : e.mkEvent i29 s24 = { pc := e.base + 116#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i29, hpc24, hsp24]
      have he26 : e.mkEvent i30 s25 = { pc := e.base + 120#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i30, hpc25, hsp25]
      have he27 : e.mkEvent i31 s26 = { pc := e.base + 124#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i31, hpc26, hsp26]
        rw [show e.base + 124#64 + 100#64 = e.base + 224#64 from by bv_omega]
      have he28 : e.mkEvent i36 s28 = { pc := e.base + 144#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i36, hs28_pc, hs28_sp]
      have he29 : e.mkEvent i37 s29 = { pc := e.base + 148#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i37, hpc29, hsp29]
      have he30 : e.mkEvent i38 s30 = { pc := e.base + 152#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i38, hpc30, hsp30]
      have he31 : e.mkEvent i39 s31 = { pc := e.base + 156#64, low := spFrame, accesses := [], target := none } := by
        rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i39, hs31_pc, hsp31]
      rw [hA1_ev, he16, he17, he18, he24, he25, he26, he27, he28, he29, he30, he31]
      dsimp only [evsFull, iterEvs]
      by_cases hodd : (DepositTreeRoot.countAt m a.tree >>> h) % 2 = 1
      · simp only [hodd, decide_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
      · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    have hw16' : DWalk e.prog e.mkEvent 0 s0 fEnd
        (([e.mkEvent i16 s0, e.mkEvent i17 s1, e.mkEvent i18 s2] ++
          (evsBr1 ++
            ([e.mkEvent i28 sA1, e.mkEvent i29 s24, e.mkEvent i30 s25, e.mkEvent i31 s26] ++
              (res2.evs ++ [e.mkEvent i36 s28, e.mkEvent i37 s29, e.mkEvent i38 s30, e.mkEvent i39 s31])))) ++ evsTail) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hw16
    rw [hEvEq] at hw16'
    exact hw16'
  have hWr2 : ∀ p ∈ dataBytes e true res2.evs, False := fun p hp => by
    have hw := res2.writes p hp
    exact absurd (hZeroStk p hw) (by
      simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp; exact hp.2.1)
  have hRd2 : ∀ p ∈ dataBytes e false res2.evs, False := fun p hp => by
    rcases res2.reads p hp with hl | hr | ho <;> exact absurd (hZeroStk p (by assumption)) (by
      simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hp; exact hp.2.1)
  have hMemDataApp : ∀ b xs ys p, p ∈ dataBytes e b (xs ++ ys) → p ∈ dataBytes e b xs ∨ p ∈ dataBytes e b ys := by
    intro b xs ys p hp
    simp only [dataBytes, List.flatMap_append, List.filter_append, List.mem_append] at hp
    exact hp
  have hNilData : ∀ b, ∀ l : List Event, (∀ ev ∈ l, ev.accesses = []) → ∀ q, q ∈ dataBytes e b l → False := by
    intro b l hl q hq
    simp only [dataBytes, List.mem_filter, List.mem_flatMap] at hq
    rcases hq with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, _⟩, _⟩, _⟩
    rw [hl ev hev] at hacc; simp at hacc
  have hWrFull : ∀ p ∈ dataBytes e true evsFull, False := by
    intro p hp
    dsimp only [evsFull, iterEvs] at hp
    split at hp
    all_goals
      rcases hMemDataApp _ _ _ _ hp with hpL | hpPost
      · rcases hMemDataApp _ _ _ _ hpL with hpL1 | hpEv2
        · rcases hMemDataApp _ _ _ _ hpL1 with hpL2 | hpMid
          · rcases hMemDataApp _ _ _ _ hpL2 with hpPre | hpEv1
            · exact hNilData true _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p hpPre
            · exact hA1_wr p hpEv1
          · exact hNilData true _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl <;> rfl) p hpMid
        · exact hWr2 p hpEv2
      · exact hNilData true _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl <;> rfl) p hpPost
  have hRdFull : ∀ p ∈ dataBytes e false evsFull, Within a.tree 1032 p := by
    intro p hp
    dsimp only [evsFull, iterEvs] at hp
    split at hp
    all_goals
      rcases hMemDataApp _ _ _ _ hp with hpL | hpPost
      · rcases hMemDataApp _ _ _ _ hpL with hpL1 | hpEv2
        · rcases hMemDataApp _ _ _ _ hpL1 with hpL2 | hpMid
          · rcases hMemDataApp _ _ _ _ hpL2 with hpPre | hpEv1
            · exact False.elim (hNilData false _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) p hpPre)
            · exact hA1_rd p hpEv1
          · exact False.elim (hNilData false _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl <;> rfl) p hpMid)
        · exact False.elim (hRd2 p hpEv2)
      · exact False.elim (hNilData false _ (fun ev hev => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hev; rcases hev with rfl|rfl|rfl|rfl <;> rfl) p hpPost)
  have hTgtFull : ∀ ev ∈ evsFull, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e := by
    intro ev hev t ht
    dsimp only [evsFull, iterEvs] at hev
    split at hev <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    · rcases hev with (((hPre | he1) | hMid) | he2) | hPost
      · rcases hPre with rfl|rfl|rfl|rfl|rfl|rfl <;> (try (simp at ht; done)); left; exact Option.some.inj ht.symm
      · right; exact hA1_tgt ev he1 t ht
      · rcases hMid with rfl|rfl|rfl|rfl <;> (try (simp at ht; done)); left; exact Option.some.inj ht.symm
      · right; exact res2.targets ev he2 t ht
      · rcases hPost with rfl|rfl|rfl|rfl <;> simp at ht
    · rcases hev with (((hPre | he1) | hMid) | he2) | hPost
      · rcases hPre with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (try (simp at ht; done)); left; exact Option.some.inj ht.symm
      · right; exact hA1_tgt ev he1 t ht
      · rcases hMid with rfl|rfl|rfl|rfl <;> (try (simp at ht; done)); left; exact Option.some.inj ht.symm
      · right; exact res2.targets ev he2 t ht
      · rcases hPost with rfl|rfl|rfl|rfl <;> simp at ht
  have hLowFull : ∀ ev ∈ evsFull, (e.state.sp - ev.low).toNat ≤ 720 := by
    intro ev hev
    dsimp only [evsFull, iterEvs] at hev
    split at hev <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev
    · rcases hev with (((hPre | he1) | hMid) | he2) | hPost
      · rcases hPre with rfl|rfl|rfl|rfl|rfl|rfl <;> exact hlow_spF
      · exact hlow_e1 (hA1_low ev he1)
      · rcases hMid with rfl|rfl|rfl|rfl <;> exact hlow_spF
      · exact hlow_e1 (res2.lowBound ev he2)
      · rcases hPost with rfl|rfl|rfl|rfl <;> exact hlow_spF
    · rcases hev with (((hPre | he1) | hMid) | he2) | hPost
      · rcases hPre with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hlow_spF
      · exact hlow_e1 (hA1_low ev he1)
      · rcases hMid with rfl|rfl|rfl|rfl <;> exact hlow_spF
      · exact hlow_e1 (res2.lowBound ev he2)
      · rcases hPost with rfl|rfl|rfl|rfl <;> exact hlow_spF
  refine ⟨sNext, evsFull, hinvNext, hwWalk, ⟨evs1, res2.evs, hA1_tr, res2.trace, rfl⟩,
    hWrFull, hRdFull, hTgtFull, hLowFull, ?_⟩
  have hlen2 : res2.evs.length ≤ 9004 := res2.len
  dsimp only [evsFull, iterEvs]
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem dataBytes_mem_append (e : Contract.Env) (b : Bool) (xs ys : List Event)
    {p : Lantern.Reference.Address} (hp : p ∈ dataBytes e b (xs ++ ys)) :
    p ∈ dataBytes e b xs ∨ p ∈ dataBytes e b ys := by
  simp only [dataBytes, List.flatMap_append, List.filter_append, List.mem_append] at hp ⊢
  exact hp

private def LoopTrace (e : Contract.Env) (spFrame : BitVec 64) (a : Args) (count : Nat) :
    Nat → Nat → List Event → Prop
  | _, 0, evs => evs = []
  | h, rem + 1, evs => ∃ evH evR, evs = evH ++ evR ∧
      IterTrace e spFrame a count h evH ∧ LoopTrace e spFrame a count (h + 1) rem evR

private theorem loopTrace_eq (e1 e2 : Contract.Env) (sp1 sp2 : BitVec 64) (a : Args)
    (count : Nat) (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes) (hsp : sp1 = sp2) :
    ∀ rem h evs1 evs2,
      LoopTrace e1 sp1 a count h rem evs1 →
      LoopTrace e2 sp2 a count h rem evs2 →
      evs1 = evs2
  | 0, _, _, _, ht1, ht2 => by simp [LoopTrace] at ht1 ht2; rw [ht1, ht2]
  | rem + 1, h, evs1, evs2, ht1, ht2 => by
    rcases ht1 with ⟨h1, r1, rfl, ith1, lth1⟩
    rcases ht2 with ⟨h2, r2, rfl, ith2, lth2⟩
    rw [iterTrace_eq e1 e2 sp1 sp2 a count h h1 h2 hbase htext hsp ith1 ith2,
      loopTrace_eq e1 e2 sp1 sp2 a count hbase htext hsp rem (h + 1) r1 r2 lth1 lth2]

private theorem run_loop
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64) :
    ∀ rem h, h + rem ≤ 32 → ∀ s0, LoopInv e m a spFrame retAddr h s0 →
      ∃ sEnd evs,
        LoopInv e m a spFrame retAddr (h + rem) sEnd ∧
        (∀ {fEnd : Arm64.State} {evsTail : List Event},
          DWalk e.prog e.mkEvent 0 sEnd fEnd evsTail →
          DWalk e.prog e.mkEvent 0 s0 fEnd (evs ++ evsTail)) ∧
        LoopTrace e spFrame a (DepositTreeRoot.countAt m a.tree) h rem evs ∧
        (∀ p ∈ dataBytes e true evs, False) ∧
        (∀ p ∈ dataBytes e false evs, Within a.tree 1032 p) ∧
        (∀ ev ∈ evs, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e) ∧
        (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 720) ∧
        evs.length ≤ rem * 18028
  | 0, h, _, s0, hinv =>
    ⟨s0, [], hinv, fun h => h, rfl, fun _ hp => by simp [dataBytes] at hp,
      fun _ hp => by simp [dataBytes] at hp, fun _ hp => by simp at hp, fun _ hp => by simp at hp,
      by simp⟩
  | rem + 1, h, hle, s0, hinv => by
    obtain ⟨s1, evH, hinv1, hwH, htrH, hwrH, hrdH, htgtH, hlowH, hlenH⟩ :=
      run_iter e m a hent hfix hadm spFrame retAddr hspF h (by omega) s0 hinv
    obtain ⟨sEnd, evR, hinvEnd, hwR, htrR, hwrR, hrdR, htgtR, hlowR, hlenR⟩ :=
      run_loop e m a hent hfix hadm spFrame retAddr hspF rem (h + 1) (by omega) s1 hinv1
    have hinvEnd' : LoopInv e m a spFrame retAddr (h + (rem + 1)) sEnd := by
      simpa [Nat.add_assoc, Nat.add_comm 1 rem] using hinvEnd
    refine ⟨sEnd, evH ++ evR, hinvEnd', fun htail => by
      simpa [List.append_assoc] using hwH (hwR htail),
      ⟨evH, evR, rfl, htrH, htrR⟩,
      fun p hp => by rcases dataBytes_mem_append e true evH evR hp with hp1 | hp2; exact hwrH p hp1; exact hwrR p hp2,
      fun p hp => by rcases dataBytes_mem_append e false evH evR hp with hp1 | hp2; exact hrdH p hp1; exact hrdR p hp2,
      fun ev hev t ht => by
        rcases List.mem_append.mp hev with h1 | h2
        · exact htgtH ev h1 t ht
        · exact htgtR ev h2 t ht,
      fun ev hev => by
        rcases List.mem_append.mp hev with h1 | h2
        · exact hlowH ev h1
        · exact hlowR ev h2,
      by rw [List.length_append, Nat.succ_mul]; omega⟩

private def epiloguePreEvs (e : Contract.Env) (spFrame : BitVec 64) (a : Args) : List Event :=
  [ { pc := e.base + 160#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 164#64, low := spFrame, accesses := [⟨false, addr a.tree, 8⟩], target := none },
    { pc := e.base + 168#64, low := spFrame, accesses := [⟨true, spFrame + 160#64, 8⟩, ⟨true, spFrame + 168#64, 8⟩], target := none },
    { pc := e.base + 172#64, low := spFrame, accesses := [⟨true, spFrame + 176#64, 8⟩, ⟨true, spFrame + 184#64, 8⟩], target := none },
    { pc := e.base + 176#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 180#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 184#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 188#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } ]

private def epiloguePostEvs (e : Contract.Env) (spFrame sp0 : BitVec 64) : List Event :=
  [ { pc := e.base + 192#64, low := spFrame, accesses := [], target := none },
    { pc := e.base + 196#64, low := spFrame, accesses := [⟨false, spFrame + 80#64, 8⟩, ⟨false, spFrame + 88#64, 8⟩], target := none },
    { pc := e.base + 200#64, low := spFrame, accesses := [⟨false, spFrame + 64#64, 8⟩, ⟨false, spFrame + 72#64, 8⟩], target := none },
    { pc := e.base + 204#64, low := spFrame, accesses := [⟨false, spFrame + 48#64, 8⟩, ⟨false, spFrame + 56#64, 8⟩], target := none },
    { pc := e.base + 208#64, low := spFrame, accesses := [⟨false, spFrame + 32#64, 8⟩, ⟨false, spFrame + 40#64, 8⟩], target := none },
    { pc := e.base + 212#64, low := spFrame, accesses := [⟨false, spFrame + 16#64, 8⟩, ⟨false, spFrame + 24#64, 8⟩], target := none },
    { pc := e.base + 216#64, low := spFrame, accesses := [⟨false, spFrame, 8⟩, ⟨false, spFrame + 8#64, 8⟩], target := none },
    { pc := e.base + 220#64, low := sp0, accesses := [], target := none } ]

private def EpiTrace (e : Contract.Env) (spFrame sp0 : BitVec 64) (a : Args) (evs : List Event) : Prop :=
  ∃ evs3,
    let nodeAddr := spFrame.toNat + 96
    let sizeAddr := spFrame.toNat + 160
    E1Trace e spFrame ⟨nodeAddr, sizeAddr, a.out⟩ evs3 ∧
    evs = epiloguePreEvs e spFrame a ++ evs3 ++ epiloguePostEvs e spFrame sp0

private theorem epiTrace_eq (e1 e2 : Contract.Env) (sp1 sp2 sp0_1 sp0_2 : BitVec 64) (a : Args)
    (evs1 evs2 : List Event) (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes) (hsp : sp1 = sp2) (hsp0 : sp0_1 = sp0_2)
    (ht1 : EpiTrace e1 sp1 sp0_1 a evs1) (ht2 : EpiTrace e2 sp2 sp0_2 a evs2) :
    evs1 = evs2 := by
  rcases ht1 with ⟨e1c, h1c, rfl⟩
  rcases ht2 with ⟨e2c, h2c, rfl⟩
  have hspn : sp1.toNat = sp2.toNat := by rw [hsp]
  have hc : e1c = e2c := e1Trace_eq e1 e2 sp1 sp2 _ e1c e2c hbase htext hsp h1c (by simpa [hspn] using h2c)
  simp [epiloguePreEvs, epiloguePostEvs, hc, hbase, hsp, hsp0]

set_option maxHeartbeats 4000000 in
private theorem run_epilogue
    (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m)
    (spFrame retAddr : BitVec 64) (hspF : spFrame = e.state.sp - 192#64) (hretAddr : retAddr = ret e)
    (s32 : Arm64.State) (hinv : LoopInv e m a spFrame retAddr 32 s32) :
    ∃ f evs,
      DWalk e.prog e.mkEvent 0 s32 f evs ∧
      EpiTrace e spFrame e.state.sp a evs ∧
      f.status = .Running ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      Returned e f ∧
      HoldsBytes (fun p => f.mem.read8 p) a.out (DepositTreeRoot.depositTreeRootBytes m a) ∧
      (∀ p ∈ dataBytes e true evs, Within a.out 32 p) ∧
      (∀ p ∈ dataBytes e false evs, Within a.tree 1032 p ∨ Within a.out 32 p) ∧
      (∀ p, ¬stack e p → ¬Within a.out 32 p → f.mem.read8 p = e.state.mem.read8 p) ∧
      (∀ ev ∈ evs, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e) ∧
      (∀ ev ∈ evs, (e.state.sp - ev.low).toNat ≤ 720) ∧
      evs.length ≤ 9020 := by
  have hentCopy := hent
  rcases hent with ⟨_hTree8, hTreeFit, hOut8, hOutFit, hDisj⟩
  have hfixCopy := hfix
  rcases hfix with ⟨htext, _hentOff, hmk, hprog, _hce1, _hcsha, _he1L, _hshaL⟩
  have hcl0 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded e.state.mem := by
    rw [← hprog]; exact hadm.loaded
  have hroom := hadm.stackRoom
  have hspF_toNat : spFrame.toNat = e.state.sp.toNat - 192 :=
    spFrame_toNat_eq e.state.sp spFrame hroom hspF
  have hspF_lt : spFrame.toNat + 192 ≤ 2 ^ 64 := by have := e.state.sp.isLt; omega
  have hspFAl : spFrame.toNat % 16 = 0 := by rw [hspF_toNat]; have := hadm.spAligned; omega
  have hspAdd : spFrame + 192#64 = e.state.sp := by rw [hspF]; bv_omega
  have hcl_of_mem : ∀ mem' : Arm64.Memory,
      (∀ p, image e p → mem'.read8 p = e.state.mem.read8 p) →
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).CodeLoaded mem' := fun mem' himg hp hl => by
    apply codeLoaded_of_read8_perm_lazy hcl0
    · intro p hwithin
      have hw' : Within e.base.toNat 224 p := by
        have hlen192 : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 224 := by
          rw [ofWords_code_len, linkedWords_length]
        have hbase : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
        rw [hlen192, hbase] at hwithin
        exact hwithin
      exact himg p (by unfold image; exact within_of_within_sub (le_refl _) (by have := htext.1; unfold e1Text at this; omega) hw')
    · exact hp
    · exact hl
  have hf : ∀ (s : Arm64.State) (k : Fin 56) (inst : Arm64.Instr),
      decode linkedArr[k.val] = some inst →
      s.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      (∀ p, image e p → s.mem.read8 p = e.state.mem.read8 p) →
      (∀ p, s.mem.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false) →
      e.prog.fetchMem s.mem s.pc = some inst := fun s k inst hdec hpc himg hp hl => by
    rw [hprog, hpc]; exact fetch_caller e.base s.mem (hcl_of_mem s.mem himg hp hl) k inst hdec
  have hpc0 : s32.pc = e.base + 160#64 := by simpa using hinv.pc
  let nodeAddr := spFrame.toNat + 96
  let sizeAddr := spFrame.toNat + 160
  have hNode8 : nodeAddr % 8 = 0 := by dsimp [nodeAddr]; omega
  have hNodeFit : Fits nodeAddr 32 := by unfold Fits; dsimp [nodeAddr]; omega
  have hSize8 : sizeAddr % 8 = 0 := by dsimp [sizeAddr]; omega
  have hSizeFit : Fits sizeAddr 32 := by unfold Fits; dsimp [sizeAddr]; omega
  have hNodeEq : spFrame + 96#64 = addr nodeAddr := (addr_spFrame_off (by omega)).symm
  have hSizeEq : spFrame + 160#64 = addr sizeAddr := (addr_spFrame_off (by omega)).symm
  have hNodeStk : ∀ p, Within nodeAddr 32 p → stack e p := fun p hp =>
    stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 96 32 (by omega) hp
  have hSizeStk : ∀ p, Within sizeAddr 32 p → stack e p := fun p hp =>
    stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 160 32 (by omega) hp
  have hcw_stack : ∀ (mem' : Arm64.Memory),
      (∀ p, mem'.perm p = e.state.mem.perm p) →
      (∀ p, e.state.mem.isLazyFree p = false → mem'.isLazyFree p = false) →
      ∀ off, off + 8 ≤ 192 → mem'.canWrite (spFrame + BitVec.ofNat 64 off) 8 = true :=
    fun mem' hp hl off hoff =>
      canWrite8_of_perm_lazy e.state.mem mem' _ hp hl (fun j hj => by
        have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
        have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
        rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
        exact (hadm.stackPerm _ (by
          have hwt : Within (spFrame.toNat + (off + j)) 1 (addr (spFrame.toNat + off + j)) := by
            unfold Within
            rw [addr_toNat_ofNat (by omega)]
            omega
          simpa [hadm.stackBytes] using
            stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF (off + j) 1 (by omega) hwt)).2)
  have hcr_tree : s32.mem.canRead (addr a.tree) 8 = true :=
    canRead8_of_perm_lazy e.state.mem s32.mem _ hinv.perm hinv.lazy (fun j hj => by
      rw [addr_add_nat a.tree j (by unfold Fits at hTreeFit; omega)]
      exact hadm.readPerm _ (within_of_add hTreeFit (by omega)))
  obtain ⟨s33, hs33_def⟩ : ∃ x, x = e.prog.evalInst i40 s32 := ⟨_, rfl⟩
  have hev32 : s33 = (s32.writeReg64 (.gpr 9#5) (spFrame + 160#64)).advancePC := by
    rw [hs33_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i40 s32 = _
    rw [i40, exec_add_sp_imm64 _ 0xa0#12 s32, hinv.sp]; rfl
  obtain ⟨s34, hs34_def⟩ : ∃ x, x = e.prog.evalInst i41 s33 := ⟨_, rfl⟩
  have hinv_x19 : s32.readReg64 (.gpr 19#5) = addr a.tree := hinv.x19
  have hs33_x19 : s33.readReg64 (.gpr 19#5) = addr a.tree := by
    rw [hev32, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hinv_x19]
  have hev33 : s34 = (s33.writeReg64 (.gpr 10#5) (s32.mem.read64 (addr a.tree))).advancePC := by
    rw [hs34_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i41 s33 = _
    rw [i41, exec_ldr_gpr_x64 _ _ 0#64 s33 (by decide)
      (by rw [hs33_x19, BitVec.add_zero, hev32, mem_advancePC, mem_writeReg64]; exact hcr_tree),
      hs33_x19, BitVec.add_zero, hev32, mem_advancePC, mem_writeReg64]
  let count64 : BitVec 64 := s32.mem.read64 (addr a.tree)
  have hcount64_toNat : count64.toNat = DepositTreeRoot.countAt m a.tree :=
    read64_addr_eq_countAt s32.mem m a.tree (by unfold Fits at hTreeFit ⊢; omega)
      (fun p hp => hinv.treePres p (within_of_within_sub (by omega) (by omega) hp))
  obtain ⟨s35, hs35_def⟩ : ∃ x, x = e.prog.evalInst i42 s34 := ⟨_, rfl⟩
  have hs34_x9 : s34.readReg64 (.gpr 9#5) = spFrame + 160#64 := by
    rw [hev33, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev32, readReg64_advancePC, readReg64_writeReg64_gpr_same s32 (9#5) (spFrame + 160#64) (by decide)]
  have hs34_x10 : s34.readReg64 (.gpr 10#5) = count64 := by
    rw [hev33, readReg64_advancePC, readReg64_writeReg64_gpr_same s33 (10#5) _ (by decide)]
  have hs34_mem : s34.mem = s32.mem := by rw [hev33, mem_advancePC, mem_writeReg64, hev32, mem_advancePC, mem_writeReg64]
  have hs34_perm : ∀ p, s34.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs34_mem]; exact hinv.perm p
  have hs34_lazy : ∀ p, e.state.mem.isLazyFree p = false → s34.mem.isLazyFree p = false := fun p hp => by
    rw [hs34_mem]; exact hinv.lazy p hp
  have hev34 : s35 = (s34.setMem ((s34.mem.write64 (spFrame + 160#64) count64).write64
      (spFrame + 168#64) 0#64)).advancePC := by
    rw [hs35_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i42 s34 = _
    rw [i42]
    exact exec_stp_gpr_spFrame (.gpr 9#5) (.gpr 10#5) .xzr 0#64 s34 (spFrame + 160#64)
      (spFrame + 160#64) (spFrame + 168#64) count64 0#64
      (by decide) hs34_x9 (by bv_omega) (by bv_omega) hs34_x10 (readReg64_xzr s34)
      (hcw_stack s34.mem hs34_perm hs34_lazy 160 (by omega))
      (hcw_stack s34.mem hs34_perm hs34_lazy 168 (by omega))
  obtain ⟨s36, hs36_def⟩ : ∃ x, x = e.prog.evalInst i43 s35 := ⟨_, rfl⟩
  have hs35_x9 : s35.readReg64 (.gpr 9#5) = spFrame + 160#64 := by rw [hev34, readReg64_advancePC, readReg64_setMem, hs34_x9]
  have hs35_perm : ∀ p, s35.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev34, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs34_mem, hinv.perm]
  have hs35_lazy : ∀ p, e.state.mem.isLazyFree p = false → s35.mem.isLazyFree p = false := by
    intro p hp; rw [hev34, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs34_mem ▸ hinv.lazy p hp))
  have hev35 : s36 = (s35.setMem ((s35.mem.write64 (spFrame + 176#64) 0#64).write64
      (spFrame + 184#64) 0#64)).advancePC := by
    rw [hs36_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i43 s35 = _
    rw [i43]
    exact exec_stp_gpr_spFrame (.gpr 9#5) .xzr .xzr 16#64 s35 (spFrame + 160#64)
      (spFrame + 176#64) (spFrame + 184#64) 0#64 0#64
      (by decide) hs35_x9 (by bv_omega) (by bv_omega) (readReg64_xzr s35) (readReg64_xzr s35)
      (hcw_stack s35.mem hs35_perm hs35_lazy 176 (by omega))
      (hcw_stack s35.mem hs35_perm hs35_lazy 184 (by omega))
  obtain ⟨s37, hs37_def⟩ : ∃ x, x = e.prog.evalInst i44 s36 := ⟨_, rfl⟩
  have hs36_sp : s36.sp = spFrame := by
    rw [hev35, sp_advancePC, sp_setMem, hev34, sp_advancePC, sp_setMem, hev33, sp_advancePC,
      sp_writeReg64_gpr, hev32, sp_advancePC, sp_writeReg64_gpr, hinv.sp]
  have hev36 : s37 = (s36.writeReg64 (.gpr 0#5) (addr nodeAddr)).advancePC := by
    rw [hs37_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i44 s36 = _
    rw [i44, exec_add_sp_imm64 _ 0x60#12 s36, hs36_sp, ← hNodeEq]; rfl
  obtain ⟨s38, hs38_def⟩ : ∃ x, x = e.prog.evalInst i45 s37 := ⟨_, rfl⟩
  have hs37_sp : s37.sp = spFrame := by rw [hev36, sp_advancePC, sp_writeReg64_gpr, hs36_sp]
  have hev37 : s38 = (s37.writeReg64 (.gpr 1#5) (addr sizeAddr)).advancePC := by
    rw [hs38_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i45 s37 = _
    rw [i45, exec_add_sp_imm64 _ 0xa0#12 s37, hs37_sp, ← hSizeEq]; rfl
  obtain ⟨s39, hs39_def⟩ : ∃ x, x = e.prog.evalInst i46 s38 := ⟨_, rfl⟩
  have hs38_x20 : s38.readReg64 (.gpr 20#5) = addr a.out := by
    rw [hev37, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev36, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev35, readReg64_advancePC, readReg64_setMem, hev34, readReg64_advancePC, readReg64_setMem,
      hev33, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev32, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), show s32.readReg64 (.gpr 20#5) = addr a.out from hinv.x20]
  have hev38 : s39 = (s38.writeReg64 (.gpr 2#5) (addr a.out)).advancePC := by
    rw [hs39_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i46 s38 = _
    rw [i46, exec_orr_mov_64, hs38_x20]
  obtain ⟨sBl3, hsBl3_def⟩ : ∃ x, x = e.prog.evalInst i47 s39 := ⟨_, rfl⟩
  have hs39_pc : s39.pc = e.base + 188#64 := by
    rw [hev38, hev37, hev36, hev35, hev34, hev33, hev32]
    simp only [pc_advancePC, pc_writeReg64, pc_setMem, hpc0]; bv_omega
  have hev39 : sBl3 = (s39.writeReg64 (.gpr 30#5) (e.base + 192#64)).setPC (e.base + 224#64) := by
    rw [hsBl3_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i47 s39 = _
    rw [i47, exec_bl, hs39_pc]
    simp only [show e.base + 188#64 + 4#64 = e.base + 192#64 from by bv_omega,
      show e.base + 188#64 + 36#64 = e.base + 224#64 from by bv_omega]
  have hs36_perm : ∀ p, s36.mem.perm p = e.state.mem.perm p := by
    intro p; rw [hev35, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs35_perm]
  have hs36_lazy : ∀ p, e.state.mem.isLazyFree p = false → s36.mem.isLazyFree p = false := by
    intro p hp; rw [hev35, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ (hs35_lazy p hp))
  have hsBl3_mem : sBl3.mem = s36.mem := by
    rw [hev39, mem_setPC, mem_writeReg64, hev38, mem_advancePC, mem_writeReg64,
      hev37, mem_advancePC, mem_writeReg64, hev36, mem_advancePC, mem_writeReg64]
  have hs36_out160 : ∀ p, ¬Within sizeAddr 32 p → s36.mem.read8 p = s32.mem.read8 p := by
    intro p hp
    have h184 : spFrame + 184#64 = addr (sizeAddr + 24) := (addr_spFrame_off (by omega)).symm
    have h176 : spFrame + 176#64 = addr (sizeAddr + 16) := (addr_spFrame_off (by omega)).symm
    have h168 : spFrame + 168#64 = addr (sizeAddr + 8) := (addr_spFrame_off (by omega)).symm
    have h160 : spFrame + 160#64 = addr sizeAddr := (addr_spFrame_off (by omega)).symm
    rw [hev35, mem_advancePC, mem_setMem, h184, h176,
      read8_write64_outside_range _ (sizeAddr + 24) (by unfold Fits at hSizeFit ⊢; omega) _
        (fun hw => hp (within_of_within_sub (by omega) (by omega) hw)),
      read8_write64_outside_range _ (sizeAddr + 16) (by unfold Fits at hSizeFit ⊢; omega) _
        (fun hw => hp (within_of_within_sub (by omega) (by omega) hw)),
      hev34, mem_advancePC, mem_setMem, hs34_mem, h168, h160,
      read8_write64_outside_range _ (sizeAddr + 8) (by unfold Fits at hSizeFit ⊢; omega) _
        (fun hw => hp (within_of_within_sub (by omega) (by omega) hw)),
      read8_write64_outside_range _ sizeAddr (by unfold Fits at hSizeFit ⊢; omega) _
        (fun hw => hp (within_of_within_sub (by omega) (by omega) hw))]
  have hSizeOut_disj : ∀ p, ¬stack e p → ¬Within sizeAddr 32 p := fun p hns hw => hns (hSizeStk p hw)
  have hNodeSize_disj : ∀ p, Within nodeAddr 32 p → ¬Within sizeAddr 32 p := fun p hn hs => by
    unfold Within at hn hs; dsimp [nodeAddr, sizeAddr] at hn hs; omega
  have hLowSize_disj : ∀ off, off + 8 ≤ 96 → ∀ p, Within (spFrame.toNat + off) 8 p → ¬Within sizeAddr 32 p :=
    fun off hoff p hp hs => by unfold Within at hp hs; dsimp [sizeAddr] at hs; omega
  have hNodeDisjE1 : ∀ p, Within nodeAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hp hs; dsimp [nodeAddr] at hp; omega
  have hSizeDisjE1 : ∀ p, Within sizeAddr 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hp hs; dsimp [sizeAddr] at hp; omega
  have hOutDisjE1 : ∀ p, Within a.out 32 p → ¬Within (spFrame.toNat - 528) 528 p := fun p hp hs => by
    unfold Within at hs
    exact (hadm.stackApart p (by
      simpa [hadm.stackBytes] using
        stack_e1_to_caller e hadm.stackBytes hroom spFrame hspF ⟨hs.1, by omega⟩)).2.2 hp
  have res3 := eval_e1_call e m a hfixCopy hadm spFrame (e.base + 192#64) hspF sBl3 ⟨nodeAddr, sizeAddr, a.out⟩
    ⟨hNode8, hNodeFit, hSize8, hSizeFit, hOut8, hOutFit,
      apart32_of_disjoint _ _ hNodeFit hOutFit (fun p hn ho =>
        (hadm.stackApart p (by simpa [hadm.stackBytes] using hNodeStk p hn)).2.2 ho),
      apart32_of_disjoint _ _ hSizeFit hOutFit (fun p hs ho =>
        (hadm.stackApart p (by simpa [hadm.stackBytes] using hSizeStk p hs)).2.2 ho)⟩
    (fun p hp => Or.inl (hNodeStk p hp)) (fun p hp => Or.inl (hSizeStk p hp)) (fun _ hp => Or.inr hp)
    hNodeDisjE1 hSizeDisjE1 hOutDisjE1
    (by rw [hev39, status_setPC, status_writeReg64, hev38, status_advancePC, status_writeReg64, hev37, status_advancePC, status_writeReg64, hev36, status_advancePC, status_writeReg64, hev35, status_advancePC, status_setMem, hev34, status_advancePC, status_setMem, hev33, status_advancePC, status_writeReg64, hev32, status_advancePC, status_writeReg64, hinv.running])
    (by rw [hev39]; rfl)
    (by rw [hev39, sp_setPC, sp_writeReg64_gpr, hev38, sp_advancePC, sp_writeReg64_gpr, hev37, sp_advancePC, sp_writeReg64_gpr, hs37_sp])
    (by dsimp only [argReg]
        rw [hev39, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev38, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev37, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev36, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5])
    (by dsimp only [argReg]
        rw [hev39, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev38, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev37, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 1#5])
    (by dsimp only [argReg]
        rw [hev39, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
            hev38, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 2#5])
    (by dsimp only [argReg]; rw [hev39, readReg64_setPC, readReg64_writeReg64_gpr_same _ 30#5])
    (fun p => by rw [hsBl3_mem]; exact hs36_perm p)
    (fun p hp => by rw [hsBl3_mem]; exact hs36_lazy p hp)
    (fun p hp => by
      rw [hsBl3_mem, hs36_out160 p (hSizeOut_disj p (fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 hp))]
      exact hinv.imgPres p hp)
  have hRes3Out : HoldsBytes (fun p => res3.f.mem.read8 p) a.out (DepositTreeRoot.depositTreeRootBytes m a) := by
    have hnd : bytesAt (fun p => sBl3.mem.read8 p) nodeAddr 32 = (DepositTreeRoot.loopRun m a.tree 32).1 := by
      have hc : HoldsBytes (fun p => sBl3.mem.read8 p) nodeAddr (DepositTreeRoot.loopRun m a.tree 32).1 :=
        holdsBytes_congr hinv.nodeBytes (fun j hj => by
          rw [hsBl3_mem]
          exact hs36_out160 _ (hNodeSize_disj _ (within_sub_range (by unfold Fits at hNodeFit; exact hNodeFit) (by rw [(loopRun_sizes m a.tree 32).1] at hj; exact hj))))
      have heq := bytesAt_eq_of_holdsBytes hc
      rwa [(loopRun_sizes m a.tree 32).1] at heq
    have hsz : bytesAt (fun p => sBl3.mem.read8 p) sizeAddr 32 = DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m a.tree) := by
      have hs36_sz : HoldsBytes (fun p => s36.mem.read8 p) sizeAddr (DepositTreeRoot.u64WordBytes count64.toNat) := by
        have h34 : s35.mem = (s34.mem.write64 (addr sizeAddr) count64).write64 (addr sizeAddr + 8#64) 0#64 := by
          rw [hev34, mem_advancePC, mem_setMem, hSizeEq, show spFrame + 168#64 = addr sizeAddr + 8#64 by rw [← hSizeEq]; bv_omega]
        have h35 : s36.mem = (s35.mem.write64 (addr sizeAddr + 16#64) 0#64).write64 (addr sizeAddr + 24#64) 0#64 := by
          rw [hev35, mem_advancePC, mem_setMem,
            show spFrame + 176#64 = addr sizeAddr + 16#64 by rw [← hSizeEq]; bv_omega,
            show spFrame + 184#64 = addr sizeAddr + 24#64 by rw [← hSizeEq]; bv_omega]
        have hw := holdsBytes_u64WordBytes_of_stp s34.mem sizeAddr hSizeFit count64
        simpa [h35, h34] using hw
      rw [hcount64_toNat] at hs36_sz
      have hbl3_sz : HoldsBytes (fun p => sBl3.mem.read8 p) sizeAddr (DepositTreeRoot.u64WordBytes (DepositTreeRoot.countAt m a.tree)) :=
        holdsBytes_congr hs36_sz (fun _ _ => by rw [hsBl3_mem])
      have heq := bytesAt_eq_of_holdsBytes hbl3_sz
      rwa [DepositTreeRoot.u64WordBytes_size] at heq
    have hres := res3.res
    rw [hnd, hsz, ← DepositTreeRoot.depositTreeRoot_eq_loop m a hentCopy] at hres
    exact hres
  have hres3_low96 : ∀ off, off + 8 ≤ 96 →
      res3.f.mem.read64 (spFrame + BitVec.ofNat 64 off) = s32.mem.read64 (spFrame + BitVec.ofNat 64 off) := by
    intro off hoff
    have ha : spFrame + BitVec.ofNat 64 off = addr (spFrame.toNat + off) := (addr_spFrame_off (by omega)).symm
    rw [ha]
    apply read64_of_read8_eq res3.f.mem s32.mem (spFrame.toNat + off) (by unfold Fits; omega)
    intro p hp
    have hout : ¬Within a.out 32 p := fun ho =>
      (hadm.stackApart p (by simpa [hadm.stackBytes] using
        stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF off 8 (by omega) hp)).2.2 ho
    have he1 : ¬Within (spFrame.toNat - 528) 528 p := fun hs => by
      unfold Within at hp hs; omega
    rw [res3.unchanged p hout he1, hsBl3_mem]
    exact hs36_out160 p (hLowSize_disj off hoff p hp)
  have hres3_unch : ∀ p, ¬stack e p → ¬Within a.out 32 p → res3.f.mem.read8 p = e.state.mem.read8 p := by
    intro p hns hno
    have he1 : ¬Within (spFrame.toNat - 528) 528 p := fun hs =>
      hns (stack_e1_to_caller e hadm.stackBytes hroom spFrame hspF (by unfold Within at hs; exact ⟨hs.1, by omega⟩))
    rw [res3.unchanged p hno he1, hsBl3_mem, hs36_out160 p (hSizeOut_disj p hns)]
    exact hinv.unchanged p hns hno
  let s40 := res3.f
  have hcr_low96 : ∀ off, off + 8 ≤ 96 → s40.mem.canRead (spFrame + BitVec.ofNat 64 off) 8 = true := by
    intro off hoff
    apply canRead8_of_perm_lazy e.state.mem s40.mem _ (fun p => by rw [res3.perm, hsBl3_mem]; exact hs36_perm p)
      (fun p hp => res3.lazy p (hsBl3_mem ▸ hs36_lazy p hp))
    intro j hj
    have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
    have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
    rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
    exact (hadm.stackPerm _ (by
      simpa [hadm.stackBytes] using
        stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF (off + j) 1 (by omega)
          ⟨by rw [addr_toNat_ofNat hlt2]; omega, by rw [addr_toNat_ofNat hlt2]; omega⟩)).1
  obtain ⟨s41, hs41_def⟩ : ∃ x, x = e.prog.evalInst i48 s40 := ⟨_, rfl⟩
  obtain ⟨s42, hs42_def⟩ : ∃ x, x = e.prog.evalInst i49 s41 := ⟨_, rfl⟩
  obtain ⟨s43, hs43_def⟩ : ∃ x, x = e.prog.evalInst i50 s42 := ⟨_, rfl⟩
  obtain ⟨s44, hs44_def⟩ : ∃ x, x = e.prog.evalInst i51 s43 := ⟨_, rfl⟩
  obtain ⟨s45, hs45_def⟩ : ∃ x, x = e.prog.evalInst i52 s44 := ⟨_, rfl⟩
  obtain ⟨s46, hs46_def⟩ : ∃ x, x = e.prog.evalInst i53 s45 := ⟨_, rfl⟩
  obtain ⟨s47, hs47_def⟩ : ∃ x, x = e.prog.evalInst i54 s46 := ⟨_, rfl⟩
  obtain ⟨f, hf_def⟩ : ∃ x, x = e.prog.evalInst i55 s47 := ⟨_, rfl⟩
  have hev40 : s41 = (s40.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    rw [hs41_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i48 s40 = _; rw [i48, exec_movz_64]; rfl
  have hs41_sp : s41.sp = spFrame := by rw [hev40, sp_advancePC, sp_writeReg64_gpr, res3.sp]
  have hs41_spAl : s41.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs41_sp]; exact hspFAl)
  have hs41_mem : s41.mem = s40.mem := by rw [hev40, mem_advancePC, mem_writeReg64]
  have hev41 : s42 = (((s41.writeReg64 (.gpr 27#5) (s40.mem.read64 (spFrame + 80#64))).writeReg64
      (.gpr 28#5) (s40.mem.read64 (spFrame + 88#64)))).advancePC := by
    rw [hs42_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i49 s41 = _
    rw [i49, exec_ldp_sp_off_x64 _ _ 80#64 s41 hs41_spAl
      (by rw [hs41_sp, hs41_mem]; exact hcr_low96 80 (by omega))
      (by rw [hs41_sp, hs41_mem, show spFrame + 80#64 + 8#64 = spFrame + BitVec.ofNat 64 88 from by bv_omega]; exact hcr_low96 88 (by omega)),
      hs41_sp, hs41_mem, show spFrame + 80#64 + 8#64 = spFrame + 88#64 from by bv_omega]
  have hs42_sp : s42.sp = spFrame := by rw [hev41, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs41_sp]
  have hs42_spAl : s42.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs42_sp]; exact hspFAl)
  have hs42_mem : s42.mem = s40.mem := by rw [hev41, mem_advancePC, mem_writeReg64, mem_writeReg64, hs41_mem]
  have hev42 : s43 = (((s42.writeReg64 (.gpr 25#5) (s40.mem.read64 (spFrame + 64#64))).writeReg64
      (.gpr 26#5) (s40.mem.read64 (spFrame + 72#64)))).advancePC := by
    rw [hs43_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i50 s42 = _
    rw [i50, exec_ldp_sp_off_x64 _ _ 64#64 s42 hs42_spAl
      (by rw [hs42_sp, hs42_mem]; exact hcr_low96 64 (by omega))
      (by rw [hs42_sp, hs42_mem, show spFrame + 64#64 + 8#64 = spFrame + BitVec.ofNat 64 72 from by bv_omega]; exact hcr_low96 72 (by omega)),
      hs42_sp, hs42_mem, show spFrame + 64#64 + 8#64 = spFrame + 72#64 from by bv_omega]
  have hs43_sp : s43.sp = spFrame := by rw [hev42, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs42_sp]
  have hs43_spAl : s43.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs43_sp]; exact hspFAl)
  have hs43_mem : s43.mem = s40.mem := by rw [hev42, mem_advancePC, mem_writeReg64, mem_writeReg64, hs42_mem]
  have hev43 : s44 = (((s43.writeReg64 (.gpr 23#5) (s40.mem.read64 (spFrame + 48#64))).writeReg64
      (.gpr 24#5) (s40.mem.read64 (spFrame + 56#64)))).advancePC := by
    rw [hs44_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i51 s43 = _
    rw [i51, exec_ldp_sp_off_x64 _ _ 48#64 s43 hs43_spAl
      (by rw [hs43_sp, hs43_mem]; exact hcr_low96 48 (by omega))
      (by rw [hs43_sp, hs43_mem, show spFrame + 48#64 + 8#64 = spFrame + BitVec.ofNat 64 56 from by bv_omega]; exact hcr_low96 56 (by omega)),
      hs43_sp, hs43_mem, show spFrame + 48#64 + 8#64 = spFrame + 56#64 from by bv_omega]
  have hs44_sp : s44.sp = spFrame := by rw [hev43, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs43_sp]
  have hs44_spAl : s44.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs44_sp]; exact hspFAl)
  have hs44_mem : s44.mem = s40.mem := by rw [hev43, mem_advancePC, mem_writeReg64, mem_writeReg64, hs43_mem]
  have hev44 : s45 = (((s44.writeReg64 (.gpr 21#5) (s40.mem.read64 (spFrame + 32#64))).writeReg64
      (.gpr 22#5) (s40.mem.read64 (spFrame + 40#64)))).advancePC := by
    rw [hs45_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i52 s44 = _
    rw [i52, exec_ldp_sp_off_x64 _ _ 32#64 s44 hs44_spAl
      (by rw [hs44_sp, hs44_mem]; exact hcr_low96 32 (by omega))
      (by rw [hs44_sp, hs44_mem, show spFrame + 32#64 + 8#64 = spFrame + BitVec.ofNat 64 40 from by bv_omega]; exact hcr_low96 40 (by omega)),
      hs44_sp, hs44_mem, show spFrame + 32#64 + 8#64 = spFrame + 40#64 from by bv_omega]
  have hs45_sp : s45.sp = spFrame := by rw [hev44, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs44_sp]
  have hs45_spAl : s45.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs45_sp]; exact hspFAl)
  have hs45_mem : s45.mem = s40.mem := by rw [hev44, mem_advancePC, mem_writeReg64, mem_writeReg64, hs44_mem]
  have hev45 : s46 = (((s45.writeReg64 (.gpr 19#5) (s40.mem.read64 (spFrame + 16#64))).writeReg64
      (.gpr 20#5) (s40.mem.read64 (spFrame + 24#64)))).advancePC := by
    rw [hs46_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i53 s45 = _
    rw [i53, exec_ldp_sp_off_x64 _ _ 16#64 s45 hs45_spAl
      (by rw [hs45_sp, hs45_mem]; exact hcr_low96 16 (by omega))
      (by rw [hs45_sp, hs45_mem, show spFrame + 16#64 + 8#64 = spFrame + BitVec.ofNat 64 24 from by bv_omega]; exact hcr_low96 24 (by omega)),
      hs45_sp, hs45_mem, show spFrame + 16#64 + 8#64 = spFrame + 24#64 from by bv_omega]
  have hs46_sp : s46.sp = spFrame := by rw [hev45, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, hs45_sp]
  have hs46_spAl : s46.spAligned = true := E1Inner.spAligned_of_mod16 (by rw [hs46_sp]; exact hspFAl)
  have hs46_mem : s46.mem = s40.mem := by rw [hev45, mem_advancePC, mem_writeReg64, mem_writeReg64, hs45_mem]
  have hev46 : s47 = ((((s46.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5) (s40.mem.read64 spFrame)).writeReg64
      (.gpr 30#5) (s40.mem.read64 (spFrame + 8#64)))).advancePC := by
    rw [hs47_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i54 s46 = _
    rw [i54, exec_ldp_sp_post_x64 _ _ 192#64 s46 hs46_spAl
      (by rw [hs46_sp, hs46_mem]; simpa using hcr_low96 0 (by omega))
      (by rw [hs46_sp, hs46_mem]; exact hcr_low96 8 (by omega)),
      hs46_sp, hs46_mem, hspAdd]
  have hev47 : f = s47.setPC (s47.readReg64 (.gpr 30#5)) := by
    rw [hf_def]; change Arm64.execInstWithSvc Arm64.noSyscalls i55 s47 = _; rw [i55, exec_ret_30]
  have hf_mem : f.mem = s40.mem := by rw [hev47, mem_setPC, hev46, mem_advancePC, mem_writeReg64, mem_writeReg64, mem_writeReg64, hs46_mem]
  have hf_run : f.status = .Running := by
    rw [hev47, status_setPC, hev46, status_advancePC, status_writeReg64, status_writeReg64, status_writeReg64,
      hev45, status_advancePC, status_writeReg64, status_writeReg64,
      hev44, status_advancePC, status_writeReg64, status_writeReg64,
      hev43, status_advancePC, status_writeReg64, status_writeReg64,
      hev42, status_advancePC, status_writeReg64, status_writeReg64,
      hev41, status_advancePC, status_writeReg64, status_writeReg64,
      hev40, status_advancePC, status_writeReg64, res3.running]
  have hs47_x30 : s47.readReg64 (.gpr 30#5) = retAddr := by
    rw [hev46, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 30#5]
    have h0 := hres3_low96 8 (by omega)
    rw [show spFrame + BitVec.ofNat 64 8 = spFrame + 8#64 from rfl] at h0
    exact h0.trans hinv.savedX30
  have hsX29 : s32.mem.read64 spFrame = e.state.readReg64 (.gpr 29#5) := hinv.savedX29
  have hsX28 : s32.mem.read64 (spFrame + 88#64) = e.state.readReg64 (.gpr 28#5) := hinv.savedX28
  have hsX27 : s32.mem.read64 (spFrame + 80#64) = e.state.readReg64 (.gpr 27#5) := hinv.savedX27
  have hsX26 : s32.mem.read64 (spFrame + 72#64) = e.state.readReg64 (.gpr 26#5) := hinv.savedX26
  have hsX25 : s32.mem.read64 (spFrame + 64#64) = e.state.readReg64 (.gpr 25#5) := hinv.savedX25
  have hsX24 : s32.mem.read64 (spFrame + 56#64) = e.state.readReg64 (.gpr 24#5) := hinv.savedX24
  have hsX23 : s32.mem.read64 (spFrame + 48#64) = e.state.readReg64 (.gpr 23#5) := hinv.savedX23
  have hsX22 : s32.mem.read64 (spFrame + 40#64) = e.state.readReg64 (.gpr 22#5) := hinv.savedX22
  have hsX21 : s32.mem.read64 (spFrame + 32#64) = e.state.readReg64 (.gpr 21#5) := hinv.savedX21
  have hsX20 : s32.mem.read64 (spFrame + 24#64) = e.state.readReg64 (.gpr 20#5) := hinv.savedX20
  have hsX19 : s32.mem.read64 (spFrame + 16#64) = e.state.readReg64 (.gpr 19#5) := hinv.savedX19
  have hsX18 : s32.readReg64 (.gpr 18#5) = e.state.readReg64 (.gpr 18#5) := hinv.x18
  have hf_ret : Returned e f := by
    refine ⟨by rw [hev47, hs47_x30]; exact hretAddr,
      by rw [hev47, sp_setPC, hev46, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, sp_writeReg64_sp],
      ?_, ?_⟩
    · intro k hk1 hk2
      rw [hev47, readReg64_setPC]
      dsimp only [argReg]
      have hne30 : BitVec.ofNat 5 k ≠ 30#5 := fun h => by have := congrArg BitVec.toNat h; simp at this; omega
      rw [hev46, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ hne30]
      rcases (by omega : k = 29 ∨ k = 28 ∨ k = 27 ∨ k = 26 ∨ k = 25 ∨ k = 24 ∨ k = 23 ∨ k = 22 ∨ k = 21 ∨ k = 20 ∨ k = 19) with
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [readReg64_writeReg64_gpr_same _ 29#5]; simpa using (hres3_low96 0 (by omega)).trans (by simpa using hsX29)
      all_goals rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_sp, hev45, readReg64_advancePC]
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev42, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev41, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 28#5]; simpa using (hres3_low96 88 (by omega)).trans hsX28
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev42, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev41, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_same _ 27#5]; simpa using (hres3_low96 80 (by omega)).trans hsX27
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev42, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 26#5]; simpa using (hres3_low96 72 (by omega)).trans hsX26
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev42, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_same _ 25#5]; simpa using (hres3_low96 64 (by omega)).trans hsX25
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 24#5]; simpa using (hres3_low96 56 (by omega)).trans hsX24
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev43, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_same _ 23#5]; simpa using (hres3_low96 48 (by omega)).trans hsX23
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 22#5]; simpa using (hres3_low96 40 (by omega)).trans hsX22
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hev44, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_same _ 21#5]; simpa using (hres3_low96 32 (by omega)).trans hsX21
      · rw [readReg64_writeReg64_gpr_same _ 20#5]; simpa using (hres3_low96 24 (by omega)).trans hsX20
      · rw [readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), readReg64_writeReg64_gpr_same _ 19#5]; simpa using (hres3_low96 16 (by omega)).trans hsX19
    · have h3_18 : res3.f.readReg64 (.gpr 18#5) = sBl3.readReg64 (.gpr 18#5) := res3.x18
      dsimp only [argReg]
      rw [hev47, readReg64_setPC, hev46, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_sp, hev45, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev44, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev43, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev42, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev41, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev40, readReg64_advancePC,
        readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        h3_18,
        hev39, readReg64_setPC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev38, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev37, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev36, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev35, readReg64_advancePC, readReg64_setMem, hev34, readReg64_advancePC, readReg64_setMem,
        hev33, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
        hev32, readReg64_advancePC, readReg64_writeReg64_gpr_diff _ _ _ _ (by decide), hsX18]
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    dsimp only [argReg]
    rw [hev47, readReg64_setPC, hev46, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp, hev45, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev44, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev43, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev42, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev41, readReg64_advancePC,
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      readReg64_writeReg64_gpr_diff _ _ _ _ (by decide),
      hev40, readReg64_advancePC, readReg64_writeReg64_gpr_same _ 0#5]
  have hImg40 : ∀ p, image e p → s40.mem.read8 p = e.state.mem.read8 p := fun p hp =>
    hres3_unch p (fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 hp)
      (fun ho => hadm.dataApart p ho hp)
  have hPerm40 : ∀ p, s40.mem.perm p = e.state.mem.perm p := fun p => by
    rw [res3.perm, hsBl3_mem]; exact hs36_perm p
  have hLazy40 : ∀ p, e.state.mem.isLazyFree p = false → s40.mem.isLazyFree p = false := fun p hp =>
    res3.lazy p (hsBl3_mem ▸ hs36_lazy p hp)
  have hs40_run : s40.status = .Running := res3.running
  have hs40_pc : s40.pc = e.base + 192#64 := res3.pc
  have hs41_run : s41.status = .Running := by rw [hev40]; exact hs40_run
  have hs42_run : s42.status = .Running := by rw [hev41]; exact hs41_run
  have hs43_run : s43.status = .Running := by rw [hev42]; exact hs42_run
  have hs44_run : s44.status = .Running := by rw [hev43]; exact hs43_run
  have hs45_run : s45.status = .Running := by rw [hev44]; exact hs44_run
  have hs46_run : s46.status = .Running := by rw [hev45]; exact hs45_run
  have hs47_run : s47.status = .Running := by rw [hev46]; exact hs46_run
  have hw47 : DWalk e.prog e.mkEvent 0 s47 f [e.mkEvent i55 s47] := by
    rw [hf_def]
    exact .last hs47_run
      (hf s47 55 i55 dec55 (by rw [hev46, hev45, hev44, hev43, hev42, hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hev46, hev45, hev44, hev43, hev42, hev41, hev40]; exact hImg40)
        (by rw [hev46, hev45, hev44, hev43, hev42, hev41, hev40]; exact hPerm40)
        (by rw [hev46, hev45, hev44, hev43, hev42, hev41, hev40]; exact hLazy40))
      rfl (by rw [← hf_def]; exact hf_run)
  have hw46 : DWalk e.prog e.mkEvent 0 s46 f (e.mkEvent i54 s46 :: _) :=
    dwalk_flat_step' e i54 s46 f _ hs46_run
      (hf s46 54 i54 dec54 (by rw [hev45, hev44, hev43, hev42, hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hs46_mem]; exact hImg40) (by rw [hs46_mem]; exact hPerm40) (by rw [hs46_mem]; exact hLazy40))
      rfl rfl (by rw [← hs47_def]; exact hw47)
  have hw45 : DWalk e.prog e.mkEvent 0 s45 f (e.mkEvent i53 s45 :: _) :=
    dwalk_flat_step' e i53 s45 f _ hs45_run
      (hf s45 53 i53 dec53 (by rw [hev44, hev43, hev42, hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hs45_mem]; exact hImg40) (by rw [hs45_mem]; exact hPerm40) (by rw [hs45_mem]; exact hLazy40))
      rfl rfl (by rw [← hs46_def]; exact hw46)
  have hw44 : DWalk e.prog e.mkEvent 0 s44 f (e.mkEvent i52 s44 :: _) :=
    dwalk_flat_step' e i52 s44 f _ hs44_run
      (hf s44 52 i52 dec52 (by rw [hev43, hev42, hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hs44_mem]; exact hImg40) (by rw [hs44_mem]; exact hPerm40) (by rw [hs44_mem]; exact hLazy40))
      rfl rfl (by rw [← hs45_def]; exact hw45)
  have hw43 : DWalk e.prog e.mkEvent 0 s43 f (e.mkEvent i51 s43 :: _) :=
    dwalk_flat_step' e i51 s43 f _ hs43_run
      (hf s43 51 i51 dec51 (by rw [hev42, hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hs43_mem]; exact hImg40) (by rw [hs43_mem]; exact hPerm40) (by rw [hs43_mem]; exact hLazy40))
      rfl rfl (by rw [← hs44_def]; exact hw44)
  have hw42 : DWalk e.prog e.mkEvent 0 s42 f (e.mkEvent i50 s42 :: _) :=
    dwalk_flat_step' e i50 s42 f _ hs42_run
      (hf s42 50 i50 dec50 (by rw [hev41, hev40]; simp only [pc_advancePC, pc_writeReg64]; rw [hs40_pc]; bv_omega)
        (by rw [hs42_mem]; exact hImg40) (by rw [hs42_mem]; exact hPerm40) (by rw [hs42_mem]; exact hLazy40))
      rfl rfl (by rw [← hs43_def]; exact hw43)
  have hw41 : DWalk e.prog e.mkEvent 0 s41 f (e.mkEvent i49 s41 :: _) :=
    dwalk_flat_step' e i49 s41 f _ hs41_run
      (hf s41 49 i49 dec49 (by rw [hev40, pc_advancePC, pc_writeReg64, hs40_pc]; bv_omega)
        (by rw [hs41_mem]; exact hImg40) (by rw [hs41_mem]; exact hPerm40) (by rw [hs41_mem]; exact hLazy40))
      rfl rfl (by rw [← hs42_def]; exact hw42)
  have hw40 : DWalk e.prog e.mkEvent 0 s40 f (e.mkEvent i48 s40 :: _) :=
    dwalk_flat_step' e i48 s40 f _ res3.running
      (hf s40 48 i48 dec48 res3.pc hImg40 hPerm40 hLazy40)
      rfl rfl (by rw [← hs41_def]; exact hw41)
  have hImg36 : ∀ p, image e p → s36.mem.read8 p = e.state.mem.read8 p := fun p hp => by
    rw [hs36_out160 p (hSizeOut_disj p (fun hs => (hadm.stackApart p (by simpa [hadm.stackBytes] using hs)).1 hp))]
    exact hinv.imgPres p hp
  have hwBl3 : DWalk e.prog e.mkEvent 0 s39 f (e.mkEvent i47 s39 :: (res3.evs ++ [e.mkEvent i48 s40, e.mkEvent i49 s41, e.mkEvent i50 s42, e.mkEvent i51 s43, e.mkEvent i52 s44, e.mkEvent i53 s45, e.mkEvent i54 s46, e.mkEvent i55 s47])) := by
    refine .step (by rw [hev38, hev37, hev36, hev35, hev34, hev33, hev32]; exact hinv.running)
      (hf s39 47 i47 dec47 hs39_pc
        (fun p hp => by rw [hev38, hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hImg36 p hp)
        (fun p => by rw [hev38, hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hs36_perm p)
        (fun p hp => by rw [hev38, hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hs36_lazy p hp))
      (by decide) ?_
    rw [depthAfter_call 0 rfl, ← hsBl3_def,
      show e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls from hprog, hmk]
    exact dwalk_compose_call (k := 1) (by omega) res3.walk (by rw [← hmk, ← hprog]; exact hw40)
  have hw38 : DWalk e.prog e.mkEvent 0 s38 f (e.mkEvent i46 s38 :: _) :=
    dwalk_flat_step' e i46 s38 f _ (by rw [hev37, hev36, hev35, hev34, hev33, hev32]; exact hinv.running)
      (hf s38 46 i46 dec46 (by rw [hev37, hev36, hev35, hev34, hev33, hev32]; simp only [pc_advancePC, pc_writeReg64, pc_setMem]; rw [hpc0]; bv_omega)
        (fun p hp => by rw [hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hImg36 p hp)
        (fun p => by rw [hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hs36_perm p)
        (fun p hp => by rw [hev37, hev36, mem_advancePC, mem_writeReg64, mem_advancePC, mem_writeReg64]; exact hs36_lazy p hp))
      rfl rfl (by rw [← hs39_def]; exact hwBl3)
  have hw37 : DWalk e.prog e.mkEvent 0 s37 f (e.mkEvent i45 s37 :: _) :=
    dwalk_flat_step' e i45 s37 f _ (by rw [hev36, hev35, hev34, hev33, hev32]; exact hinv.running)
      (hf s37 45 i45 dec45 (by rw [hev36, hev35, hev34, hev33, hev32]; simp only [pc_advancePC, pc_writeReg64, pc_setMem, hpc0]; bv_omega)
        (fun p hp => by rw [hev36, mem_advancePC, mem_writeReg64]; exact hImg36 p hp)
        (fun p => by rw [hev36, mem_advancePC, mem_writeReg64]; exact hs36_perm p)
        (fun p hp => by rw [hev36, mem_advancePC, mem_writeReg64]; exact hs36_lazy p hp))
      rfl rfl (by rw [← hs38_def]; exact hw38)
  have hw36 : DWalk e.prog e.mkEvent 0 s36 f (e.mkEvent i44 s36 :: _) :=
    dwalk_flat_step' e i44 s36 f _ (by rw [hev35, hev34, hev33, hev32]; exact hinv.running)
      (hf s36 44 i44 dec44 (by rw [hev35, hev34, hev33, hev32]; simp only [pc_advancePC, pc_writeReg64, pc_setMem, hpc0]; bv_omega)
        hImg36 hs36_perm hs36_lazy)
      rfl rfl (by rw [← hs37_def]; exact hw37)
  have hw35 : DWalk e.prog e.mkEvent 0 s35 f (e.mkEvent i43 s35 :: _) :=
    dwalk_flat_step' e i43 s35 f _ (by rw [hev34, hev33, hev32]; exact hinv.running)
      (hf s35 43 i43 dec43 (by rw [hev34, hev33, hev32]; simp only [pc_advancePC, pc_writeReg64, pc_setMem, hpc0]; bv_omega)
        (fun p hp => by
          rw [hev34, mem_advancePC, mem_setMem, hs34_mem,
            write64_spFrame_read8_outside _ spFrame 168 (by omega) hspF_lt _ (fun hw => (hadm.stackApart p (by simpa [hadm.stackBytes] using stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 0 192 (by omega) (by simpa using hw))).1 hp),
            write64_spFrame_read8_outside _ spFrame 160 (by omega) hspF_lt _ (fun hw => (hadm.stackApart p (by simpa [hadm.stackBytes] using stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF 0 192 (by omega) (by simpa using hw))).1 hp)]
          exact hinv.imgPres p hp)
        hs35_perm hs35_lazy)
      rfl rfl (by rw [← hs36_def]; exact hw36)
  have hw34 : DWalk e.prog e.mkEvent 0 s34 f (e.mkEvent i42 s34 :: _) :=
    dwalk_flat_step' e i42 s34 f _ (by rw [hev33, hev32]; exact hinv.running)
      (hf s34 42 i42 dec42 (by rw [hev33, pc_advancePC, pc_writeReg64, hev32, pc_advancePC, pc_writeReg64, hpc0]; bv_omega)
        (by rw [hs34_mem]; exact hinv.imgPres) (by rw [hs34_mem]; exact hinv.perm) (by rw [hs34_mem]; exact hinv.lazy))
      rfl rfl (by rw [← hs35_def]; exact hw35)
  have hw33 : DWalk e.prog e.mkEvent 0 s33 f (e.mkEvent i41 s33 :: _) :=
    dwalk_flat_step' e i41 s33 f _ (by rw [hev32]; exact hinv.running)
      (hf s33 41 i41 dec41 (by rw [hev32, pc_advancePC, pc_writeReg64, hpc0]; bv_omega)
        (by rw [hev32, mem_advancePC, mem_writeReg64]; exact hinv.imgPres)
        (by rw [hev32, mem_advancePC, mem_writeReg64]; exact hinv.perm)
        (by rw [hev32, mem_advancePC, mem_writeReg64]; exact hinv.lazy))
      rfl rfl (by rw [← hs34_def]; exact hw34)
  have hw32 : DWalk e.prog e.mkEvent 0 s32 f (e.mkEvent i40 s32 :: _) :=
    dwalk_flat_step' e i40 s32 f _ hinv.running
      (hf s32 40 i40 dec40 hpc0 hinv.imgPres hinv.perm hinv.lazy)
      rfl rfl (by rw [← hs33_def]; exact hw33)
  let evsAll := epiloguePreEvs e spFrame a ++ res3.evs ++ epiloguePostEvs e spFrame e.state.sp
  have hEvEq : [e.mkEvent i40 s32, e.mkEvent i41 s33, e.mkEvent i42 s34, e.mkEvent i43 s35,
      e.mkEvent i44 s36, e.mkEvent i45 s37, e.mkEvent i46 s38, e.mkEvent i47 s39] ++
      (res3.evs ++ [e.mkEvent i48 s40, e.mkEvent i49 s41, e.mkEvent i50 s42, e.mkEvent i51 s43,
        e.mkEvent i52 s44, e.mkEvent i53 s45, e.mkEvent i54 s46, e.mkEvent i55 s47]) =
      evsAll := by
    have hsp33 : s33.sp = spFrame := by rw [hev32, sp_advancePC, sp_writeReg64_gpr, hinv.sp]
    have hsp34 : s34.sp = spFrame := by rw [hev33, sp_advancePC, sp_writeReg64_gpr, hsp33]
    have hsp35 : s35.sp = spFrame := by rw [hev34, sp_advancePC, sp_setMem, hsp34]
    have hsp38 : s38.sp = spFrame := by rw [hev37, sp_advancePC, sp_writeReg64_gpr, hs37_sp]
    have hsp39 : s39.sp = spFrame := by rw [hev38, sp_advancePC, sp_writeReg64_gpr, hsp38]
    have hpc33 : s33.pc = e.base + 164#64 := by rw [hev32, pc_advancePC, pc_writeReg64, hpc0, BitVec.add_assoc]; rfl
    have hpc34 : s34.pc = e.base + 168#64 := by rw [hev33, pc_advancePC, pc_writeReg64, hpc33, BitVec.add_assoc]; rfl
    have hpc35 : s35.pc = e.base + 172#64 := by rw [hev34, pc_advancePC, pc_setMem, hpc34, BitVec.add_assoc]; rfl
    have hpc36 : s36.pc = e.base + 176#64 := by rw [hev35, pc_advancePC, pc_setMem, hpc35, BitVec.add_assoc]; rfl
    have hpc37 : s37.pc = e.base + 180#64 := by rw [hev36, pc_advancePC, pc_writeReg64, hpc36, BitVec.add_assoc]; rfl
    have hpc38 : s38.pc = e.base + 184#64 := by rw [hev37, pc_advancePC, pc_writeReg64, hpc37, BitVec.add_assoc]; rfl
    have hpc41 : s41.pc = e.base + 196#64 := by rw [hev40, pc_advancePC, pc_writeReg64, hs40_pc, BitVec.add_assoc]; rfl
    have hpc42 : s42.pc = e.base + 200#64 := by rw [hev41, pc_advancePC, pc_writeReg64, pc_writeReg64, hpc41, BitVec.add_assoc]; rfl
    have hpc43 : s43.pc = e.base + 204#64 := by rw [hev42, pc_advancePC, pc_writeReg64, pc_writeReg64, hpc42, BitVec.add_assoc]; rfl
    have hpc44 : s44.pc = e.base + 208#64 := by rw [hev43, pc_advancePC, pc_writeReg64, pc_writeReg64, hpc43, BitVec.add_assoc]; rfl
    have hpc45 : s45.pc = e.base + 212#64 := by rw [hev44, pc_advancePC, pc_writeReg64, pc_writeReg64, hpc44, BitVec.add_assoc]; rfl
    have hpc46 : s46.pc = e.base + 216#64 := by rw [hev45, pc_advancePC, pc_writeReg64, pc_writeReg64, hpc45, BitVec.add_assoc]; rfl
    have hpc47 : s47.pc = e.base + 220#64 := by rw [hev46, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, hpc46, BitVec.add_assoc]; rfl
    have hs40_sp : s40.sp = spFrame := res3.sp
    have hsp47 : s47.sp = e.state.sp := by
      rw [hev46, sp_advancePC, sp_writeReg64_gpr, sp_writeReg64_gpr, sp_writeReg64_sp]
    have hread_sp (st : Arm64.State) : st.readReg64 Reg.sp = st.sp := rfl
    have he32 : e.mkEvent i40 s32 = { pc := e.base + 160#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i40, hpc0, hinv.sp]
    have he33 : e.mkEvent i41 s33 = { pc := e.base + 164#64, low := spFrame, accesses := [⟨false, addr a.tree, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i41, hpc33, hsp33, hs33_x19, BitVec.add_zero]
    have he34 : e.mkEvent i42 s34 = { pc := e.base + 168#64, low := spFrame, accesses := [⟨true, spFrame + 160#64, 8⟩, ⟨true, spFrame + 168#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i42, hpc34, hsp34, hs34_x9, BitVec.add_zero]
      rw [show spFrame + 160#64 + 8#64 = spFrame + 168#64 from by rw [BitVec.add_assoc]; rfl]
    have he35 : e.mkEvent i43 s35 = { pc := e.base + 172#64, low := spFrame, accesses := [⟨true, spFrame + 176#64, 8⟩, ⟨true, spFrame + 184#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, i43, hpc35, hsp35, hs35_x9]
      rw [show spFrame + 160#64 + 16#64 = spFrame + 176#64 from by rw [BitVec.add_assoc]; rfl, show spFrame + 176#64 + 8#64 = spFrame + 184#64 from by rw [BitVec.add_assoc]; rfl]
    have he36 : e.mkEvent i44 s36 = { pc := e.base + 176#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i44, hpc36, hs36_sp]
    have he37 : e.mkEvent i45 s37 = { pc := e.base + 180#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i45, hpc37, hs37_sp]
    have he38 : e.mkEvent i46 s38 = { pc := e.base + 184#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i46, hpc38, hsp38]
    have he39 : e.mkEvent i47 s39 = { pc := e.base + 188#64, low := spFrame, accesses := [], target := some (e.base + 224#64) } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i47, hs39_pc, hsp39]
      rw [show e.base + 188#64 + 36#64 = e.base + 224#64 from by rw [BitVec.add_assoc]; rfl]
    have he40 : e.mkEvent i48 s40 = { pc := e.base + 192#64, low := spFrame, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i48, hs40_pc, hs40_sp]
    have he41 : e.mkEvent i49 s41 = { pc := e.base + 196#64, low := spFrame, accesses := [⟨false, spFrame + 80#64, 8⟩, ⟨false, spFrame + 88#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i49, hpc41, hs41_sp, Bool.false_eq_true, ↓reduceIte]
      rw [show spFrame + 80#64 + 8#64 = spFrame + 88#64 from by rw [BitVec.add_assoc]; rfl]
    have he42 : e.mkEvent i50 s42 = { pc := e.base + 200#64, low := spFrame, accesses := [⟨false, spFrame + 64#64, 8⟩, ⟨false, spFrame + 72#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i50, hpc42, hs42_sp, Bool.false_eq_true, ↓reduceIte]
      rw [show spFrame + 64#64 + 8#64 = spFrame + 72#64 from by rw [BitVec.add_assoc]; rfl]
    have he43 : e.mkEvent i51 s43 = { pc := e.base + 204#64, low := spFrame, accesses := [⟨false, spFrame + 48#64, 8⟩, ⟨false, spFrame + 56#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i51, hpc43, hs43_sp, Bool.false_eq_true, ↓reduceIte]
      rw [show spFrame + 48#64 + 8#64 = spFrame + 56#64 from by rw [BitVec.add_assoc]; rfl]
    have he44 : e.mkEvent i52 s44 = { pc := e.base + 208#64, low := spFrame, accesses := [⟨false, spFrame + 32#64, 8⟩, ⟨false, spFrame + 40#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i52, hpc44, hs44_sp, Bool.false_eq_true, ↓reduceIte]
      rw [show spFrame + 32#64 + 8#64 = spFrame + 40#64 from by rw [BitVec.add_assoc]; rfl]
    have he45 : e.mkEvent i53 s45 = { pc := e.base + 212#64, low := spFrame, accesses := [⟨false, spFrame + 16#64, 8⟩, ⟨false, spFrame + 24#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i53, hpc45, hs45_sp, Bool.false_eq_true, ↓reduceIte]
      rw [show spFrame + 16#64 + 8#64 = spFrame + 24#64 from by rw [BitVec.add_assoc]; rfl]
    have he46 : e.mkEvent i54 s46 = { pc := e.base + 216#64, low := spFrame, accesses := [⟨false, spFrame, 8⟩, ⟨false, spFrame + 8#64, 8⟩], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hread_sp, i54, hpc46, hs46_sp, Bool.false_eq_true, ↓reduceIte]
    have he47 : e.mkEvent i55 s47 = { pc := e.base + 220#64, low := e.state.sp, accesses := [], target := none } := by
      rw [hmk]; simp only [mkEvent, E1Inner.mkEvent, dataAccesses, i55, hpc47, hsp47]
    rw [he32, he33, he34, he35, he36, he37, he38, he39, he40, he41, he42, he43, he44, he45, he46, he47]
    dsimp only [evsAll, epiloguePreEvs, epiloguePostEvs]
    simp only [List.append_assoc]
  have hwAll : DWalk e.prog e.mkEvent 0 s32 f evsAll := by
    have hw32' : DWalk e.prog e.mkEvent 0 s32 f
        ([e.mkEvent i40 s32, e.mkEvent i41 s33, e.mkEvent i42 s34, e.mkEvent i43 s35,
          e.mkEvent i44 s36, e.mkEvent i45 s37, e.mkEvent i46 s38, e.mkEvent i47 s39] ++
          (res3.evs ++ [e.mkEvent i48 s40, e.mkEvent i49 s41, e.mkEvent i50 s42, e.mkEvent i51 s43,
            e.mkEvent i52 s44, e.mkEvent i53 s45, e.mkEvent i54 s46, e.mkEvent i55 s47])) := by
      simpa only [List.cons_append, List.nil_append] using hw32
    rw [hEvEq] at hw32'
    exact hw32'
  have hstkOff : ∀ off j, off + 8 ≤ 192 → j < 8 → stack e (spFrame + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    intro off j hoff hj
    have hlt1 : spFrame.toNat + off < 2 ^ 64 := by omega
    have hlt2 : spFrame.toNat + off + j < 2 ^ 64 := by omega
    rw [← addr_spFrame_off hlt1, addr_add_nat (spFrame.toNat + off) j hlt2]
    have hwi : Within (spFrame.toNat + (off + j)) 1 (addr (spFrame.toNat + off + j)) := by
      unfold Within
      rw [addr_toNat_ofNat (by omega)]
      omega
    exact stack_of_spFrame_within e hadm.stackBytes hroom spFrame hspF (off + j) 1 (by omega) hwi
  have hWrPre : ∀ p ∈ dataBytes e true (epiloguePreEvs e spFrame a), False := by
    intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, epiloguePreEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hw⟩, hp_mem⟩, hnotStk, _⟩
    rw [DataAccess.addresses, List.mem_map] at hp_mem
    rcases hp_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hwt : acc.write = true := by simpa using hw
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp at hacc
    · simp only [List.mem_singleton] at hacc; subst hacc; dsimp only at hwt; cases hwt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact absurd (hstkOff 160 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 168 j (by omega) hj) hnotStk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl
      · exact absurd (hstkOff 176 j (by omega) hj) hnotStk
      · exact absurd (hstkOff 184 j (by omega) hj) hnotStk
    · simp at hacc
    · simp at hacc
    · simp at hacc
    · simp at hacc
  have hWrPost : ∀ p ∈ dataBytes e true (epiloguePostEvs e spFrame e.state.sp), False := by
    intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, epiloguePostEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hw⟩, _⟩, _, _⟩
    have hwt : acc.write = true := by simpa using hw
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp at hacc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwt; cases hwt)
    · simp at hacc
  have hRdPre : ∀ p ∈ dataBytes e false (epiloguePreEvs e spFrame a), Within a.tree 1032 p := by
    intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, epiloguePreEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, hw⟩, hp_mem⟩, _, _⟩
    rw [DataAccess.addresses, List.mem_map] at hp_mem
    rcases hp_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    have hwf : acc.write = false := by simpa using hw
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp at hacc
    · simp only [List.mem_singleton] at hacc; subst hacc
      dsimp only at hj ⊢
      rw [addr_add_nat a.tree j (by unfold Fits at hTreeFit; omega)]
      unfold Within
      rw [addr_toNat_ofNat (by unfold Fits at hTreeFit; omega)]
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> (dsimp only at hwf; cases hwf)
    · simp at hacc
    · simp at hacc
    · simp at hacc
    · simp at hacc
  have hRdPost : ∀ p ∈ dataBytes e false (epiloguePostEvs e spFrame e.state.sp), False := by
    intro p hp
    simp only [dataBytes, List.mem_filter, List.mem_flatMap, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, epiloguePostEvs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨⟨acc, ⟨⟨ev, hev, hacc⟩, _⟩, hp_mem⟩, hnotStk, _⟩
    rw [DataAccess.addresses, List.mem_map] at hp_mem
    rcases hp_mem with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp at hacc
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (hstkOff 80 j (by omega) hj) hnotStk; exact absurd (hstkOff 88 j (by omega) hj) hnotStk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (hstkOff 64 j (by omega) hj) hnotStk; exact absurd (hstkOff 72 j (by omega) hj) hnotStk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (hstkOff 48 j (by omega) hj) hnotStk; exact absurd (hstkOff 56 j (by omega) hj) hnotStk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (hstkOff 32 j (by omega) hj) hnotStk; exact absurd (hstkOff 40 j (by omega) hj) hnotStk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (hstkOff 16 j (by omega) hj) hnotStk; exact absurd (hstkOff 24 j (by omega) hj) hnotStk]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc; rcases hacc with rfl | rfl <;> [exact absurd (by simpa using hstkOff 0 j (by omega) hj) hnotStk; exact absurd (hstkOff 8 j (by omega) hj) hnotStk]
    · simp at hacc
  have hWrAll : ∀ p ∈ dataBytes e true evsAll, Within a.out 32 p := by
    intro p hp
    rcases dataBytes_mem_append e true _ _ hp with hp1 | hp2
    · rcases dataBytes_mem_append e true _ _ hp1 with hpA | hpB
      · exact False.elim (hWrPre p hpA)
      · exact res3.writes p hpB
    · exact False.elim (hWrPost p hp2)
  have hRdAll : ∀ p ∈ dataBytes e false evsAll, Within a.tree 1032 p ∨ Within a.out 32 p := by
    intro p hp
    rcases dataBytes_mem_append e false _ _ hp with hp1 | hp2
    · rcases dataBytes_mem_append e false _ _ hp1 with hpA | hpB
      · exact Or.inl (hRdPre p hpA)
      · have hnsB : ¬stack e p := by
          simp only [dataBytes, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at hpB; exact hpB.2.1
        rcases res3.reads p hpB with hl | hr | ho
        · exact False.elim (hnsB (hNodeStk p hl))
        · exact False.elim (hnsB (hSizeStk p hr))
        · exact Or.inr ho
    · exact False.elim (hRdPost p hp2)
  have hTgtAll : ∀ ev ∈ evsAll, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e := by
    intro ev hev t ht
    simp only [evsAll, List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · simp only [epiloguePreEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try (simp at ht; done)
      left; exact Option.some.inj ht.symm
    · right; exact res3.targets ev h2 t ht
    · simp only [epiloguePostEvs, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at ht
  have hlow_spF : (e.state.sp - spFrame).toNat ≤ 720 := by rw [hspF]; bv_omega
  have hlow_e1 : ∀ {ev : Event}, (spFrame - ev.low).toNat ≤ 528 → (e.state.sp - ev.low).toNat ≤ 720 := by
    intro ev hev; rw [hspF] at hev
    have hsub : e.state.sp - ev.low = 192#64 + (e.state.sp - 192#64 - ev.low) := by bv_omega
    rw [hsub]
    have hlt : 192 + (e.state.sp - 192#64 - ev.low).toNat < 2 ^ 64 := by omega
    rw [bv_add_toNat (by simpa using hlt)]
    change 192 + (e.state.sp - 192#64 - ev.low).toNat ≤ 720
    omega
  have hLowAll : ∀ ev ∈ evsAll, (e.state.sp - ev.low).toNat ≤ 720 := by
    intro ev hev
    simp only [evsAll, List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · simp only [epiloguePreEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact hlow_spF
    · exact hlow_e1 (res3.lowBound ev h2)
    · simp only [epiloguePostEvs, List.mem_cons, List.not_mem_nil, or_false] at h3
      rcases h3 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals try exact hlow_spF
      rw [BitVec.sub_self]; decide
  refine ⟨f, evsAll, hwAll, ⟨res3.evs, res3.trace, rfl⟩, hf_run, hf_x0, hf_ret,
    (by rw [hf_mem]; exact hRes3Out), hWrAll, hRdAll, (by rw [hf_mem]; exact hres3_unch),
    hTgtAll, hLowAll, ?_⟩
  simp only [evsAll, List.length_append, epiloguePreEvs, epiloguePostEvs, List.length_cons, List.length_nil]
  have := res3.len; omega

/-! ## Main Equivalence, Public Trace, and Non-Vacuity Theorems -/

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) 720 (spec.readable m a) (spec.writable m a) e m) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.length ≤ stepBound m a ∧
      (∀ ev ∈ evs, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e) ∧
      ∃ evsL evsE,
        evs = prologueEvs e (e.state.sp - 192#64) a ++ evsL ++ evsE ∧
        LoopTrace e (e.state.sp - 192#64) a (DepositTreeRoot.countAt m a.tree) 0 32 evsL ∧
        EpiTrace e (e.state.sp - 192#64) e.state.sp a evsE := by
  let spFrame := e.state.sp - 192#64
  let retAddr := ret e
  obtain ⟨s7, hinv0, hwP⟩ := run_prologue e m a hent hfix hadm spFrame retAddr rfl rfl
  obtain ⟨s32, evsL, hinv32, hwL, htrL, hwrL, hrdL, htgtL, hlowL, hlenL⟩ :=
    run_loop e m a hent hfix hadm spFrame retAddr rfl 32 0 (by omega) s7 hinv0
  obtain ⟨f, evsE, hwE, htrE, _hf_run, hf_x0, hf_ret, hresF, hwrE, hrdE, hunchE, htgtE, hlowE, hlenE⟩ :=
    run_epilogue e m a hent hfix hadm spFrame retAddr rfl rfl s32 hinv32
  let evsAll := prologueEvs e spFrame a ++ evsL ++ evsE
  have hwAll : DWalk e.prog e.mkEvent 0 e.state f evsAll := by
    simpa [evsAll, List.append_assoc] using hwP (hwL hwE)
  have hProlProps := prologueEvs_props e spFrame a hadm.stackBytes hadm.stackRoom rfl hent.2.1
  have hWrAll : ∀ p ∈ dataBytes e true evsAll, Within a.out 32 p := by
    intro p hp
    rcases dataBytes_mem_append e true _ _ hp with hp1 | hp2
    · rcases dataBytes_mem_append e true _ _ hp1 with hpP | hpL
      · exact False.elim (hProlProps.1 p hpP)
      · exact False.elim (hwrL p hpL)
    · exact hwrE p hp2
  have hRdAll : ∀ p ∈ dataBytes e false evsAll, Within a.tree 1032 p ∨ Within a.out 32 p := by
    intro p hp
    rcases dataBytes_mem_append e false _ _ hp with hp1 | hp2
    · rcases dataBytes_mem_append e false _ _ hp1 with hpP | hpL
      · exact Or.inl (hProlProps.2.1 p hpP)
      · exact Or.inl (hrdL p hpL)
    · exact hrdE p hp2
  have hTgtAll : ∀ ev ∈ evsAll, ∀ t, ev.target = some t → t = e.base + 224#64 ∨ t = E1Inner.shaEntry e := by
    intro ev hev t ht
    simp only [evsAll, List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · rw [hProlProps.2.2.1 ev h1] at ht; cases ht
    · exact htgtL ev h2 t ht
    · exact htgtE ev h3 t ht
  have hLowAll : ∀ ev ∈ evsAll, (e.state.sp - ev.low).toNat ≤ 720 := by
    intro ev hev
    simp only [evsAll, List.mem_append] at hev
    rcases hev with (h1 | h2) | h3
    · exact hProlProps.2.2.2 ev h1
    · exact hlowL ev h2
    · exact hlowE ev h3
  have hlenAll : evsAll.length ≤ stepBound m a := by
    simp only [evsAll, List.length_append, prologueEvs, List.length_cons, List.length_nil, stepBound]
    omega
  have hGuar : spec.Guarantees .arm64 stepBound (stack e) m a (project e f evsAll) := by
    refine ⟨?_, fun p hp => Or.inl (hWrAll p hp), fun p hp => by rcases hRdAll p hp with h | h; exact Or.inl h; exact Or.inr (Or.inl h), ?_,
      fun h _ _ => absurd (by simp [project, hf_x0]) h,
      fun h => absurd (by simp [project, hf_x0]) h,
      ?_, ?_, hlenAll, rfl⟩
    · refine ⟨by simp [project, hf_x0]; rfl, hresF⟩
    · intro p hnw _hnr hns
      exact (hunchE p hns hnw).trans (hadm.memory p)
    · intro c hc
      simp only [project, calls, List.mem_filterMap] at hc
      rcases hc with ⟨ev, hev, htarget⟩
      rcases Option.map_eq_some_iff.mp htarget with ⟨t, ht, rfl⟩
      rcases hTgtAll ev hev t ht with rfl | rfl
      · rw [hfix.2.2.2.2.1]; simp [DepositTreeRoot.spec]
      · rw [hfix.2.2.2.2.2.1]; simp [DepositTreeRoot.spec]
    · dsimp only [project]
      apply stackUse_le_of_all
      intro ev hev
      exact hLowAll ev hev
  exact ⟨evsAll, f, hwAll, hGuar, hf_ret, hlenAll, hTgtAll, evsL, evsE, rfl, htrL, htrE⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _hlen, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub hnonsec hex1 hex2
  obtain ⟨evs1, f1', hw1, _, _, _, htgt1, evsL1, evsE1, hevs1, htrL1, htrE1⟩ :=
    eval_fn e1 m1 a hent1 hfix1 hadm1
  obtain ⟨evs2, f2', hw2, _, _, _, _htgt2, evsL2, evsE2, hevs2, htrL2, htrE2⟩ :=
    eval_fn e2 m2 a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', hp1⟩
  rcases hex2 with ⟨evs2', hw2', hp2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rcases hpub with ⟨hbase, htext, _, hsb, _, hsp, _harg⟩
  have hcountEq : DepositTreeRoot.countAt m1 a.tree = DepositTreeRoot.countAt m2 a.tree :=
    countAt_congr
      (fun p hp => hnonsec p (within_of_within_sub (by omega) (by omega) hp) (fun hs => False.elim hs))
      (by have := hent1.2.1; unfold Fits at this ⊢; omega)
  have hspF : e1.state.sp - 192#64 = e2.state.sp - 192#64 := by rw [hsp]
  have hprolEq : prologueEvs e1 (e1.state.sp - 192#64) a = prologueEvs e2 (e2.state.sp - 192#64) a := by
    simp [prologueEvs, hbase, hsp]
  have hloopEq : evsL1 = evsL2 :=
    loopTrace_eq e1 e2 (e1.state.sp - 192#64) (e2.state.sp - 192#64) a
      (DepositTreeRoot.countAt m1 a.tree) hbase htext hspF 32 0 evsL1 evsL2 htrL1
      (by rw [hcountEq]; exact htrL2)
  have hepiEq : evsE1 = evsE2 :=
    epiTrace_eq e1 e2 (e1.state.sp - 192#64) (e2.state.sp - 192#64) e1.state.sp e2.state.sp a
      evsE1 evsE2 hbase htext hspF hsp htrE1 htrE2
  have hevs_eq : evs1 = evs2 := by rw [hevs1, hevs2, hprolEq, hloopEq, hepiEq]
  have hstk_eq : ∀ p, stack e1 p ↔ stack e2 p := fun p => by simp only [stack, hsp, hsb]
  have himg_eq : ∀ p, image e1 p ↔ image e2 p := fun p => by simp only [image, hbase, htext]
  have hdata_eq : ∀ b, dataBytes e1 b evs1 = dataBytes e2 b evs2 := fun b => by
    rw [hevs_eq]
    dsimp only [dataBytes]
    refine congrArg (fun f => List.filter f _) (funext fun p => ?_)
    by_cases hs : stack e1 p <;> by_cases hi : image e1 p
    · simp [hs, hi, (hstk_eq p).mp hs, (himg_eq p).mp hi]
    · simp [hs, hi, (hstk_eq p).mp hs, mt (himg_eq p).mpr hi]
    · simp [hs, hi, mt (hstk_eq p).mpr hs, (himg_eq p).mp hi]
    · simp [hs, hi, mt (hstk_eq p).mpr hs, mt (himg_eq p).mpr hi]
  have hcalls_eq : calls e1 evs1 = calls e2 evs2 := by
    rw [← hevs_eq]
    dsimp only [calls]
    have hcongr : ∀ l : List Event,
        (∀ ev ∈ l, ∀ t, ev.target = some t → t = e1.base + 224#64 ∨ t = E1Inner.shaEntry e1) →
        l.filterMap (fun ev => ev.target.map e1.calleeName) =
          l.filterMap (fun ev => ev.target.map e2.calleeName) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons ev tl ih =>
        simp only [List.filterMap_cons]
        have htl := ih (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
        cases ht : ev.target with
        | none => simp [htl]
        | some t =>
          rcases hl ev List.mem_cons_self t ht with rfl | rfl
          · have hc1 : e1.calleeName (e1.base + 224#64) = "lantern_e1_hash2" := hfix1.2.2.2.2.1
            have hc2 : e2.calleeName (e1.base + 224#64) = "lantern_e1_hash2" := by rw [hbase]; exact hfix2.2.2.2.2.1
            simp [hc1, hc2, htl]
          · have hc1 : e1.calleeName (E1Inner.shaEntry e1) = "crypto_sha256" := hfix1.2.2.2.2.2.1
            have hc2 : e2.calleeName (E1Inner.shaEntry e1) = "crypto_sha256" := by
              have hSha : E1Inner.shaEntry e1 = E1Inner.shaEntry e2 := by
                simp only [E1Inner.shaEntry, hbase, htext]
              rw [hSha]
              exact hfix2.2.2.2.2.2.1
            simp [hc1, hc2, htl]
    exact hcongr evs1 htgt1
  rw [hp1, hp2]
  refine ⟨hdata_eq false, hdata_eq true, hcalls_eq, rfl, ?_⟩
  simp only [project, hevs_eq]

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wE1Base : BitVec 64 := wBase + 224#64
private def wShaBase : BitVec 64 := wBase + 320#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x300000⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase linkedWords [] Arm64.noSyscalls
private def wE1Prog : Arm64.Program := Arm64.Program.ofWords wE1Base (E1Inner.linkedWords (E1Inner.immediate (96 + 896))) [] Arm64.noSyscalls
private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 224 then
        some (some Perm.rx, wProg.code[p.toNat - wBase.toNat]!)
      else if wE1Base.toNat ≤ p.toNat ∧ p.toNat < wE1Base.toNat + 96 then
        some (some Perm.rx, wE1Prog.code[p.toNat - wE1Base.toNat]!)
      else if wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - wShaBase.toNat]!)
      else if wSp.toNat - 720 ≤ p.toNat ∧ p.toNat < wSp.toNat then
        some (some Perm.rw, 0#8)
      else if 0x200000 ≤ p.toNat ∧ p.toNat < 0x200408 then
        some (some Perm.rw, 0#8)
      else if 0x300000 ≤ p.toNat ∧ p.toNat < 0x300020 then
        some (some Perm.rw, 0#8)
      else none }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := (RegFile.empty.write 0#5 (addr wArgs.tree)).write 1#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 224 + 96 + 896
    calleeName := fun p =>
      if p = wE1Base then "lantern_e1_hash2"
      else if p = wShaBase then "crypto_sha256"
      else ""
    mkEvent := mkEvent
    stackBytes := 720
    entryOffset := 0 }

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hal : prog.base.toNat % 4 = 0) (hlen : prog.code.length = n) (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n →
      m.cells (prog.base + BitVec.ofNat 64 i) = some (some Arm64.Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hal, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  have h1 := hcells i (by rwa [← hlen])
  rw [getElem!_pos prog.code i hi] at h1
  refine ⟨by simp [Arm64.Memory.read8, h1], by simp [Arm64.Memory.perm, h1]; rfl, by simp [Arm64.Memory.isLazyFree, h1]; rfl⟩

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hlen : wProg.code.length = 224 := by
    change (Arm64.Program.ofWords wBase linkedWords).code.length = 224
    rw [ofWords_code_length, linkedWords_length]
  have hbase : wProg.base = wBase := rfl
  refine codeLoaded_of_cells_fn wProg wMem 224 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wBase.toNat = 0x100000 from rfl, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc1 : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
      (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 224 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wProg.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  simp only [hc1, and_self, ite_true, hidx]

private theorem wE1Prog_loaded : wE1Prog.CodeLoaded wMem := by
  have hlen : wE1Prog.code.length = 96 := by
    change (Arm64.Program.ofWords wE1Base (E1Inner.linkedWords (E1Inner.immediate (96 + 896)))).code.length = 96
    rw [ofWords_code_length, E1Inner.linkedWords_length]
  have hbase : wE1Prog.base = wE1Base := rfl
  refine codeLoaded_of_cells_fn wE1Prog wMem 96 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i hi => ?_)
  have hp : (wE1Prog.base + BitVec.ofNat 64 i).toNat = wE1Base.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wE1Base.toNat = 0x1000e0 from rfl, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnot0 : ¬(wBase.toNat ≤ (wE1Prog.base + BitVec.ofNat 64 i).toNat ∧
      (wE1Prog.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 224) := by
    rw [hp, show wE1Base.toNat = 0x1000e0 from rfl, show wBase.toNat = 0x100000 from rfl]; omega
  have hc1 : wE1Base.toNat ≤ (wE1Prog.base + BitVec.ofNat 64 i).toNat ∧
      (wE1Prog.base + BitVec.ofNat 64 i).toNat < wE1Base.toNat + 96 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wE1Prog.base + BitVec.ofNat 64 i).toNat - wE1Base.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  simp only [hnot0, hc1, and_self, ite_false, ite_true, hidx]

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  have hbase : wShaProg.base = wShaBase := rfl
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = wShaBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wShaBase.toNat = 0x100140 from rfl, BitVec.toNat_ofNat]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnot0 : ¬(wBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 224) := by
    rw [hp, show wShaBase.toNat = 0x100140 from rfl, show wBase.toNat = 0x100000 from rfl]; omega
  have hnot1 : ¬(wE1Base.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wE1Base.toNat + 96) := by
    rw [hp, show wShaBase.toNat = 0x100140 from rfl, show wE1Base.toNat = 0x1000e0 from rfl]; omega
  have hc2 : wShaBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wShaBase.toNat + 896 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wShaProg.base + BitVec.ofNat 64 i).toNat - wShaBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  simp only [hnot0, hnot1, hc2, and_self, ite_false, ite_true, hidx]

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨⟨?_, rfl, rfl, rfl, rfl, by decide, wE1Prog_loaded, wShaProg_loaded⟩, ?_⟩
    · unfold E1Inner.Linkable e1Text wEnv
      decide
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
        stackApart := fun p hp => by
          simp [stack, wEnv, wState, wSp] at hp
          refine ⟨?_, ?_, ?_⟩
          · unfold image Within; change ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (224 + 96 + 896)); omega
          · intro hr; change Within 0x200000 1032 p at hr; unfold Within at hr; omega
          · intro hw; change Within 0x300000 32 p at hw; unfold Within at hw; omega
        dataApart := fun p hw hc => by
          change Within 0x300000 32 p at hw; unfold Within at hw
          unfold image Within at hc; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (224 + 96 + 896) at hc; omega
        stackPerm := fun p hp => by
          simp [stack, wEnv, wState, wSp] at hp
          have hc : wSp.toNat - 720 ≤ p.toNat ∧ p.toNat < wSp.toNat := by
            change 0x400000 - 720 ≤ p.toNat ∧ p.toNat < 0x400000; omega
          have hnot0 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 224) := by
            change ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x1000e0); omega
          have hnot1 : ¬(wE1Base.toNat ≤ p.toNat ∧ p.toNat < wE1Base.toNat + 96) := by
            change ¬(0x1000e0 ≤ p.toNat ∧ p.toNat < 0x100140); omega
          have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
            change ¬(0x100140 ≤ p.toNat ∧ p.toNat < 0x1004c0); omega
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [wMem]; simp only [hnot0, hnot1, hnot2, hc, and_self, ite_false, ite_true]
          simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]
          decide
        readPerm := fun p hp => by
          change Within 0x200000 1032 p at hp; unfold Within at hp
          have hnot0 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 224) := by
            change ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x1000e0); omega
          have hnot1 : ¬(wE1Base.toNat ≤ p.toNat ∧ p.toNat < wE1Base.toNat + 96) := by
            change ¬(0x1000e0 ≤ p.toNat ∧ p.toNat < 0x100140); omega
          have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
            change ¬(0x100140 ≤ p.toNat ∧ p.toNat < 0x1004c0); omega
          have hnotS : ¬(wSp.toNat - 720 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
            change ¬(0x400000 - 720 ≤ p.toNat ∧ p.toNat < 0x400000); omega
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [wMem]; simp only [hnot0, hnot1, hnot2, hnotS, hp, and_self, ite_false, ite_true]
          simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
            Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]
          decide
        writePerm := fun p hp => by
          change Within 0x300000 32 p at hp; unfold Within at hp
          have hnot0 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 224) := by
            change ¬(0x100000 ≤ p.toNat ∧ p.toNat < 0x1000e0); omega
          have hnot1 : ¬(wE1Base.toNat ≤ p.toNat ∧ p.toNat < wE1Base.toNat + 96) := by
            change ¬(0x1000e0 ≤ p.toNat ∧ p.toNat < 0x100140); omega
          have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
            change ¬(0x100140 ≤ p.toNat ∧ p.toNat < 0x1004c0); omega
          have hnotS : ¬(wSp.toNat - 720 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
            change ¬(0x400000 - 720 ≤ p.toNat ∧ p.toNat < 0x400000); omega
          have hnotT : ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200408) := by omega
          have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
            dsimp only [wMem]; simp only [hnot0, hnot1, hnot2, hnotS, hnotT, hp, and_self, ite_false, ite_true]
          simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
            Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, wEnv, wState, hcell]
          decide }

end Lantern.Proofs.ARM64.lantern_deposit_tree_root

namespace Lantern.ARM64.lantern_deposit_tree_root

open Lantern.Reference.DepositTreeRoot

abbrev machine := Lantern.Proofs.ARM64.lantern_deposit_tree_root.machine
abbrev stepBound := Lantern.Proofs.ARM64.lantern_deposit_tree_root.stepBound

theorem equal : spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_deposit_tree_root.equal

theorem publicTrace : spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_deposit_tree_root.publicTrace

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_deposit_tree_root.nonVacuity

end Lantern.ARM64.lantern_deposit_tree_root
