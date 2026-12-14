import LanternModels.ARM64.lantern_e1_hash2Image
import LanternReference.E1Hash2
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.CryptoCall
import Proofs.ARM64.ImportedSafeCall
import Proofs.ARM64.ImportedConfidentialCall

/-!
Formal ARM64 equivalence and public-trace proof for `lantern_e1_hash2`
(`docs/reference/eth1.md`, Role L0, calls `crypto_sha256`).
-/
namespace Lantern.Proofs.ARM64.lantern_e1_hash2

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

def linkedWords : List (BitVec 32) :=
  [words0[0]!, words0[1]!, words0[2]!, words0[3]!, words0[4]!,
   words0[5]!, words0[6]!, words0[7]!, words0[8]!, words0[9]!,
   words0[10]!, words0[11]!, words0[12]!, words0[13]!, words0[14]!,
   words0[15]!, words0[16]!, words0[17]!, words0[18]!, words0[19]!,
   words0[20]!, 0x94000003#32, words0[22]!, words0[23]!]

def linkedArr : Array (BitVec 32) := linkedWords.toArray

theorem linkedWords_length : linkedWords.length = 24 := rfl
theorem linkedArr_size : linkedArr.size = 24 := rfl

def fixEnv (e : Contract.Env) : Prop :=
  e.textBytes = 96 + 896 ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls ∧
  let shaBase := e.base + 96#64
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
private def i21 : Arm64.Instr := .bl 12#64
private def i22 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x70#64)
private def i23 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 : decode linkedArr[0] = some i0 := by decide
private theorem dec1 : decode linkedArr[1] = some i1 := by decide
private theorem dec2 : decode linkedArr[2] = some i2 := by decide
private theorem dec3 : decode linkedArr[3] = some i3 := by decide
private theorem dec4 : decode linkedArr[4] = some i4 := by decide
private theorem dec5 : decode linkedArr[5] = some i5 := by decide
private theorem dec6 : decode linkedArr[6] = some i6 := by decide
private theorem dec7 : decode linkedArr[7] = some i7 := by decide
private theorem dec8 : decode linkedArr[8] = some i8 := by decide
private theorem dec9 : decode linkedArr[9] = some i9 := by decide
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

private theorem linkedArr_toList : linkedArr.toList = linkedWords := rfl

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32)) (m : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded m ↔
      (Arm64.Program.ofWords base words).CodeLoaded m := by
  simp only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem fetch_linked (base : BitVec 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base linkedWords [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 24) (inst : Arm64.Instr)
    (hdec : decode linkedArr[k.val] = some inst) :
    (Arm64.Program.ofWords base linkedWords [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k.val)) =
      some inst := by
  have hcl' : (Arm64.Program.ofWords base linkedArr.toList).CodeLoaded mem := by
    rw [linkedArr_toList]; exact (codeLoaded_ofWords_noSyscalls base linkedWords mem).mp hcl
  have hf := fetch_word_at base linkedArr mem hcl' k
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

private theorem shaBase_image (e : Contract.Env) (htext : e.textBytes = 96 + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) (p : BitVec 64)
    (hp : (Crypto.ARM64.Imported.callerImage (e.base + 96#64)).Contains p) :
    image e p := by
  have hs : (e.base + 96#64).toNat = e.base.toNat + 96 := by
    rw [BitVec.toNat_add, show (96#64 : BitVec 64).toNat = 96 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have h1 := hp.1
  have h2 := hp.2
  dsimp only [Crypto.ARM64.Imported.callerImage] at h1 h2
  rw [hs] at h1 h2
  exact ⟨by omega, by rw [htext]; omega⟩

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
    (htext : e.textBytes = 96 + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 528) (_hroom : 528 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 112) 112 p → m.cells p = e.state.mem.cells p) :
    e.prog.CodeLoaded m := by
  rw [hbaseEq]
  apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
  intro i hi
  have hlen : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 96 := by
    change (Arm64.Program.ofWords e.base linkedWords).code.length = 96
    rw [ofWords_code_length, linkedWords_length]
  have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [bv_add_toNat (by rw [htext] at hplaced; rw [hlen] at hi; omega)]
  have himg : image e (e.base + BitVec.ofNat 64 i) := by
    refine ⟨by rw [hp]; omega, by rw [hp, htext]; rw [hlen] at hi; omega⟩
  have hnotStk : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_w : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).base = e.base := rfl
  rw [hbase_w]
  apply hcells
  intro hsub
  exact hnotStk (stack_of_sub_range e hsb _ (by have := hsub.1; omega) (by have := hsub.2; omega))

private theorem shaLoaded_of_stack_preserved (e : Contract.Env) (m : Arm64.Memory)
    (htext : e.textBytes = 96 + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hcl0 : (Crypto.ARM64.Imported.program (e.base + 96#64)).CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 528) (_hroom : 528 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 112) 112 p → m.cells p = e.state.mem.cells p) :
    (Crypto.ARM64.Imported.program (e.base + 96#64)).CodeLoaded m := by
  apply codeLoaded_of_mem_eq hcl0
  intro i hi
  have hlen : (Crypto.ARM64.Imported.program (e.base + 96#64)).code.length = 896 :=
    Crypto.ARM64.Imported.program_code_length _
  have hsNat : (e.base + 96#64).toNat = e.base.toNat + 96 := by
    rw [bv_add_toNat (by rw [htext] at hplaced; omega)]
  have hvalid : (Crypto.ARM64.Imported.callerImage (e.base + 96#64)).Valid := by
    show (e.base + 96#64).toNat + 896 ≤ 2 ^ 64
    rw [hsNat]; rw [htext] at hplaced; omega
  have hc : (Crypto.ARM64.Imported.callerImage (e.base + 96#64)).Contains ((e.base + 96#64) + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ hvalid i (by rw [hlen] at hi; exact hi)
  have himg := shaBase_image e htext hplaced _ hc
  have hnotStk : ¬stack e ((e.base + 96#64) + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_s : (Crypto.ARM64.Imported.program (e.base + 96#64)).base = e.base + 96#64 := rfl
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
    (htext : e.textBytes = 96 + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (hLeftFit : Fits a.left 32) (hRightFit : Fits a.right 32)
    (hrun0 : e.state.status = .Running) (hpc0 : e.state.pc = e.base)
    (hx0_0 : e.state.readReg64 .x0 = addr a.left)
    (hx1_0 : e.state.readReg64 .x1 = addr a.right)
    (hx2_0 : e.state.readReg64 .x2 = addr a.out)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls)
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
      decode linkedArr[k.val] = some inst →
      (∀ p, ¬Within (sp0.toNat - 112) 112 p → sCur.mem.cells p = e.state.mem.cells p) →
      sCur.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem sCur.mem sCur.pc = some inst := by
    intro sCur k inst hdec hcells hpc
    have hclCur := callerLoaded_of_stack_preserved e sCur.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom) (by rw [hspEq]; exact hcells)
    rw [hbaseEq, hpc]
    exact fetch_linked e.base sCur.mem (by simpa [hbaseEq] using hclCur) k inst hdec
  -- Step 0: i0
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 :=
    hfetch_k e.state ⟨0, by omega⟩ i0 dec0 (fun _ _ => rfl) (by simp [hpc0])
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
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := hfetch_k s1 ⟨1, by omega⟩ i1 dec1 h1_cells h1_pc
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
    hfetch_k s2 ⟨2, by omega⟩ i2 dec2 (h2_mem ▸ h1_mem ▸ h1_cells) h2_pc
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
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := hfetch_k s3 ⟨3, by omega⟩ i3 dec3 h3_cells h3_pc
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
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := hfetch_k s4 ⟨4, by omega⟩ i4 dec4 (h4_mem ▸ h3_mem ▸ h3_cells) h4_pc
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
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := hfetch_k s5 ⟨5, by omega⟩ i5 dec5 (h5_mem ▸ h3_mem ▸ h3_cells) h5_pc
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
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := hfetch_k s6 ⟨6, by omega⟩ i6 dec6 (h6_mem ▸ h3_mem ▸ h3_cells) h6_pc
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
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := hfetch_k s7 ⟨7, by omega⟩ i7 dec7 h7_cells h7_pc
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
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := hfetch_k s8 ⟨8, by omega⟩ i8 dec8 (h8_mem ▸ h7_mem ▸ h7_cells) h8_pc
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
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := hfetch_k s9 ⟨9, by omega⟩ i9 dec9 h9_cells h9_pc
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
  have hf10 : e.prog.fetchMem s10.mem s10.pc = some i10 := hfetch_k s10 ⟨10, by omega⟩ i10 dec10 (h10_mem ▸ h9_mem ▸ h9_cells) h10_pc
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
  have hf11 : e.prog.fetchMem s11.mem s11.pc = some i11 := hfetch_k s11 ⟨11, by omega⟩ i11 dec11 (h11_mem ▸ h9_mem ▸ h9_cells) h11_pc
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
  have hf12 : e.prog.fetchMem s12.mem s12.pc = some i12 := hfetch_k s12 ⟨12, by omega⟩ i12 dec12 h12_cells h12_pc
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
  have hf13 : e.prog.fetchMem s13.mem s13.pc = some i13 := hfetch_k s13 ⟨13, by omega⟩ i13 dec13 (h13_mem ▸ h12_mem ▸ h12_cells) h13_pc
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
  have hf14 : e.prog.fetchMem s14.mem s14.pc = some i14 := hfetch_k s14 ⟨14, by omega⟩ i14 dec14 h14_cells h14_pc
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
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := hfetch_k s15 ⟨15, by omega⟩ i15 dec15 (h15_mem ▸ h14_mem ▸ h14_cells) h15_pc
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
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some i16 := hfetch_k s16 ⟨16, by omega⟩ i16 dec16 (h16_mem ▸ h14_mem ▸ h14_cells) h16_pc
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
  have hf17 : e.prog.fetchMem s17.mem s17.pc = some i17 := hfetch_k s17 ⟨17, by omega⟩ i17 dec17 h17_cells h17_pc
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
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := hfetch_k s18 ⟨18, by omega⟩ i18 dec18 (h18_mem ▸ h17_mem ▸ h17_cells) h18_pc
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
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := hfetch_k s19 ⟨19, by omega⟩ i19 dec19 h19_cells h19_pc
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
  have hf20 : e.prog.fetchMem s20.mem s20.pc = some i20 := hfetch_k s20 ⟨20, by omega⟩ i20 dec20 (h20_mem ▸ h19_mem ▸ h19_cells) h20_pc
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
    (htext : e.textBytes = 96 + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hspEq : e.state.sp = sp0) (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (halign : sp0.toNat % 16 = 0)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls)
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
    have hlen : (Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls).code.length = 96 := by
      change (Arm64.Program.ofWords e.base linkedWords).code.length = 96
      rw [ofWords_code_length, linkedWords_length]
    have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [bv_add_toNat (by rw [htext] at hplaced; rw [hlen] at hi; omega)]
    have himg : image e (e.base + BitVec.ofNat 64 i) :=
      ⟨by rw [hp]; omega, by rw [hp, htext]; rw [hlen] at hi; omega⟩
    exact hout_cellsImg _ himg
  -- i22: ldp x29, x30, [sp], #0x70
  have hf22 : e.prog.fetchMem outSha.mem outSha.pc = some i22 := by
    rw [hbaseEq, hout_pc]
    simpa using fetch_linked e.base outSha.mem (by simpa [hbaseEq] using hcl_out) ⟨22, by omega⟩ i22 dec22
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
    simpa using fetch_linked e.base s23.mem (by simpa [hbaseEq] using hcl23) ⟨23, by omega⟩ i23 dec23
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

private theorem eval_call_and_post (e : Contract.Env) (sp0 : BitVec 64) (a : Args)
    (m : Lantern.Reference.Memory)
    (halign : sp0.toNat % 16 = 0) (hspEq : e.state.sp = sp0)
    (htext : e.textBytes = 96 + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 528 ≤ sp0.toNat) (hsb : e.stackBytes = 528)
    (hdig8 : a.out % 8 = 0) (hdigFits : Fits a.out 32)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base linkedWords [] Arm64.noSyscalls)
    (hshaCl0 : (Crypto.ARM64.Imported.program (e.base + 96#64)).CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬readable m a p ∧ ¬writable m a p)
    (hdatApart : ∀ p, writable m a p → ¬image e p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hwrtPerm : ∀ p, writable m a p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (sEnd : Arm64.State) (hpost : PreState e sp0 a m sEnd) :
    ∃ f evsMid evsSha evsPost outSha obsActual sSha,
      DWalk e.prog mkEvent 0 sEnd f (evsMid ++ evsSha ++ evsPost) ∧
      evsMid = [{ pc := e.base + 84#64, low := sp0 - 112#64, accesses := [], target := some (e.base + 96#64) }] ∧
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
      Crypto.ARM64.Imported.CallInputs (e.base + 96#64) sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
      sSha.pc = e.base + 96#64 ∧
      sSha.sp = sp0 - 112#64 ∧
      sSha.readReg64 .x0 = sp0 - 88#64 ∧
      sSha.readReg64 .x1 = addr a.out ∧
      sSha.readReg64 .x30 = e.base + 88#64 ∧
      sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
      Crypto.ARM64.Imported.runWordsObserved
        (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size)) sSha =
        some (outSha, obsActual) := by
  let shaBase := e.base + 96#64
  have hcl_s : e.prog.CodeLoaded sEnd.mem :=
    callerLoaded_of_stack_preserved e sEnd.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom)
      (by rw [hspEq]; exact hpost.cells)
  have hf21 : e.prog.fetchMem sEnd.mem sEnd.pc = some i21 := by
    rw [hbaseEq, hpost.pc]
    simpa using fetch_linked e.base sEnd.mem (by simpa [hbaseEq] using hcl_s) ⟨21, by omega⟩ i21 dec21
  let sSha := Arm64.execInstWithSvc Arm64.noSyscalls i21 sEnd
  have hsSha_def : sSha = (sEnd.writeReg64 .x30 (e.base + 88#64)).setPC shaBase := by
    dsimp only [sSha, i21, shaBase, Arm64.execInstWithSvc]
    rw [hpost.pc, BitVec.add_assoc, BitVec.add_assoc]
    simp [show (84#64 + 12#64 : BitVec 64) = 96#64 from rfl,
      show (84#64 + 4#64 : BitVec 64) = 88#64 from rfl]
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
  have h21_ev : mkEvent i21 sEnd =
      { pc := e.base + 84#64, low := sp0 - 112#64, accesses := [], target := some shaBase } := by
    simp [mkEvent, i21, dataAccesses, hpost.pc, hpost.sp, shaBase, BitVec.add_assoc]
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
  have hsha_nat : shaBase.toNat = e.base.toNat + 96 := by
    dsimp only [shaBase]; rw [bv_add_toNat (by rw [htext] at hplaced; omega)]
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
      imageValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerImage]; rw [hsha_nat]; rw [htext] at hplaced; omega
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
    rw [hbaseEq, fetchMem_ofWords_eq e.base shaBase linkedWords Crypto.ARM64.imageWords.toList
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
  have he21 : e.prog.evalInst i21 sEnd = sSha := by rw [hbaseEq]; rfl
  have hcomb : DWalk e.prog mkEvent 1 sSha f (evsSha ++ evsPost) :=
    dwalk_bind0 resSha.dwalk hwPost
  have hd21 : depthAfter i21 0 = 1 := depthAfter_call 0 (by simp [i21, isCall])
  have hwMidSha : DWalk e.prog mkEvent 0 sEnd f ([mkEvent i21 sEnd] ++ (evsSha ++ evsPost)) :=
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
  exact ⟨f, _, evsSha, _, outSha, obsActual, sSha, hwMidSha, rfl, hevs_eq, hsteps_sha, hevsPost,
    hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdigest_f, hunchanged_f, hevs_confined,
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

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.length ≤ stepBound m a ∧
      ∃ evsSha obsActual sSha outSha,
        evs = preEvents e e.state.sp a ++
          [{ pc := e.base + 84#64, low := e.state.sp - 112#64, accesses := [], target := some (e.base + 96#64) }] ++
          evsSha ++
          [ { pc := e.base + 88#64, low := e.state.sp - 112#64,
              accesses := [⟨false, e.state.sp - 112#64, 8⟩, ⟨false, e.state.sp - 104#64, 8⟩], target := none },
            { pc := e.base + 92#64, low := e.state.sp, accesses := [], target := none } ] ∧
        evsSha = obsActual.map obsToEvent ∧
        Crypto.ARM64.Imported.CallInputs (e.base + 96#64) sSha (bytesAt m a.left 32 ++ bytesAt m a.right 32) ∧
        sSha.pc = e.base + 96#64 ∧
        sSha.sp = e.state.sp - 112#64 ∧
        sSha.readReg64 .x0 = e.state.sp - 88#64 ∧
        sSha.readReg64 .x1 = addr a.out ∧
        sSha.readReg64 .x30 = e.base + 88#64 ∧
        sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
        Crypto.ARM64.Imported.runWordsObserved
          (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.left 32 ++ bytesAt m a.right 32).size)) sSha =
          some (outSha, obsActual) := by
  rcases hfix with ⟨htext, hentOff, hmk, hbaseEq, hcalleeSha, hshaCl0⟩
  rcases hent with ⟨hLeft8, hLeftFit, hRight8, hRightFit, hdig8, hdigFits, _, _⟩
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
      hpostEv, hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdig, hunch, hconf, hci,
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
  refine ⟨obs, f, hwAll, hguar, hret, hlen, evsSha, obsActual, sSha, outSha, ?_, hevs_sha, hci,
    hs_pc, hs_sp, hs_x0, hs_x1, hs_x30, hs_off, hobs⟩
  dsimp only [obs]
  rw [hmid, hpostEv]
  simp only [sp0, List.append_assoc]

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _hlen, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 ⟨hfix1, hadm1⟩ ⟨hfix2, hadm2⟩ hpub _hpubMem hex1 hex2
  obtain ⟨evs1, f1', hw1, _, _, _, evsSha1, obs1, sSha1, outSha1, hevs1, hevsSha1, hci1,
      hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_x30, hs1_off, hobs1⟩ :=
    eval_fn e1 m1 a hent1 hfix1 hadm1
  obtain ⟨evs2, f2', hw2, _, _, _, evsSha2, obs2, sSha2, outSha2, hevs2, hevsSha2, hci2,
      hs2_pc, hs2_sp, hs2_x0, hs2_x1, hs2_x30, hs2_off, hobs2⟩ :=
    eval_fn e2 m2 a hent2 hfix2 hadm2
  rcases hex1 with ⟨evs1', hw1', hp1⟩
  rcases hex2 with ⟨evs2', hw2', hp2⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  rcases hpub with ⟨hbase, htext, _, hsb, _, hsp, harg⟩
  have hci2' : Crypto.ARM64.Imported.CallInputs (e1.base + 96#64) sSha2 (bytesAt m2 a.left 32 ++ bytesAt m2 a.right 32) := by
    rw [hbase]; exact hci2
  have hpubCall : Crypto.ARM64.Imported.SamePublicCall sSha1 sSha2 :=
    { input := by rw [hs1_x0, hs2_x0, hsp]
      output := by rw [hs1_x1, hs2_x1]
      stack := by rw [hs1_sp, hs2_sp, hsp]
      link := by rw [hs1_x30, hs2_x30, hbase]
      offset := by rw [hs1_off, hs2_off] }
  have hcnt_eq : (bytesAt m1 a.left 32 ++ bytesAt m1 a.right 32).size =
      (bytesAt m2 a.left 32 ++ bytesAt m2 a.right 32).size := by
    simp only [ByteArray.size_append, bytesAt_size]
  have hobs2' : Crypto.ARM64.Imported.runWordsObserved
      (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m2 a.left 32 ++ bytesAt m2 a.right 32).size)) sSha2 =
      some (outSha2, obs2) := hobs2
  obtain ⟨hobs_eq, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal (e1.base + 96#64) sSha1 sSha2
      (bytesAt m1 a.left 32 ++ bytesAt m1 a.right 32) (bytesAt m2 a.left 32 ++ bytesAt m2 a.right 32)
      hci1 hci2' hpubCall hcnt_eq outSha1 outSha2 obs1 obs2 hobs1 hobs2'
  have hevsSha_eq : evsSha1 = evsSha2 := by rw [hevsSha1, hevsSha2, hobs_eq]
  have hevs_eq : evs1 = evs2 := by
    rw [hevs1, hevs2]
    simp only [preEvents, hbase, hsp, hevsSha_eq]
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
    rw [hevs1, hevs2, hbase, hsp, hevsSha_eq]
    have hcal1 : calls e1 evsSha2 = [] := calls_eq_nil_of_all e1 evsSha2 (fun ev hev => by
      rw [← hevsSha_eq, hevsSha1, List.mem_map] at hev; obtain ⟨_, _, rfl⟩ := hev; rfl)
    have hcal2 : calls e2 evsSha2 = [] := calls_eq_nil_of_all e2 evsSha2 (fun ev hev => by
      rw [hevsSha2, List.mem_map] at hev; obtain ⟨_, _, rfl⟩ := hev; rfl)
    simp only [calls, List.filterMap_append]
    have hcl1 : e1.calleeName (e2.base + 96#64) = "crypto_sha256" := by
      have hc1 : e1.calleeName (e1.base + 96#64) = "crypto_sha256" := hfix1.2.2.2.2.1
      rwa [hbase] at hc1
    have hcl2 : e2.calleeName (e2.base + 96#64) = "crypto_sha256" := hfix2.2.2.2.2.1
    simp only [calls] at hcal1 hcal2
    rw [hcal1, hcal2]
    simp [preEvents, hcl1, hcl2]
  rw [hp1, hp2]
  refine ⟨hdata_eq false, hdata_eq true, hcalls_eq, rfl, ?_⟩
  simp only [project, hevs_eq]

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShaBase : BitVec 64 := wBase + 96#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200100, 0x300000⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase linkedWords [] Arm64.noSyscalls
private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 96 then
        some (some Perm.rx, wProg.code[p.toNat - wBase.toNat]!)
      else if wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - wShaBase.toNat]!)
      else if wSp.toNat - 528 ≤ p.toNat ∧ p.toNat < wSp.toNat then
        some (some Perm.rw, 0#8)
      else if 0x200000 ≤ p.toNat ∧ p.toNat < 0x200020 then
        some (some Perm.rw, 0#8)
      else if 0x200100 ≤ p.toNat ∧ p.toNat < 0x200120 then
        some (some Perm.rw, 0#8)
      else if 0x300000 ≤ p.toNat ∧ p.toNat < 0x300020 then
        some (some Perm.rw, 0#8)
      else none }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := ((RegFile.empty.write 0#5 (addr wArgs.left)).write 1#5 (addr wArgs.right)).write 2#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 96 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    mkEvent := mkEvent
    stackBytes := 528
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
  exact mem_loaded_rx_of_cells m (prog.base + BitVec.ofNat 64 i) prog.code[i] h1

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hlen : wProg.code.length = 96 := by change (Arm64.Program.ofWords wBase linkedWords).code.length = 96; rw [ofWords_code_length, linkedWords_length]
  have hbase : wProg.base = wBase := rfl
  refine codeLoaded_of_cells_fn wProg wMem 96 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wBase.toNat = 0x100000 from rfl]; omega)]
  have hc1 : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
      (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 96 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wProg.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_left hc1, hidx]

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  have hbase : wShaProg.base = wShaBase := rfl
  have hsha_nat : wShaBase.toNat = 0x100060 := rfl
  have hbase_nat : wBase.toNat = 0x100000 := rfl
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = wShaBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [hsha_nat]; omega)]
  have hnot1 : ¬(wBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 96) := by
    rw [hp, hsha_nat, hbase_nat]; omega
  have hc2 : wShaBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wShaBase.toNat + 896 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wShaProg.base + BitVec.ofNat 64 i).toNat - wShaBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_right hnot1, ite_eq_left hc2, hidx]

end Witness

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart wArgs
    decide
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, wShaProg_loaded⟩, ?_⟩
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
          | 0 | 1 | 2 => decide +revert
          | _ + 3 => change _ < 3 at hi; omega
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
      change wSp.toNat - 528 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (96 + 896) at hc
        rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
      · intro hr; change Within wArgs.left 32 p ∨ Within wArgs.right 32 p at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.out 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.out 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (96 + 896) at hc
      rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 528 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 96) := by
        rw [show wBase.toNat = 0x100000 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100060 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩
    · intro p hp
      change Within wArgs.left 32 p ∨ Within wArgs.right 32 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 96) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100060 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 528 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rcases hp with hpL | hpR
        · rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_left hpL]
        · have hnotL : ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) := by omega
          rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_right hnotL, ite_eq_left hpR]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact rfl
    · intro p hp
      change Within wArgs.out 32 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 96) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100060 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 528 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hnot4 : ¬(0x200000 ≤ p.toNat ∧ p.toNat < 0x200020) := by omega
      have hnot5 : ¬(0x200100 ≤ p.toNat ∧ p.toNat < 0x200120) := by omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_right hnot4,
          ite_eq_right hnot5, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]; exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Lantern.Proofs.ARM64.lantern_e1_hash2

namespace Lantern.ARM64.lantern_e1_hash2

abbrev machine : Lantern.Contract.Machine Lantern.Reference.E1Hash2.Args :=
  Lantern.Proofs.ARM64.lantern_e1_hash2.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.E1Hash2.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_e1_hash2.stepBound

theorem equal :
    Lantern.Reference.E1Hash2.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_e1_hash2.equal

theorem publicTrace :
    Lantern.Reference.E1Hash2.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_e1_hash2.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.E1Hash2.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_e1_hash2.nonVacuity

end Lantern.ARM64.lantern_e1_hash2
