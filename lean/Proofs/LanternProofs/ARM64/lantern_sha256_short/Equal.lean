import LanternModels.ARM64.lantern_sha256_shortImage
import LanternReference.Sha256Short
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.CryptoCall
import Proofs.ARM64.ImportedSafeCall
import Proofs.ARM64.ImportedConfidentialCall

/-!
Formal ARM64 equivalence and public-trace proof for `lantern_sha256_short`
(`docs/reference/helpers.md`, Role L0, calls `crypto_sha256`).
-/
namespace Lantern.Proofs.ARM64.lantern_sha256_short

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_sha256_short
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256Short
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.CryptoCall

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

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

/-- The span starts at the short SHA entry and ends after the loaded callee. -/
def shaOffset (e : Contract.Env) : Nat := e.textBytes - 896

def shaAddress (e : Contract.Env) : BitVec 64 := e.base + BitVec.ofNat 64 (shaOffset e)

def linkedWords (off : Nat) : List (BitVec 32) :=
  (words0.toList.take 17) ++ [0x94000000#32 ||| BitVec.ofNat 32 ((off - 68) / 4)] ++
    (words0.toList.drop 18)

def linkedArr (off : Nat) : Array (BitVec 32) := (linkedWords off).toArray

theorem linkedWords_length (off : Nat) : (linkedWords off).length = 21 := rfl
theorem linkedArr_size (off : Nat) : (linkedArr off).size = 21 := rfl

def fixEnv (e : Contract.Env) : Prop :=
  84 ≤ shaOffset e ∧
  e.entryOffset = 0 ∧
  e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls ∧
  e.calleeName (shaAddress e) = "crypto_sha256" ∧
  (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded e.state.mem ∧
  decode (linkedArr (shaOffset e))[17]! = some (.bl (BitVec.ofNat 64 (shaOffset e - 68)))

def machine : Lantern.Contract.Machine Args :=
  Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv

/-! ## Decoded Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffff70#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private def iLength : Arm64.Instr := .ldr .W64 .X64 false (.gpr 1#5) (.Offset (.gpr 1#5) 0#64)
private def i2 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 9#5) .sp 0x10#12 false
private def i3 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 1#5) 0x18#12 false
private def i4 : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 9#5) 0#64)
private def i5 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 10#5) 0x18#16 0
private def i6 : Arm64.Instr := .str .X64 (.gpr 10#5) (.Offset (.gpr 9#5) 8#64)
private def i7 : Arm64.Instr := .str .X64 (.gpr 1#5) (.Offset (.gpr 9#5) 16#64)
private def i8 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 10#5) (.gpr 9#5) 0x18#12 false
private def i9 : Arm64.Instr := .cbz .W64 false (.gpr 1#5) 0x14#64
private def i10 : Arm64.Instr := .ldr .W32 .B8 false (.gpr 11#5) (.PostIndex (.gpr 0#5) 1#64)
private def i11 : Arm64.Instr := .str .B8 (.gpr 11#5) (.PostIndex (.gpr 10#5) 1#64)
private def i12 : Arm64.Instr := .addSubImm .W64 .SUBS (.gpr 1#5) (.gpr 1#5) 1#12 false
private def i13 : Arm64.Instr := .bCond .NE 0xfffffffffffffff4#64
private def i14 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 0#5) .sp 0x10#12 false
private def i15 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 2#5) .LSL 0
private def i16 (e : Contract.Env) : Arm64.Instr := .bl (BitVec.ofNat 64 (shaOffset e - 68))
private def i17 : Arm64.Instr := .moveWide .W64 .MOVZ (.gpr 0#5) 0#16 0
private def i18 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x90#64)
private def i19 : Arm64.Instr := .ret (.gpr 30#5)

private theorem decLength (off : Nat) : decode (linkedArr off)[2]! = some iLength := by
  change decode words0[2]! = some iLength
  decide

private theorem dec0 (off : Nat) : decode (linkedArr off)[0]! = some i0 := by
  change decode words0[0]! = some i0
  decide
private theorem dec1 (off : Nat) : decode (linkedArr off)[1]! = some i1 := by
  change decode words0[1]! = some i1
  decide
private theorem dec2 (off : Nat) : decode (linkedArr off)[3]! = some i2 := by
  change decode words0[3]! = some i2
  decide
private theorem dec3 (off : Nat) : decode (linkedArr off)[4]! = some i3 := by
  change decode words0[4]! = some i3
  decide
private theorem dec4 (off : Nat) : decode (linkedArr off)[5]! = some i4 := by
  change decode words0[5]! = some i4
  decide
private theorem dec5 (off : Nat) : decode (linkedArr off)[6]! = some i5 := by
  change decode words0[6]! = some i5
  decide
private theorem dec6 (off : Nat) : decode (linkedArr off)[7]! = some i6 := by
  change decode words0[7]! = some i6
  decide
private theorem dec7 (off : Nat) : decode (linkedArr off)[8]! = some i7 := by
  change decode words0[8]! = some i7
  decide
private theorem dec8 (off : Nat) : decode (linkedArr off)[9]! = some i8 := by
  change decode words0[9]! = some i8
  decide
private theorem dec9 (off : Nat) : decode (linkedArr off)[10]! = some i9 := by
  change decode words0[10]! = some i9
  decide
private theorem dec10 (off : Nat) : decode (linkedArr off)[11]! = some i10 := by
  change decode words0[11]! = some i10
  decide
private theorem dec11 (off : Nat) : decode (linkedArr off)[12]! = some i11 := by
  change decode words0[12]! = some i11
  decide
private theorem dec12 (off : Nat) : decode (linkedArr off)[13]! = some i12 := by
  change decode words0[13]! = some i12
  decide
private theorem dec13 (off : Nat) : decode (linkedArr off)[14]! = some i13 := by
  change decode words0[14]! = some i13
  decide
private theorem dec14 (off : Nat) : decode (linkedArr off)[15]! = some i14 := by
  change decode words0[15]! = some i14
  decide
private theorem dec15 (off : Nat) : decode (linkedArr off)[16]! = some i15 := by
  change decode words0[16]! = some i15
  decide
private theorem dec17 (off : Nat) : decode (linkedArr off)[18]! = some i17 := by
  change decode words0[18]! = some i17
  decide
private theorem dec18 (off : Nat) : decode (linkedArr off)[19]! = some i18 := by
  change decode words0[19]! = some i18
  decide
private theorem dec19 (off : Nat) : decode (linkedArr off)[20]! = some i19 := by
  change decode words0[20]! = some i19
  decide

private theorem linkedArr_toList (off : Nat) : (linkedArr off).toList = linkedWords off := rfl

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32)) (m : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded m ↔
      (Arm64.Program.ofWords base words).CodeLoaded m := by
  simp only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem fetch_linked (off : Nat) (base : BitVec 64) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords base (linkedWords off) [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 21) (inst : Arm64.Instr)
    (hdec : decode (linkedArr off)[k.val]! = some inst) :
    (Arm64.Program.ofWords base (linkedWords off) [] Arm64.noSyscalls).fetchMem mem (base + BitVec.ofNat 64 (4 * k.val)) =
      some inst := by
  have hcl' : (Arm64.Program.ofWords base (linkedArr off).toList).CodeLoaded mem := by
    rw [linkedArr_toList]; exact (codeLoaded_ofWords_noSyscalls base (linkedWords off) mem).mp hcl
  have hf := fetch_word_at base (linkedArr off) mem hcl' k
  rw [linkedArr_toList] at hf
  rw [getElem!_pos _ _ (by rw [linkedArr_size]; exact k.isLt)] at hdec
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

private theorem lengthByteWithin {a j : Nat} (hfit : Fits a 8) (hj : j < 8) :
    Within a 8 (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat_eq]
  unfold Within addr Fits at *
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stack_of_sub_range (e : Contract.Env) (hbound : e.stackBytes = 560)
    (p : BitVec 64)
    (hlo : e.state.sp.toNat - 560 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat) :
    stack e p := by
  refine ⟨?_, hhi⟩
  rw [hbound]; exact hlo

private theorem shaBase_image (e : Contract.Env) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) (p : BitVec 64)
    (hp : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Contains p) :
    image e p := by
  have hs : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    unfold shaAddress
    exact bv_add_toNat (by omega)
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
    (htext : e.textBytes = shaOffset e + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 560) (_hroom : 560 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 144) 144 p → m.cells p = e.state.mem.cells p) :
    e.prog.CodeLoaded m := by
  rw [hbaseEq]
  apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
  intro i hi
  have hlen : (Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls).code.length = 84 := by
    change (Arm64.Program.ofWords e.base (linkedWords (shaOffset e))).code.length = 84
    rw [ofWords_code_length, linkedWords_length]
  have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [bv_add_toNat (by rw [htext] at hplaced; rw [hlen] at hi; omega)]
  have himg : image e (e.base + BitVec.ofNat 64 i) := by
    refine ⟨by rw [hp]; omega, by rw [hp, htext]; rw [hlen] at hi; omega⟩
  have hnotStk : ¬stack e (e.base + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_w : (Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls).base = e.base := rfl
  rw [hbase_w]
  apply hcells
  intro hsub
  exact hnotStk (stack_of_sub_range e hsb _ (by have := hsub.1; omega) (by have := hsub.2; omega))

private theorem shaLoaded_of_stack_preserved (e : Contract.Env) (m : Arm64.Memory)
    (htext : e.textBytes = shaOffset e + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hcl0 : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded e.state.mem)
    (hstkApart : ∀ p, stack e p → ¬image e p)
    (hsb : e.stackBytes = 560) (_hroom : 560 ≤ e.state.sp.toNat)
    (hcells : ∀ p, ¬Within (e.state.sp.toNat - 144) 144 p → m.cells p = e.state.mem.cells p) :
    (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded m := by
  apply codeLoaded_of_mem_eq hcl0
  intro i hi
  have hlen : (Crypto.ARM64.Imported.program (shaAddress e)).code.length = 896 :=
    Crypto.ARM64.Imported.program_code_length _
  have hsNat : (shaAddress e).toNat = e.base.toNat + shaOffset e := by
    have hfit : e.base.toNat + shaOffset e < 2 ^ 64 := by omega
    exact bv_add_toNat hfit
  have hvalid : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Valid := by
    show (shaAddress e).toNat + 896 ≤ 2 ^ 64
    rw [hsNat]; omega
  have hc : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Contains ((shaAddress e) + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ hvalid i (by rw [hlen] at hi; exact hi)
  have himg := shaBase_image e htext hplaced _ hc
  have hnotStk : ¬stack e ((shaAddress e) + BitVec.ofNat 64 i) := fun hs => hstkApart _ hs himg
  have hbase_s : (Crypto.ARM64.Imported.program (shaAddress e)).base = shaAddress e := rfl
  rw [hbase_s]
  apply hcells
  intro hsub
  exact hnotStk (stack_of_sub_range e hsb _ (by have := hsub.1; omega) (by have := hsub.2; omega))

private theorem cells_write8_ne (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 8) (h : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Arm64.Memory.write8, h]

private theorem cells_write64_outside (m : Arm64.Memory) (a p : BitVec 64) (v : BitVec 64)
    (h : ∀ j < 8, p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  simp only [Arm64.Memory.write64]
  rw [cells_write8_ne _ _ _ _ (h 7 (by omega)), cells_write8_ne _ _ _ _ (h 6 (by omega)),
    cells_write8_ne _ _ _ _ (h 5 (by omega)), cells_write8_ne _ _ _ _ (h 4 (by omega)),
    cells_write8_ne _ _ _ _ (h 3 (by omega)), cells_write8_ne _ _ _ _ (h 2 (by omega)),
    cells_write8_ne _ _ _ _ (h 1 (by omega)), cells_write8_ne _ _ _ _ (by simpa using h 0 (by omega))]

private theorem read64_of_cells_eq (m1 m2 : Arm64.Memory) (a : BitVec 64)
    (h : ∀ j < 8, m1.cells (a + BitVec.ofNat 64 j) = m2.cells (a + BitVec.ofNat 64 j)) :
    m1.read64 a = m2.read64 a := by
  have h8 : ∀ j < 8, m1.read8 (a + BitVec.ofNat 64 j) = m2.read8 (a + BitVec.ofNat 64 j) := by
    intro j hj; simp [Arm64.Memory.read8, h j hj]
  simp only [Arm64.Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 from rfl, h8 0 (by omega)]
  rw [show a + 1#64 = a + BitVec.ofNat 64 1 from rfl, h8 1 (by omega)]
  rw [show a + 2#64 = a + BitVec.ofNat 64 2 from rfl, h8 2 (by omega)]
  rw [show a + 3#64 = a + BitVec.ofNat 64 3 from rfl, h8 3 (by omega)]
  rw [show a + 4#64 = a + BitVec.ofNat 64 4 from rfl, h8 4 (by omega)]
  rw [show a + 5#64 = a + BitVec.ofNat 64 5 from rfl, h8 5 (by omega)]
  rw [show a + 6#64 = a + BitVec.ofNat 64 6 from rfl, h8 6 (by omega)]
  rw [show a + 7#64 = a + BitVec.ofNat 64 7 from rfl, h8 7 (by omega)]

private theorem read64_write64_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 64)
    (hfit : a.toNat + 8 ≤ 2 ^ 64) :
    (m.write64 a v).read64 a = v := by
  have h1 := readLE_write64 m a.toNat v (by unfold Fits; exact hfit)
  have ha : addr a.toNat = a := by
    apply BitVec.eq_of_toNat_eq; simp [addr]
  rw [ha] at h1
  have h2 := read64_toNat_eq_u64At (m.write64 a v) (fun p => (m.write64 a v).read8 p)
    (fun _ => rfl) a.toNat
  rw [ha] at h2
  apply BitVec.eq_of_toNat_eq
  exact h2.trans h1

private theorem stack_of_sp1_off (e : Contract.Env) (hsb : e.stackBytes = 560)
    (hroom : 560 ≤ e.state.sp.toNat) (off j : Nat) (hoff : off + j < 144) :
    stack e (e.state.sp - 144#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have h144 : (e.state.sp - 144#64).toNat = e.state.sp.toNat - 144 := bv_sub_toNat (by omega)
  have hoff_nat : (e.state.sp - 144#64 + BitVec.ofNat 64 off).toNat = e.state.sp.toNat - 144 + off := by
    rw [bv_add_toNat (by rw [h144]; omega), h144]
  have htot : (e.state.sp - 144#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
      e.state.sp.toNat - 144 + off + j := by
    rw [bv_add_toNat (by rw [hoff_nat]; omega), hoff_nat]
  refine ⟨?_, by rw [htot]; omega⟩
  rw [hsb, htot]; omega

private theorem cells_write64_not_within_144 (m1 m0 : Arm64.Memory) (sp0 v : BitVec 64)
    (off : Nat) (hoff : off + 8 ≤ 144) (hroom : 560 ≤ sp0.toNat)
    (hm : ∀ p, ¬Within (sp0.toNat - 144) 144 p → m1.cells p = m0.cells p) :
    ∀ p, ¬Within (sp0.toNat - 144) 144 p →
      (m1.write64 (sp0 - 144#64 + BitVec.ofNat 64 off) v).cells p = m0.cells p := by
  intro p hp
  have h144 : (sp0 - 144#64).toNat = sp0.toNat - 144 := bv_sub_toNat (by omega)
  have hoff_nat : (sp0 - 144#64 + BitVec.ofNat 64 off).toNat = sp0.toNat - 144 + off := by
    rw [bv_add_toNat (by rw [h144]; omega), h144]
  rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
    rw [heq]; unfold Within
    rw [bv_add_toNat (by rw [hoff_nat]; omega), hoff_nat]
    exact ⟨by omega, by omega⟩))]
  exact hm p hp

private theorem read64_write64_disj_144 (m : Arm64.Memory) (sp0 v : BitVec 64)
    (off1 off2 : Nat) (h1 : off1 + 8 ≤ 144) (h2 : off2 + 8 ≤ 144)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (hroom : 560 ≤ sp0.toNat) :
    (m.write64 (sp0 - 144#64 + BitVec.ofNat 64 off2) v).read64 (sp0 - 144#64 + BitVec.ofNat 64 off1) =
      m.read64 (sp0 - 144#64 + BitVec.ofNat 64 off1) := by
  have h144 : (sp0 - 144#64).toNat = sp0.toNat - 144 := bv_sub_toNat (by omega)
  have ho1 : (sp0 - 144#64 + BitVec.ofNat 64 off1).toNat = sp0.toNat - 144 + off1 := by
    rw [bv_add_toNat (by rw [h144]; omega), h144]
  have ho2 : (sp0 - 144#64 + BitVec.ofNat 64 off2).toNat = sp0.toNat - 144 + off2 := by
    rw [bv_add_toNat (by rw [h144]; omega), h144]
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
private theorem sub_sub_self_144 (sp0 : BitVec 64) : sp0 - (sp0 - 144#64) = 144#64 := by bv_omega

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

private theorem exec_cbz_x64_taken (rt : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hz : s.readReg64 (.gpr rt) = 0#64) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false (.gpr rt) imm) s = s.setPC (s.pc + imm) := by
  have hc : (s.readReg .W64 (.gpr rt) == 0#64) = true := by simp [Arm64.State.readReg, hz]
  simp only [Arm64.execInstWithSvc, Bool.false_eq_true, ↓reduceIte, hc]

private theorem exec_cbz_x64_not_taken (rt : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hnz : (s.readReg64 (.gpr rt) == 0#64) = false) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false (.gpr rt) imm) s = s.advancePC := by
  have hc : (s.readReg .W64 (.gpr rt) == 0#64) = false := hnz
  simp only [Arm64.execInstWithSvc, Bool.false_eq_true, ↓reduceIte, hc]

private theorem exec_ldrb_post_gpr (rt rn : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hcr : s.mem.canRead (s.readReg64 (.gpr rn)) 1 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.ldr .W32 .B8 false (.gpr rt) (.PostIndex (.gpr rn) imm)) s =
      (((s.writeReg64 (.gpr rn) (s.readReg64 (.gpr rn) + imm)).writeReg .W32 (.gpr rt)
        ((s.mem.read8 (s.readReg64 (.gpr rn))).zeroExtend 64)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex (.gpr rn) imm) = true := rfl
  have hev : Arm64.evalAddrMode s (.PostIndex (.gpr rn) imm) =
      (s.readReg64 (.gpr rn), some (.gpr rn, s.readReg64 (.gpr rn) + imm)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execLdr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcr, Arm64.Memory.readSized]

private theorem exec_strb_post_gpr (rt rn : BitVec 5) (imm : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn)) 1 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.str .B8 (.gpr rt) (.PostIndex (.gpr rn) imm)) s =
      (((s.setMem (s.mem.write8 (s.readReg64 (.gpr rn)) ((s.readReg64 (.gpr rt)).truncate 8))).writeReg64
        (.gpr rn) (s.readReg64 (.gpr rn) + imm)).advancePC) := by
  have hc : Arm64.checkAddrSPAligned s (.PostIndex (.gpr rn) imm) = true := rfl
  have hev : Arm64.evalAddrMode s (.PostIndex (.gpr rn) imm) =
      (s.readReg64 (.gpr rn), some (.gpr rn, s.readReg64 (.gpr rn) + imm)) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem mem_loaded_rx_of_cells (m : Arm64.Memory) (a : BitVec 64) (b : BitVec 8)
    (h : m.cells a = some (some Arm64.Perm.rx, b)) :
    m.read8 a = b ∧ m.perm a = some Arm64.Perm.rx ∧ m.isLazyFree a = false := by
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem canWrite1_of_perm_eq {m1 m2 : Arm64.Memory} (a : BitVec 64)
    (hp : m2.perm a = m1.perm a) (h : m1.canWrite a 1 = true) :
    m2.canWrite a 1 = true := by
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm, hp] using h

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

/-! ## Caller Instruction Stepping & Copy Loop -/

private theorem exec_addSub_add_noflags (rd rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

private theorem exec_movz_64 (rd : Arm64.Reg) (imm16 : BitVec 16) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.moveWide .W64 .MOVZ rd imm16 0) s =
      (s.writeReg64 rd (imm16.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg]

private theorem exec_orr_mov_64 (rd rm : Arm64.Reg) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) s =
      (s.writeReg64 rd (s.readReg64 rm)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, State.writeReg, State.readReg]

private def mkArmStep (i : Arm64.Instr) (s : Arm64.State) :
    { s' : Arm64.State // s' = Arm64.execInstWithSvc Arm64.noSyscalls i s } := ⟨_, rfl⟩

private theorem exec_str_gpr_x64 (rn rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hev, Arm64.MemWidth.bytes, hcw, Arm64.Memory.writeSized]

private theorem addWithCarry64_sub1 (x : BitVec 64) :
    (Arm64.AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 ∧
    (Arm64.AddWithCarry64 x (~~~1#64) true).2.z = (x - 1#64 == 0#64) := by
  have h1 : (Arm64.AddWithCarry64 x (~~~1#64) true).1 = x - 1#64 := by
    unfold Arm64.AddWithCarry64; dsimp only
    apply BitVec.eq_of_toNat_eq
    have hx := x.isLt
    have hnot : ((~~~1#64 : BitVec 64).zeroExtend 65).toNat = 2 ^ 64 - 2 := rfl
    simp only [BitVec.truncate, BitVec.zeroExtend, ↓reduceIte]
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
      show (1#65 : BitVec 65).toNat = 1 from rfl, hnot,
      BitVec.toNat_setWidth, BitVec.toNat_sub,
      show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - 2 + x.toNat < 2 ^ 65),
      Nat.mod_eq_of_lt (by omega : 1 + (2 ^ 64 - 2 + x.toNat) < 2 ^ 65)]
    rw [show 1 + (2 ^ 64 - 2 + x.toNat) = 2 ^ 64 - 1 + x.toNat by omega]
  have h2 : (Arm64.AddWithCarry64 x (~~~1#64) true).2.z =
      ((Arm64.AddWithCarry64 x (~~~1#64) true).1 == 0#64) := rfl
  exact ⟨h1, h1 ▸ h2⟩

private theorem subs_x1_step (s : Arm64.State) :
    let s' := Arm64.execInstWithSvc Arm64.noSyscalls i12 s
    s'.pc = s.pc + 4#64 ∧
    s'.sp = s.sp ∧
    s'.status = s.status ∧
    s'.mem = s.mem ∧
    s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) - 1#64 ∧
    (∀ r : BitVec 5, r ≠ 1#5 → s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
    s'.pstate.z = (s.readReg64 (.gpr 1#5) - 1#64 == 0#64) := by
  have hdef : Arm64.execInstWithSvc Arm64.noSyscalls i12 s =
      ((s.writeReg64 (.gpr 1#5) (Arm64.AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~1#64) true).1).setPState
        (Arm64.AddWithCarry64 (s.readReg64 (.gpr 1#5)) (~~~1#64) true).2).advancePC := rfl
  obtain ⟨hres, hz⟩ := addWithCarry64_sub1 (s.readReg64 (.gpr 1#5))
  rw [hdef, hres]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [readReg64_advancePC]; change ((s.writeReg64 (.gpr 1#5) _).readReg64 (.gpr 1#5)) = _
    rw [writeReg64_readReg64_same _ 1#5 (by decide)]
  · intro r hr
    rw [readReg64_advancePC]; change ((s.writeReg64 (.gpr 1#5) _).readReg64 (.gpr r)) = _
    rw [writeReg64_readReg64_diff _ _ _ _ hr]
  · exact hz

/-- Scalar code and the pinned serial SHA preserve the platform state. -/
def preservedState (s : Arm64.State) := (s.vregs,s.fpsr,s.tpidrEl0)

private theorem fpSetPC (s : Arm64.State) (v : BitVec 64) :
    preservedState (s.setPC v) = preservedState s := rfl

structure LoopInv (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (k : Nat) (s : Arm64.State) : Prop where
  run : s.status = .Running
  fp : preservedState s = preservedState e.state
  pc : s.pc = e.base + 44#64
  sp : s.sp = sp0 - 144#64
  x0 : s.readReg64 (.gpr 0#5) = addr (a.bytes + ((a.byteCount m) - k))
  x1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 k
  x2 : s.readReg64 (.gpr 2#5) = addr a.digest
  x10 : s.readReg64 (.gpr 10#5) = sp0 - 104#64 + BitVec.ofNat 64 ((a.byteCount m) - k)
  x29 : s.readReg64 (.gpr 29#5) = sp0 - 144#64
  x30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s.mem.cells p = e.state.mem.cells p
  s0 : s.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5)
  s1 : s.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5)
  s2 : s.mem.read64 (sp0 - 128#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  s3 : s.mem.read64 (sp0 - 120#64) = 24#64
  s4 : s.mem.read64 (sp0 - 112#64) = BitVec.ofNat 64 (a.byteCount m)
  copied : ∀ j : Nat, j < (a.byteCount m) - k → s.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) = m (addr (a.bytes + j))

structure LoopPost (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (s : Arm64.State) : Prop where
  run : s.status = .Running
  fp : preservedState s = preservedState e.state
  pc : s.pc = e.base + 60#64
  sp : s.sp = sp0 - 144#64
  x2 : s.readReg64 (.gpr 2#5) = addr a.digest
  x29 : s.readReg64 (.gpr 29#5) = sp0 - 144#64
  x30 : s.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s.mem.cells p = e.state.mem.cells p
  s0 : s.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5)
  s1 : s.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5)
  s2 : s.mem.read64 (sp0 - 128#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  s3 : s.mem.read64 (sp0 - 120#64) = 24#64
  s4 : s.mem.read64 (sp0 - 112#64) = BitVec.ofNat 64 (a.byteCount m)
  copied : ∀ j : Nat, j < (a.byteCount m) → s.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) = m (addr (a.bytes + j))

private def loopIterEvents (base sp0 : BitVec 64) (a : Args) (idx : Nat) : List Event :=
  let srcAddr := addr (a.bytes + idx)
  let dstAddr := sp0 - 104#64 + BitVec.ofNat 64 idx
  let pc10 := base + 44#64
  let sp1 := sp0 - 144#64
  [ { pc := pc10, low := sp1, accesses := [⟨false, srcAddr, 1⟩], target := none },
    { pc := pc10 + 4#64, low := sp1, accesses := [⟨true, dstAddr, 1⟩], target := none },
    { pc := pc10 + 8#64, low := sp1, accesses := [], target := none },
    { pc := pc10 + 12#64, low := sp1, accesses := [], target := none } ]

private def loopStepEvents (base sp0 : BitVec 64) (a : Args) (n k : Nat) : List Event :=
  (List.range k).flatMap (fun off => loopIterEvents base sp0 a ((n - k) + off))

private theorem flatMap_length_4 {α : Type} (l : List α) (f : α → List Event)
    (hf : ∀ x, (f x).length = 4) : (l.flatMap f).length = 4 * l.length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [hf, ih]; omega

private theorem loopStepEvents_length (base sp0 : BitVec 64) (a : Args) (n k : Nat) :
    (loopStepEvents base sp0 a n k).length = 4 * k := by
  dsimp only [loopStepEvents, loopIterEvents]
  rw [flatMap_length_4 _ _ (fun _ => rfl), List.length_range]

private structure LoopMid (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (k' : Nat) (s s1 s2 : Arm64.State) : Prop where
  run2 : s2.status = .Running
  fp : preservedState s2 = preservedState e.state
  pc2 : s2.pc = e.base + 52#64
  sp2 : s2.sp = sp0 - 144#64
  x0_2 : s2.readReg64 (.gpr 0#5) = addr (a.bytes + ((a.byteCount m) - (k' + 1))) + 1#64
  x1_2 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (k' + 1)
  x2_2 : s2.readReg64 (.gpr 2#5) = addr a.digest
  x10_2 : s2.readReg64 (.gpr 10#5) = sp0 - 104#64 + BitVec.ofNat 64 ((a.byteCount m) - (k' + 1)) + 1#64
  x29_2 : s2.readReg64 (.gpr 29#5) = sp0 - 144#64
  x30_2 : s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  nv2 : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s2.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  perm2 : ∀ p, s2.mem.perm p = e.state.mem.perm p
  lazy2 : ∀ p, e.state.mem.isLazyFree p = false → s2.mem.isLazyFree p = false
  cells2 : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s2.mem.cells p = e.state.mem.cells p
  s0_2 : s2.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5)
  s1_2 : s2.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5)
  s2_2 : s2.mem.read64 (sp0 - 128#64) = BitVec.ofNat 64 ((a.byteCount m) + 24)
  s3_2 : s2.mem.read64 (sp0 - 120#64) = 24#64
  s4_2 : s2.mem.read64 (sp0 - 112#64) = BitVec.ofNat 64 (a.byteCount m)
  copied2 : ∀ j : Nat, j < ((a.byteCount m) - (k' + 1)) + 1 →
    s2.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) = m (addr (a.bytes + j))
  walk12 : ∀ (fFinal : Arm64.State) (evsTail : List Event),
    DWalk e.prog mkEvent 0 s2 fFinal evsTail →
    DWalk e.prog mkEvent 0 s fFinal
      ([ { pc := e.base + 44#64, low := sp0 - 144#64, accesses := [⟨false, addr (a.bytes + ((a.byteCount m) - (k' + 1))), 1⟩], target := none },
         { pc := e.base + 44#64 + 4#64, low := sp0 - 144#64, accesses := [⟨true, sp0 - 104#64 + BitVec.ofNat 64 ((a.byteCount m) - (k' + 1)), 1⟩], target := none } ] ++ evsTail)

private theorem copy_loop_s12
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (hspEq : e.state.sp = sp0) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hbytesFits : Fits a.bytes (a.byteCount m)) (hn96 : (a.byteCount m) ≤ 96)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true)
    (k' : Nat) (hk2 : k' + 1 ≤ (a.byteCount m)) (s : Arm64.State) (inv : LoopInv e sp0 a m (k' + 1) s) :
    ∃ s1 s2, LoopMid e sp0 a m k' s s1 s2 := by
    let idx := (a.byteCount m) - (k' + 1)
    let srcAddr := addr (a.bytes + idx)
    let dstAddr := sp0 - 104#64 + BitVec.ofNat 64 idx
    have hidxLt : idx < (a.byteCount m) := by omega
    have hsrcWithin : Within a.bytes (a.byteCount m) srcAddr := by
      unfold Within srcAddr addr
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hbytesFits; omega)]
      omega
    have hdstNat : dstAddr.toNat = sp0.toNat - 104 + idx := by
      have h1 : (sp0 - 104#64).toNat = sp0.toNat - 104 := bv_sub_toNat (by omega)
      dsimp only [dstAddr]; rw [bv_add_toNat (by rw [h1]; omega), h1]
    have hdstStk : stack e dstAddr :=
      stack_of_sub_range e hsb dstAddr (by rw [hspEq, hdstNat]; omega) (by rw [hspEq, hdstNat]; omega)
    have hcanReadSrc : s.mem.canRead srcAddr 1 = true :=
      canRead1_of_perm_eq srcAddr (inv.perm srcAddr) (inv.lazy srcAddr) (hreadPerm srcAddr hsrcWithin)
    have hcanWriteDst : s.mem.canWrite dstAddr 1 = true :=
      canWrite1_of_perm_eq dstAddr (inv.perm dstAddr) (hstkPerm dstAddr hdstStk).2
    have hsrcNotStk144 : ¬Within (sp0.toNat - 144) 144 srcAddr := fun h => by
      have h1 := h.1
      have h2 := h.2
      exact (hstkApart srcAddr (stack_of_sub_range e hsb srcAddr
        (by rw [hspEq]; omega) (by rw [hspEq]; omega))).2.1 hsrcWithin
    have hsrcRead : s.mem.read8 srcAddr = m srcAddr := by
      have hc := inv.cells srcAddr hsrcNotStk144
      have h8 : s.mem.read8 srcAddr = e.state.mem.read8 srcAddr := by simp [Arm64.Memory.read8, hc]
      exact h8.trans (hmem0 srcAddr)
    have hcl_s : e.prog.CodeLoaded s.mem :=
      callerLoaded_of_stack_preserved e s.mem htext hplaced hbaseEq hcl0
        (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom)
        (by rw [hspEq]; exact inv.cells)
    -- Step 1: i10 (ldrb w11, [x0], #1)
    have hf10 : e.prog.fetchMem s.mem s.pc = some i10 := by
      rw [hbaseEq, inv.pc]
      simpa using fetch_linked (shaOffset e) e.base s.mem (by simpa [hbaseEq] using hcl_s) ⟨11, by omega⟩ i10 (dec10 (shaOffset e))
    let s1 := Arm64.execInstWithSvc Arm64.noSyscalls i10 s
    have hs1_def : s1 = (((s.writeReg64 (.gpr 0#5) (srcAddr + 1#64)).writeReg .W32 (.gpr 11#5)
        ((s.mem.read8 srcAddr).zeroExtend 64)).advancePC) := by
      have hcanR : s.mem.canRead (s.readReg64 (.gpr 0#5)) 1 = true := by
        rw [inv.x0]; exact hcanReadSrc
      dsimp only [s1, i10]
      rw [exec_ldrb_post_gpr 11#5 0#5 1#64 s hcanR, inv.x0]
    have h10_run : s1.status = .Running := by rw [hs1_def]; exact inv.run
    have h10_pc : s1.pc = e.base + 48#64 := by
      rw [hs1_def, pc_advancePC]; simp [inv.pc]; bv_omega
    have h10_sp : s1.sp = sp0 - 144#64 := by rw [hs1_def]; exact inv.sp
    have h10_mem : s1.mem = s.mem := by rw [hs1_def]; rfl
    have h10_x1 : s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (k' + 1) := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact inv.x1
    have h10_x2 : s1.readReg64 (.gpr 2#5) = addr a.digest := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact inv.x2
    have h10_x0 : s1.readReg64 (.gpr 0#5) = srcAddr + 1#64 := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    have h10_x10 : s1.readReg64 (.gpr 10#5) = dstAddr := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      rw [inv.x10]
    have h10_x11_trunc : (s1.readReg64 (.gpr 11#5)).truncate 8 = m srcAddr := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_same _ _ (by decide), hsrcRead]
      apply BitVec.eq_of_getLsbD_eq; intro j hj; simp [hj]
    have h10_x29 : s1.readReg64 (.gpr 29#5) = sp0 - 144#64 := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact inv.x29
    have h10_x30 : s1.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs1_def, readReg64_advancePC]; simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact inv.x30
    have h10_nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s1.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
      intro r hr1 hr2
      have hr0 : BitVec.ofNat 5 r ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hr11 : BitVec.ofNat 5 r ≠ 11#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hs1_def, readReg64_advancePC]
      dsimp only [argReg] at *
      simp only [State.writeReg]
      rw [writeReg64_readReg64_diff _ _ _ _ hr11, writeReg64_readReg64_diff _ _ _ _ hr0]
      exact inv.nv r hr1 hr2
    have h10_ev : mkEvent i10 s =
        { pc := e.base + 44#64, low := sp0 - 144#64, accesses := [⟨false, srcAddr, 1⟩], target := none } := by
      simp [mkEvent, i10, dataAccesses, Arm64.evalAddrMode, inv.pc, inv.sp, inv.x0, srcAddr, idx,
        Arm64.MemWidth.bytes]
    -- Step 2: i11 (strb w11, [x10], #1)
    have hcl1 : e.prog.CodeLoaded s1.mem := by rw [h10_mem]; exact hcl_s
    have hf11 : e.prog.fetchMem s1.mem s1.pc = some i11 := by
      rw [hbaseEq, h10_pc]
      simpa using fetch_linked (shaOffset e) e.base s1.mem (by simpa [hbaseEq] using hcl1) ⟨12, by omega⟩ i11 (dec11 (shaOffset e))
    let s2 := Arm64.execInstWithSvc Arm64.noSyscalls i11 s1
    have hs2_def : s2 = (((s1.setMem (s1.mem.write8 dstAddr (m srcAddr))).writeReg64
        (.gpr 10#5) (dstAddr + 1#64)).advancePC) := by
      have hcanW : s1.mem.canWrite (s1.readReg64 (.gpr 10#5)) 1 = true := by
        rw [h10_mem, h10_x10]; exact hcanWriteDst
      dsimp only [s2, i11]
      rw [exec_strb_post_gpr 11#5 10#5 1#64 s1 hcanW, h10_x10, h10_x11_trunc]
    have h11_run : s2.status = .Running := by rw [hs2_def]; exact h10_run
    have h11_pc : s2.pc = e.base + 52#64 := by
      rw [hs2_def]; simp [State.advancePC, h10_pc]; bv_omega
    have h11_sp : s2.sp = sp0 - 144#64 := by rw [hs2_def]; exact h10_sp
    have h11_perm : ∀ p, s2.mem.perm p = e.state.mem.perm p := fun p => by
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, perm_write8, inv.perm p]
    have h11_lazy : ∀ p, e.state.mem.isLazyFree p = false → s2.mem.isLazyFree p = false := fun p hp => by
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem]; exact isLazyFree_write8_false _ _ _ _ (inv.lazy p hp)
    have h11_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s2.mem.cells p = e.state.mem.cells p := by
      intro p hp
      have hne : p ≠ dstAddr := fun heq => hp (by rw [heq]; unfold Within; rw [hdstNat]; omega)
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
      exact inv.cells p hp
    have h11_ev : mkEvent i11 s1 =
        { pc := e.base + 44#64 + 4#64, low := sp0 - 144#64, accesses := [⟨true, dstAddr, 1⟩], target := none } := by
      simp [mkEvent, i11, dataAccesses, Arm64.evalAddrMode, h10_pc, h10_sp, h10_x10,
        Arm64.MemWidth.bytes, dstAddr, idx]
      bv_omega
    have h4_s0 : s2.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5) := by
      rw [← inv.s0]; apply read64_of_cells_eq; intro j hj
      have hne : sp0 - 144#64 + BitVec.ofNat 64 j ≠ dstAddr := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by have := bv_sub_toNat (k := 144) (by omega : 144 ≤ sp0.toNat); rw [this]; omega),
            bv_sub_toNat (by omega), hdstNat] at ht; omega
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
    have h4_s1 : s2.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5) := by
      rw [← inv.s1]; apply read64_of_cells_eq; intro j hj
      have hne : sp0 - 136#64 + BitVec.ofNat 64 j ≠ dstAddr := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by have := bv_sub_toNat (k := 136) (by omega : 136 ≤ sp0.toNat); rw [this]; omega),
            bv_sub_toNat (by omega), hdstNat] at ht; omega
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
    have h4_s2 : s2.mem.read64 (sp0 - 128#64) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
      rw [← inv.s2]; apply read64_of_cells_eq; intro j hj
      have hne : sp0 - 128#64 + BitVec.ofNat 64 j ≠ dstAddr := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by have := bv_sub_toNat (k := 128) (by omega : 128 ≤ sp0.toNat); rw [this]; omega),
            bv_sub_toNat (by omega), hdstNat] at ht; omega
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
    have h4_s3 : s2.mem.read64 (sp0 - 120#64) = 24#64 := by
      rw [← inv.s3]; apply read64_of_cells_eq; intro j hj
      have hne : sp0 - 120#64 + BitVec.ofNat 64 j ≠ dstAddr := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by have := bv_sub_toNat (k := 120) (by omega : 120 ≤ sp0.toNat); rw [this]; omega),
            bv_sub_toNat (by omega), hdstNat] at ht; omega
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
    have h4_s4 : s2.mem.read64 (sp0 - 112#64) = BitVec.ofNat 64 (a.byteCount m) := by
      rw [← inv.s4]; apply read64_of_cells_eq; intro j hj
      have hne : sp0 - 112#64 + BitVec.ofNat 64 j ≠ dstAddr := by
        intro heq; have ht := congrArg BitVec.toNat heq
        rw [bv_add_toNat (by have := bv_sub_toNat (k := 112) (by omega : 112 ≤ sp0.toNat); rw [this]; omega),
            bv_sub_toNat (by omega), hdstNat] at ht; omega
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
      rw [h10_mem, cells_write8_ne _ _ _ _ hne]
    have h4_copied : ∀ j : Nat, j < idx + 1 →
        s2.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) = m (addr (a.bytes + j)) := by
      intro j hj
      rw [hs2_def]; simp only [State.advancePC, State.writeReg64, State.setMem, h10_mem]
      by_cases hjeq : j = idx
      · subst hjeq; exact read8_write8_eq _ _ _
      · have hne : sp0 - 104#64 + BitVec.ofNat 64 j ≠ dstAddr := by
          intro heq; have ht := congrArg BitVec.toNat heq
          have h104 : (sp0 - 104#64).toNat = sp0.toNat - 104 := bv_sub_toNat (by omega)
          rw [bv_add_toNat (by rw [h104]; omega), h104, hdstNat] at ht; omega
        rw [read8_write8_ne _ _ hne]
        exact inv.copied j (by omega)
    have h2_x2 : s2.readReg64 (.gpr 2#5) = addr a.digest := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact h10_x2
    have h2_x29 : s2.readReg64 (.gpr 29#5) = sp0 - 144#64 := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact h10_x29
    have h2_x30 : s2.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact h10_x30
    have h2_nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s2.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
      intro r hr1 hr2
      have hr10 : BitVec.ofNat 5 r ≠ 10#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [hs2_def, readReg64_advancePC]
      dsimp only [argReg] at *
      rw [writeReg64_readReg64_diff _ _ _ _ hr10]
      exact h10_nv r hr1 hr2
    have h2_x0 : s2.readReg64 (.gpr 0#5) = srcAddr + 1#64 := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact h10_x0
    have h2_x1 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (k' + 1) := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact h10_x1
    have h2_x10 : s2.readReg64 (.gpr 10#5) = dstAddr + 1#64 := by
      rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    exact ⟨s1, s2, h11_run, by rw [hs2_def,hs1_def];exact inv.fp, h11_pc, h11_sp, h2_x0, h2_x1, h2_x2, h2_x10, h2_x29, h2_x30,
      h2_nv, h11_perm, h11_lazy, h11_cells, h4_s0, h4_s1, h4_s2, h4_s3, h4_s4, h4_copied,
      fun fFinal evsTail hwTail => by
        have hw : DWalk e.prog mkEvent 0 s fFinal (mkEvent i10 s :: mkEvent i11 s1 :: evsTail) :=
          .step inv.run hf10 (by simp [i10, isReturn])
            (.step h10_run hf11 (by simp [i11, isReturn]) hwTail)
        rw [h10_ev, h11_ev] at hw
        exact hw⟩

private structure LoopStep3 (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (k' : Nat) (s s1 s2 s3 : Arm64.State) : Prop where
  mid : LoopMid e sp0 a m k' s s1 s2
  fp : preservedState s3 = preservedState e.state
  hf12 : e.prog.fetchMem s2.mem s2.pc = some i12
  run3 : s3.status = .Running
  pc3 : s3.pc = e.base + 56#64
  sp3 : s3.sp = sp0 - 144#64
  mem3 : s3.mem = s2.mem
  x0_3 : s3.readReg64 (.gpr 0#5) = addr (a.bytes + ((a.byteCount m) - (k' + 1))) + 1#64
  x1_3 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 k'
  x2_3 : s3.readReg64 (.gpr 2#5) = addr a.digest
  x10_3 : s3.readReg64 (.gpr 10#5) = sp0 - 104#64 + BitVec.ofNat 64 ((a.byteCount m) - (k' + 1)) + 1#64
  x29_3 : s3.readReg64 (.gpr 29#5) = sp0 - 144#64
  x30_3 : s3.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5)
  nv3 : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s3.readReg64 (argReg r) = e.state.readReg64 (argReg r)
  z3 : s3.pstate.z = (BitVec.ofNat 64 k' == 0#64)
  hf13 : e.prog.fetchMem s3.mem s3.pc = some i13
  ev12 : mkEvent i12 s2 = { pc := e.base + 44#64 + 8#64, low := sp0 - 144#64, accesses := [], target := none }
  ev13 : mkEvent i13 s3 = { pc := e.base + 44#64 + 12#64, low := sp0 - 144#64, accesses := [], target := none }

private theorem copy_loop_s3
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (hspEq : e.state.sp = sp0) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hbytesFits : Fits a.bytes (a.byteCount m)) (hn96 : (a.byteCount m) ≤ 96)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true)
    (k' : Nat) (hk2 : k' + 1 ≤ (a.byteCount m)) (s : Arm64.State) (inv : LoopInv e sp0 a m (k' + 1) s) :
    ∃ s1 s2 s3, s3 = Arm64.execInstWithSvc Arm64.noSyscalls i12 s2 ∧ LoopStep3 e sp0 a m k' s s1 s2 s3 := by
  obtain ⟨s1, s2, mid⟩ := copy_loop_s12 e sp0 a m hspEq htext hplaced hroom hsb
    hbytesFits hn96 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm k' hk2 s inv
  have hcl2 : e.prog.CodeLoaded s2.mem :=
    callerLoaded_of_stack_preserved e s2.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom) (by rw [hspEq]; exact mid.cells2)
  have hf12 : e.prog.fetchMem s2.mem s2.pc = some i12 := by
    rw [hbaseEq, mid.pc2]
    simpa using fetch_linked (shaOffset e) e.base s2.mem (by simpa [hbaseEq] using hcl2) ⟨13, by omega⟩ i12 (dec12 (shaOffset e))
  let s3 := Arm64.execInstWithSvc Arm64.noSyscalls i12 s2
  obtain ⟨h12_pc', h12_sp', h12_run', h12_mem', h12_x1', h12_other', h12_z'⟩ := subs_x1_step s2
  have h12_pc : s3.pc = e.base + 56#64 := by dsimp only [s3]; rw [h12_pc', mid.pc2]; bv_omega
  have h12_sp : s3.sp = sp0 - 144#64 := by dsimp only [s3]; rw [h12_sp', mid.sp2]
  have h12_run : s3.status = .Running := by dsimp only [s3]; rw [h12_run', mid.run2]
  have h12_mem : s3.mem = s2.mem := h12_mem'
  have h12_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 k' := by
    dsimp only [s3]; rw [h12_x1', mid.x1_2]; apply BitVec.eq_of_toNat_eq; bv_omega
  have h12_z : s3.pstate.z = (BitVec.ofNat 64 k' == 0#64) := by
    dsimp only [s3]; rw [h12_z', mid.x1_2, show BitVec.ofNat 64 (k' + 1) - 1#64 = BitVec.ofNat 64 k' from by
      apply BitVec.eq_of_toNat_eq; bv_omega]
  have hcl3 : e.prog.CodeLoaded s3.mem := by rw [h12_mem]; exact hcl2
  have hf13 : e.prog.fetchMem s3.mem s3.pc = some i13 := by
    rw [hbaseEq, h12_pc]
    simpa using fetch_linked (shaOffset e) e.base s3.mem (by simpa [hbaseEq] using hcl3) ⟨14, by omega⟩ i13 (dec13 (shaOffset e))
  have h12_ev : mkEvent i12 s2 = { pc := e.base + 44#64 + 8#64, low := sp0 - 144#64, accesses := [], target := none } := by
    simp [mkEvent, i12, dataAccesses, mid.pc2, mid.sp2]; bv_omega
  have h13_ev : mkEvent i13 s3 = { pc := e.base + 44#64 + 12#64, low := sp0 - 144#64, accesses := [], target := none } := by
    simp [mkEvent, i13, dataAccesses, h12_pc, h12_sp]; bv_omega
  refine ⟨s1, s2, s3, rfl, mid, mid.fp, hf12, h12_run, h12_pc, h12_sp, h12_mem, ?_, h12_x1, ?_, ?_, ?_, ?_, ?_, h12_z, hf13, h12_ev, h13_ev⟩
  · dsimp only [s3]; rw [h12_other' _ (by decide)]; exact mid.x0_2
  · dsimp only [s3]; rw [h12_other' _ (by decide)]; exact mid.x2_2
  · dsimp only [s3]; rw [h12_other' _ (by decide)]; exact mid.x10_2
  · dsimp only [s3]; rw [h12_other' _ (by decide)]; exact mid.x29_2
  · dsimp only [s3]; rw [h12_other' _ (by decide)]; exact mid.x30_2
  · intro r hr1 hr2
    have hr1' : BitVec.ofNat 5 r ≠ 1#5 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    dsimp only [s3, argReg] at *; rw [h12_other' _ hr1']; exact mid.nv2 r hr1 hr2

private theorem copy_loop_last
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (hspEq : e.state.sp = sp0) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hbytesFits : Fits a.bytes (a.byteCount m)) (hn96 : (a.byteCount m) ≤ 96)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true)
    (hk2 : 1 ≤ (a.byteCount m)) (s : Arm64.State) (inv : LoopInv e sp0 a m 1 s) :
    ∃ s4, LoopPost e sp0 a m s4 ∧
      ∀ (fFinal : Arm64.State) (evsTail : List Event),
        DWalk e.prog mkEvent 0 s4 fFinal evsTail →
        DWalk e.prog mkEvent 0 s fFinal (loopIterEvents e.base sp0 a ((a.byteCount m) - 1) ++ evsTail) := by
  obtain ⟨s1, s2, s3, hs3_eq, st⟩ := copy_loop_s3 e sp0 a m hspEq htext hplaced hroom hsb
    hbytesFits hn96 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm 0 hk2 s inv
  have hcond : Arm64.ConditionHolds .NE s3.pstate = false := by simp [Arm64.ConditionHolds, st.z3]
  let s4 := Arm64.execInstWithSvc Arm64.noSyscalls i13 s3
  have hs4_def : s4 = s3.advancePC := by dsimp only [s4, i13, Arm64.execInstWithSvc]; rw [hcond]; simp
  have hpost : LoopPost e sp0 a m s4 :=
    { run := by rw [hs4_def]; exact st.run3
      fp := by rw [hs4_def];exact st.fp
      pc := by rw [hs4_def]; simp [State.advancePC, st.pc3]; bv_omega
      sp := by rw [hs4_def]; exact st.sp3
      x2 := by rw [hs4_def, readReg64_advancePC]; exact st.x2_3
      x29 := by rw [hs4_def, readReg64_advancePC]; exact st.x29_3
      x30 := by rw [hs4_def, readReg64_advancePC]; exact st.x30_3
      nv := fun r hr1 hr2 => by rw [hs4_def, readReg64_advancePC]; exact st.nv3 r hr1 hr2
      perm := fun p => by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.perm2 p
      lazy := fun p hp => by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.lazy2 p hp
      cells := fun p hp => by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.cells2 p hp
      s0 := by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.s0_2
      s1 := by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.s1_2
      s2 := by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.s2_2
      s3 := by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.s3_2
      s4 := by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.s4_2
      copied := fun j hj => by rw [hs4_def, mem_advancePC, st.mem3]; exact st.mid.copied2 j (by omega) }
  refine ⟨s4, hpost, fun fFinal evsTail hwTail => ?_⟩
  have hw24 : DWalk e.prog mkEvent 0 s2 fFinal ([mkEvent i12 s2, mkEvent i13 s3] ++ evsTail) :=
    .step st.mid.run2 st.hf12 (by simp [i12, isReturn])
      (by rw [show e.prog.evalInst i12 s2 = s3 from by rw [hbaseEq]; exact hs3_eq.symm]
          exact .step st.run3 st.hf13 (by simp [i13, isReturn]) hwTail)
  rw [st.ev12, st.ev13] at hw24
  have hwStep := st.mid.walk12 fFinal _ hw24
  simpa [loopIterEvents] using hwStep

private theorem cbz_ne_taken (s : Arm64.State)
    (h : Arm64.ConditionHolds .NE s.pstate = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls i13 s = s.setPC (s.pc + 0xfffffffffffffff4#64) := by
  dsimp only [i13, Arm64.execInstWithSvc]
  rw [h]
  simp

private theorem status_setPC (s : Arm64.State) (v : BitVec 64) : (s.setPC v).status = s.status := rfl
private theorem pc_setPC (s : Arm64.State) (v : BitVec 64) : (s.setPC v).pc = v := rfl
private theorem sp_setPC (s : Arm64.State) (v : BitVec 64) : (s.setPC v).sp = s.sp := rfl

private theorem pc_loop_back_eq (base : BitVec 64) :
    (base + 56#64) + 0xfffffffffffffff4#64 = base + 44#64 := by
  rw [BitVec.add_assoc]
  exact congrArg (base + ·) (by decide : (56#64 + 0xfffffffffffffff4#64 : BitVec 64) = 44#64)

private theorem copy_loop_next_inv
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (m' : Nat) (hk2 : m' + 2 ≤ (a.byteCount m)) (s s1 s2 s3 s4 : Arm64.State)
    (st : LoopStep3 e sp0 a m (m' + 1) s s1 s2 s3)
    (hs4 : s4 = s3.setPC (s3.pc + 0xfffffffffffffff4#64)) :
    LoopInv e sp0 a m (m' + 1) s4 := by
  subst hs4
  have hksub : (a.byteCount m) - (m' + 1 + 1) + 1 = (a.byteCount m) - (m' + 1) := by omega
  have hpc4 : (s3.setPC (s3.pc + 0xfffffffffffffff4#64)).pc = e.base + 44#64 := by
    rw [pc_setPC, st.pc3, pc_loop_back_eq]
  have hx0_4 : (s3.setPC (s3.pc + 0xfffffffffffffff4#64)).readReg64 (.gpr 0#5) =
      addr (a.bytes + ((a.byteCount m) - (m' + 1))) := by
    rw [readReg64_setPC, st.x0_3, addr_add_nat_eq, Nat.add_assoc, hksub]
  have hx10_4 : (s3.setPC (s3.pc + 0xfffffffffffffff4#64)).readReg64 (.gpr 10#5) =
      sp0 - 104#64 + BitVec.ofNat 64 ((a.byteCount m) - (m' + 1)) := by
    rw [readReg64_setPC, st.x10_3, BitVec.add_assoc, ← BitVec.ofNat_add, hksub]
  exact
    { run := (status_setPC _ _).trans st.run3
      fp := (fpSetPC _ _).trans st.fp
      pc := hpc4
      sp := (sp_setPC _ _).trans st.sp3
      x0 := hx0_4
      x1 := (readReg64_setPC _ _ _).trans st.x1_3
      x2 := (readReg64_setPC _ _ _).trans st.x2_3
      x10 := hx10_4
      x29 := (readReg64_setPC _ _ _).trans st.x29_3
      x30 := (readReg64_setPC _ _ _).trans st.x30_3
      nv := fun r hr1 hr2 => (readReg64_setPC _ _ _).trans (st.nv3 r hr1 hr2)
      perm := fun p => by rw [mem_setPC, st.mem3]; exact st.mid.perm2 p
      lazy := fun p hp => by rw [mem_setPC, st.mem3]; exact st.mid.lazy2 p hp
      cells := fun p hp => by rw [mem_setPC, st.mem3]; exact st.mid.cells2 p hp
      s0 := by rw [mem_setPC, st.mem3]; exact st.mid.s0_2
      s1 := by rw [mem_setPC, st.mem3]; exact st.mid.s1_2
      s2 := by rw [mem_setPC, st.mem3]; exact st.mid.s2_2
      s3 := by rw [mem_setPC, st.mem3]; exact st.mid.s3_2
      s4 := by rw [mem_setPC, st.mem3]; exact st.mid.s4_2
      copied := fun j hj => by rw [mem_setPC, st.mem3]; exact st.mid.copied2 j (by omega) }

private theorem copy_loop_next
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (hspEq : e.state.sp = sp0) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hbytesFits : Fits a.bytes (a.byteCount m)) (hn96 : (a.byteCount m) ≤ 96)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true)
    (m' : Nat) (hk2 : m' + 2 ≤ (a.byteCount m)) (s : Arm64.State) (inv : LoopInv e sp0 a m (m' + 2) s) :
    ∃ s4, LoopInv e sp0 a m (m' + 1) s4 ∧
      ∀ (fFinal : Arm64.State) (evsTail : List Event),
        DWalk e.prog mkEvent 0 s4 fFinal evsTail →
        DWalk e.prog mkEvent 0 s fFinal (loopIterEvents e.base sp0 a ((a.byteCount m) - (m' + 2)) ++ evsTail) := by
  obtain ⟨s1, s2, s3, hs3_eq, st⟩ := copy_loop_s3 e sp0 a m hspEq htext hplaced hroom hsb
    hbytesFits hn96 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm (m' + 1) hk2 s inv
  have hkne : (BitVec.ofNat 64 (m' + 1) == 0#64) = false := by
    apply Bool.eq_false_iff.mpr; intro heq
    have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
    simp only [BitVec.toNat_ofNat] at ht
    rw [Nat.mod_eq_of_lt (by omega : m' + 1 < 2 ^ 64)] at ht
    omega
  have hcond : Arm64.ConditionHolds .NE s3.pstate = true := by simp [Arm64.ConditionHolds, st.z3, hkne]
  have hs4_exec := cbz_ne_taken s3 hcond
  have hinvNext := copy_loop_next_inv e sp0 a m m' hk2 s s1 s2 s3 _ st rfl
  refine ⟨s3.setPC (s3.pc + 0xfffffffffffffff4#64), hinvNext, fun fFinal evsTail hwTail => ?_⟩
  have hw24 : DWalk e.prog mkEvent 0 s2 fFinal ([mkEvent i12 s2, mkEvent i13 s3] ++ evsTail) :=
    .step st.mid.run2 st.hf12 (by simp [i12, isReturn])
      (by rw [show e.prog.evalInst i12 s2 = s3 from by rw [hbaseEq]; exact hs3_eq.symm]
          exact .step st.run3 st.hf13 (by simp [i13, isReturn])
            (by rw [show e.prog.evalInst i13 s3 = s3.setPC (s3.pc + 0xfffffffffffffff4#64) from by
                    rw [hbaseEq]; exact hs4_exec]
                exact hwTail))
  rw [st.ev12, st.ev13] at hw24
  have hwStep := st.mid.walk12 fFinal _ hw24
  simpa [loopIterEvents] using hwStep

private theorem copy_loop_step
    (e : Contract.Env) (sp0 : BitVec 64) (a : Args) (m : Lantern.Reference.Memory)
    (hspEq : e.state.sp = sp0) (htext : e.textBytes = shaOffset e + 896)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hbytesFits : Fits a.bytes (a.byteCount m)) (hn96 : (a.byteCount m) ≤ 96)
    (hmem0 : ∀ p, e.state.mem.read8 p = m p)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true)
    : ∀ (k : Nat), 1 ≤ k → k ≤ (a.byteCount m) → ∀ (s : Arm64.State), LoopInv e sp0 a m k s →
      ∃ sEnd, LoopPost e sp0 a m sEnd ∧
        ∀ (fFinal : Arm64.State) (evsTail : List Event),
          DWalk e.prog mkEvent 0 sEnd fFinal evsTail →
          DWalk e.prog mkEvent 0 s fFinal (loopStepEvents e.base sp0 a (a.byteCount m) k ++ evsTail) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ k' ih =>
    intro hk1 hk2 s inv
    cases k' with
    | zero =>
      obtain ⟨s4, hpost, hwrap1⟩ := copy_loop_last e sp0 a m hspEq htext hplaced hroom hsb
        hbytesFits hn96 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm hk2 s inv
      refine ⟨s4, hpost, fun fFinal evsTail hwTail => ?_⟩
      have hloop_eq : loopStepEvents e.base sp0 a (a.byteCount m) 1 = loopIterEvents e.base sp0 a ((a.byteCount m) - 1) := by
        simp [loopStepEvents, List.range_one]
      rw [hloop_eq]
      exact hwrap1 fFinal evsTail hwTail
    | succ m' =>
      obtain ⟨s4, hs4, hwrap1⟩ := copy_loop_next e sp0 a m hspEq htext hplaced hroom hsb
        hbytesFits hn96 hmem0 hcl0 hbaseEq hstkApart hstkPerm hreadPerm m' hk2 s inv
      obtain ⟨sEnd, hpost, hwrap2⟩ := ih (by omega) (by omega) s4 hs4
      refine ⟨sEnd, hpost, fun fFinal evsTail hwTail => ?_⟩
      have hloop_eq : loopStepEvents e.base sp0 a (a.byteCount m) (m' + 2) =
          loopIterEvents e.base sp0 a ((a.byteCount m) - (m' + 2)) ++ loopStepEvents e.base sp0 a (a.byteCount m) (m' + 1) := by
        dsimp only [loopStepEvents]
        rw [show m' + 2 = 1 + (m' + 1) from by omega, List.range_add, List.flatMap_append]
        simp only [List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.add_zero]
        rw [show 1 + (m' + 1) = m' + 1 + 1 from by omega, List.flatMap_map]
        congr 1
        have hfn : (fun off : Nat => loopIterEvents e.base sp0 a ((a.byteCount m) - (m' + 1 + 1) + (1 + off))) =
            (fun off : Nat => loopIterEvents e.base sp0 a ((a.byteCount m) - (m' + 1) + off)) := by
          funext off; rw [show (a.byteCount m) - (m' + 1 + 1) + (1 + off) = (a.byteCount m) - (m' + 1) + off from by omega]
        exact congrArg (fun f => List.flatMap f (List.range (m' + 1))) hfn
      rw [hloop_eq, List.append_assoc]
      exact hwrap1 fFinal _ (hwrap2 fFinal evsTail hwTail)

/-! ## Post-call and Mid-call Composition -/

private theorem eval_post_call (e : Contract.Env) (sp0 : BitVec 64) (_a : Args)
    (htext : e.textBytes = shaOffset e + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hspEq : e.state.sp = sp0) (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (halign : sp0.toNat % 16 = 0)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (outSha : Arm64.State)
    (hout_run : outSha.status = .Running)
    (hout_pc : outSha.pc = e.base + 72#64)
    (hout_sp : outSha.sp = sp0 - 144#64)
    (hout_nv : ∀ k, 19 ≤ k → k ≤ 28 → outSha.readReg64 (argReg k) = e.state.readReg64 (argReg k))
    (hout_x18 : outSha.readReg64 (argReg 18) = e.state.readReg64 (argReg 18))
    (hout_s0 : outSha.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5))
    (hout_s1 : outSha.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5))
    (hout_perm0 : ∀ p, Within (sp0.toNat - 144) 16 p →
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
      preservedState f = preservedState outSha ∧
      evsPost =
        [ { pc := e.base + 72#64, low := sp0 - 144#64, accesses := [], target := none },
          { pc := e.base + 76#64, low := sp0 - 144#64,
            accesses := [⟨false, sp0 - 144#64, 8⟩, ⟨false, sp0 - 136#64, 8⟩], target := none },
          { pc := e.base + 80#64, low := sp0, accesses := [], target := none } ] := by
  have hcl_out : e.prog.CodeLoaded outSha.mem := by
    rw [hbaseEq]
    apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
    intro i hi
    have hlen : (Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls).code.length = 84 := by
      change (Arm64.Program.ofWords e.base (linkedWords (shaOffset e))).code.length = 84
      rw [ofWords_code_length, linkedWords_length]
    have hbase_ofW : (Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls).base = e.base := rfl
    rw [hbase_ofW]
    have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
      rw [bv_add_toNat (by rw [htext] at hplaced; rw [hlen] at hi; omega)]
    exact hout_cellsImg _ ⟨by rw [hp]; omega, by rw [hp, htext]; rw [hlen] at hi; omega⟩
  -- i17: movz x0, #0
  have hf17 : e.prog.fetchMem outSha.mem outSha.pc = some i17 := by
    rw [hbaseEq, hout_pc]
    simpa using fetch_linked (shaOffset e) e.base outSha.mem (by simpa [hbaseEq] using hcl_out) ⟨18, by omega⟩ i17 (dec17 (shaOffset e))
  let s18 := Arm64.execInstWithSvc Arm64.noSyscalls i17 outSha
  have hs18_def : s18 = (outSha.writeReg64 (.gpr 0#5) 0#64).advancePC := by
    dsimp only [s18, i17]; rw [exec_movz_64]; rfl
  have h17_run : s18.status = .Running := by rw [hs18_def]; exact hout_run
  have h17_pc : s18.pc = e.base + 76#64 := by rw [hs18_def]; simp [State.advancePC, hout_pc]; bv_omega
  have h17_sp : s18.sp = sp0 - 144#64 := by rw [hs18_def]; exact hout_sp
  have h17_mem : s18.mem = outSha.mem := by rw [hs18_def]; rfl
  have h17_ev : mkEvent i17 outSha =
      { pc := e.base + 72#64, low := sp0 - 144#64, accesses := [], target := none } := by
    simp [mkEvent, i17, dataAccesses, hout_pc, hout_sp]
  -- i18: ldp x29, x30, [sp], #144
  have hcl18 : e.prog.CodeLoaded s18.mem := by rw [h17_mem]; exact hcl_out
  have hf18 : e.prog.fetchMem s18.mem s18.pc = some i18 := by
    rw [hbaseEq, h17_pc]
    simpa using fetch_linked (shaOffset e) e.base s18.mem (by simpa [hbaseEq] using hcl18) ⟨19, by omega⟩ i18 (dec18 (shaOffset e))
  have hsp1_aligned : s18.spAligned = true := by
    unfold Arm64.State.spAligned
    rw [h17_sp]
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    have hsub : (sp0 - 144#64).toNat = sp0.toNat - 144 := bv_sub_toNat (by omega)
    change ((sp0 - 144#64).toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsub]; omega
  have hcanR_s0 : outSha.mem.canRead (sp0 - 144#64) 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hw : Within (sp0.toNat - 144) 16 (sp0 - 144#64 + BitVec.ofNat 64 j) := by
      unfold Within; rw [bv_add_toNat (by have := bv_sub_toNat (k := 144) (by omega : 144 ≤ sp0.toNat); rw [this]; omega),
        bv_sub_toNat (by omega)]; omega
    have hstk : stack e (sp0 - 144#64 + BitVec.ofNat 64 j) :=
      stack_of_sub_range e hsb _ (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk).1
  have hcanR_s1 : outSha.mem.canRead (sp0 - 144#64 + 8#64) 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hadd : sp0 - 144#64 + 8#64 + BitVec.ofNat 64 j = sp0 - 144#64 + BitVec.ofNat 64 (8 + j) := by bv_omega
    rw [hadd]
    have hw : Within (sp0.toNat - 144) 16 (sp0 - 144#64 + BitVec.ofNat 64 (8 + j)) := by
      unfold Within; rw [bv_add_toNat (by have := bv_sub_toNat (k := 144) (by omega : 144 ≤ sp0.toNat); rw [this]; omega),
        bv_sub_toNat (by omega)]; omega
    have hstk : stack e (sp0 - 144#64 + BitVec.ofNat 64 (8 + j)) :=
      stack_of_sub_range e hsb _ (by rw [hspEq]; have := hw.1; omega) (by rw [hspEq]; have := hw.2; omega)
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk).1
  let s19 := Arm64.execInstWithSvc Arm64.noSyscalls i18 s18
  have hs19_def : s19 = ((((s18.writeReg64 .sp sp0).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).advancePC) := by
    have hcr1 : s18.mem.canRead s18.sp 8 = true := by rw [h17_mem, h17_sp]; exact hcanR_s0
    have hcr2 : s18.mem.canRead (s18.sp + 8#64) 8 = true := by rw [h17_mem, h17_sp]; exact hcanR_s1
    dsimp only [s19, i18]
    rw [exec_ldp_sp_post_x64 29#5 30#5 0x90#64 s18 hsp1_aligned hcr1 hcr2,
      h17_mem, h17_sp, hout_s0, show sp0 - 144#64 + 8#64 = sp0 - 136#64 from by bv_omega,
      hout_s1, show sp0 - 144#64 + 0x90#64 = sp0 from by bv_omega]
  have h18_run : s19.status = .Running := by rw [hs19_def]; exact h17_run
  have h18_pc : s19.pc = e.base + 80#64 := by rw [hs19_def, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, h17_pc]; bv_omega
  have h18_sp : s19.sp = sp0 := by
    rw [hs19_def, sp_advancePC]
    simp [State.writeReg64, RegFile.write]
  have h18_mem : s19.mem = outSha.mem := by rw [hs19_def]; rw [← h17_mem]; rfl
  have h18_ev : mkEvent i18 s18 =
      { pc := e.base + 76#64, low := sp0 - 144#64,
        accesses := [⟨false, sp0 - 144#64, 8⟩, ⟨false, sp0 - 136#64, 8⟩], target := none } := by
    simp [mkEvent, i18, dataAccesses, Arm64.evalAddrMode, h17_pc, h17_sp, Arm64.MemWidth.bytes]
    bv_omega
  -- i19: ret x30
  have hcl19 : e.prog.CodeLoaded s19.mem := by rw [h18_mem]; exact hcl_out
  have hf19 : e.prog.fetchMem s19.mem s19.pc = some i19 := by
    rw [hbaseEq, h18_pc]
    simpa using fetch_linked (shaOffset e) e.base s19.mem (by simpa [hbaseEq] using hcl19) ⟨20, by omega⟩ i19 (dec19 (shaOffset e))
  let f := Arm64.execInstWithSvc Arm64.noSyscalls i19 s19
  have hf_def : f = s19.setPC (e.state.readReg64 (.gpr 30#5)) := by
    dsimp only [f, i19, Arm64.execInstWithSvc]
    have hx30 : s19.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
      rw [hs19_def, readReg64_advancePC]
      exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hx30]
  have h19_ev : mkEvent i19 s19 =
      { pc := e.base + 80#64, low := sp0, accesses := [], target := none } := by
    simp [mkEvent, i19, dataAccesses, h18_pc, h18_sp]
  have hwLast : DWalk e.prog mkEvent 0 s19 f [mkEvent i19 s19] := by
    have hf_eval : e.prog.evalInst i19 s19 = f := rfl
    rw [← hf_eval]
    exact DWalk.last h18_run hf19 rfl (by rw [hf_eval, hf_def]; exact h18_run)
  have hwPost : DWalk e.prog mkEvent 0 outSha f [mkEvent i17 outSha, mkEvent i18 s18, mkEvent i19 s19] :=
    .step hout_run hf17 (by simp [i17, isReturn])
      (.step h17_run hf18 (by simp [i18, isReturn]) hwLast)
  rw [h17_ev, h18_ev, h19_ev] at hwPost
  refine ⟨f, _, hwPost, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hf_def,hs19_def,hs18_def];rfl, rfl⟩
  · rw [hf_def]; rfl
  · rw [hf_def]; exact h18_sp
  · rw [hf_def]; exact h18_run
  · rw [hf_def, readReg64_setPC, hs19_def, readReg64_advancePC]
    change (((s18.writeReg64 .sp sp0).writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = 0#64
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp, hs18_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  · intro k hk1 hk2
    rw [hf_def, readReg64_setPC, hs19_def, readReg64_advancePC]
    dsimp only [argReg] at *
    by_cases hk29 : k = 29
    · subst hk29; rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hne0 : BitVec.ofNat 5 k ≠ 0#5 := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [writeReg64_readReg64_diff _ _ _ _ hne30, writeReg64_readReg64_diff _ _ _ _ hne29,
        readReg64_writeReg64_sp, hs18_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne0]
      exact hout_nv k hk1 (by omega)
  · rw [hf_def, readReg64_setPC, hs19_def, readReg64_advancePC]
    dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp, hs18_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact hout_x18
  · rw [hf_def]; exact h18_mem

private theorem bytesAt_get!_local (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[k]'(by simp [hk]) = byteAt m (a + k)
  simp

private theorem eval_mid_call (e : Contract.Env) (sp0 : BitVec 64) (a : Args)
    (m : Lantern.Reference.Memory)
    (halign : sp0.toNat % 16 = 0) (hspEq : e.state.sp = sp0)
    (htext : e.textBytes = shaOffset e + 896) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hroom : 560 ≤ sp0.toNat) (hsb : e.stackBytes = 560)
    (hn96 : (a.byteCount m) ≤ 96) (hdig8 : a.digest % 8 = 0) (hdigFits : Fits a.digest 32)
    (hcl0 : e.prog.CodeLoaded e.state.mem) (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords (shaOffset e)) [] Arm64.noSyscalls)
    (hshaCl0 : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded e.state.mem)
    (hcallerFit : 84 ≤ shaOffset e)
    (hbranch : decode (linkedArr (shaOffset e))[17]! = some (i16 e))
    (hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p)
    (hdatApart : ∀ p, Within a.digest 32 p → ¬image e p)
    (hstkPerm : ∀ p, stack e p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (hwrtPerm : ∀ p, Within a.digest 32 p → e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true)
    (sEnd : Arm64.State) (hpost : LoopPost e sp0 a m sEnd) :
    ∃ f evsMid evsSha evsPost outSha obsActual sSha,
      DWalk e.prog mkEvent 0 sEnd f (evsMid ++ evsSha ++ evsPost) ∧
      preservedState f = preservedState e.state ∧
      evsMid =
        [ { pc := e.base + 60#64, low := sp0 - 144#64, accesses := [], target := none },
          { pc := e.base + 64#64, low := sp0 - 144#64, accesses := [], target := none },
          { pc := e.base + 68#64, low := sp0 - 144#64, accesses := [], target := some (shaAddress e) } ] ∧
      evsSha = obsActual.map obsToEvent ∧
      evsSha.length ≤ 512 + 4000 * (((a.byteCount m) + 8) / 64 + 1) ∧
      evsPost =
        [ { pc := e.base + 72#64, low := sp0 - 144#64, accesses := [], target := none },
          { pc := e.base + 76#64, low := sp0 - 144#64,
            accesses := [⟨false, sp0 - 144#64, 8⟩, ⟨false, sp0 - 136#64, 8⟩], target := none },
          { pc := e.base + 80#64, low := sp0, accesses := [], target := none } ] ∧
      f.pc = e.state.readReg64 (argReg 30) ∧
      f.sp = sp0 ∧
      f.status = .Running ∧
      f.readReg64 (argReg 0) = 0#64 ∧
      (∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = e.state.readReg64 (argReg k)) ∧
      f.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) ∧
      HoldsBytes (fun p => f.mem.read8 p) a.digest (sha256Digest m a) ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → f.mem.cells p = e.state.mem.cells p) ∧
      (∀ ev ∈ evsSha, ev.target = none ∧
        (∀ acc ∈ ev.accesses, ∀ i, i < acc.bytes →
          if acc.write then
            Within a.digest 32 (acc.address + BitVec.ofNat 64 i) ∨
            stack e (acc.address + BitVec.ofNat 64 i)
          else
            stack e (acc.address + BitVec.ofNat 64 i) ∨
            image e (acc.address + BitVec.ofNat 64 i)) ∧
        (sp0 - ev.low).toNat ≤ 560) ∧
      Crypto.ARM64.Imported.CallInputs (shaAddress e) sSha (bytesAt m a.bytes (a.byteCount m)) ∧
      Crypto.ARM64.Imported.SamePublicCall sSha sSha ∧
      sSha.pc = shaAddress e ∧
      sSha.sp = sp0 - 144#64 ∧
      sSha.readReg64 .x0 = sp0 - 128#64 ∧
      sSha.readReg64 .x1 = addr a.digest ∧
      sSha.readReg64 .x30 = e.base + 72#64 ∧
      sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
      Crypto.ARM64.Imported.runWordsObserved
        (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.bytes (a.byteCount m)).size)) sSha =
        some (outSha, obsActual) := by
  let shaBase := shaAddress e
  have hcl_end : e.prog.CodeLoaded sEnd.mem :=
    callerLoaded_of_stack_preserved e sEnd.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom)
      (by rw [hspEq]; exact hpost.cells)
  -- i14: add x0, sp, #16
  have hf14 : e.prog.fetchMem sEnd.mem sEnd.pc = some i14 := by
    rw [hbaseEq, hpost.pc]
    simpa using fetch_linked (shaOffset e) e.base sEnd.mem (by simpa [hbaseEq] using hcl_end) ⟨15, by omega⟩ i14 (dec14 (shaOffset e))
  let s15 := Arm64.execInstWithSvc Arm64.noSyscalls i14 sEnd
  have hs15_def : s15 = (sEnd.writeReg64 (.gpr 0#5) (sp0 - 128#64)).advancePC := by
    dsimp only [s15, i14]; rw [exec_addSub_add_noflags]; simp [State.readReg64, hpost.sp]
    congr 2; bv_omega
  have h14_run : s15.status = .Running := by rw [hs15_def]; exact hpost.run
  have h14_pc : s15.pc = e.base + 64#64 := by rw [hs15_def]; simp [State.advancePC, hpost.pc]; bv_omega
  have h14_sp : s15.sp = sp0 - 144#64 := by rw [hs15_def]; exact hpost.sp
  have h14_mem : s15.mem = sEnd.mem := by rw [hs15_def]; rfl
  have h14_ev : mkEvent i14 sEnd =
      { pc := e.base + 60#64, low := sp0 - 144#64, accesses := [], target := none } := by
    simp [mkEvent, i14, dataAccesses, hpost.pc, hpost.sp]
  -- i15: mov x1, x2
  have hcl15 : e.prog.CodeLoaded s15.mem := by rw [h14_mem]; exact hcl_end
  have hf15 : e.prog.fetchMem s15.mem s15.pc = some i15 := by
    rw [hbaseEq, h14_pc]
    simpa using fetch_linked (shaOffset e) e.base s15.mem (by simpa [hbaseEq] using hcl15) ⟨16, by omega⟩ i15 (dec15 (shaOffset e))
  let s16 := Arm64.execInstWithSvc Arm64.noSyscalls i15 s15
  have hs16_def : s16 = (s15.writeReg64 (.gpr 1#5) (addr a.digest)).advancePC := by
    dsimp only [s16, i15]; rw [exec_orr_mov_64]
    have hx2 : s15.readReg64 (.gpr 2#5) = addr a.digest := by
      rw [hs15_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hpost.x2
    rw [hx2]
  have h15_run : s16.status = .Running := by rw [hs16_def]; exact h14_run
  have h15_pc : s16.pc = e.base + 68#64 := by rw [hs16_def]; simp [State.advancePC, h14_pc]; bv_omega
  have h15_sp : s16.sp = sp0 - 144#64 := by rw [hs16_def]; exact h14_sp
  have h15_mem : s16.mem = sEnd.mem := by rw [hs16_def]; rw [← h14_mem]; rfl
  have h15_ev : mkEvent i15 s15 =
      { pc := e.base + 64#64, low := sp0 - 144#64, accesses := [], target := none } := by
    simp [mkEvent, i15, dataAccesses, h14_pc, h14_sp]
  -- i16: bl shaBase
  have hcl16 : e.prog.CodeLoaded s16.mem := by rw [h15_mem]; exact hcl_end
  have hf16 : e.prog.fetchMem s16.mem s16.pc = some (i16 e) := by
    rw [hbaseEq, h15_pc]
    simpa using fetch_linked (shaOffset e) e.base s16.mem (by simpa [hbaseEq] using hcl16) ⟨17, by omega⟩ (i16 e) hbranch
  let sSha := Arm64.execInstWithSvc Arm64.noSyscalls (i16 e) s16
  have hsSha_def : sSha = (s16.writeReg64 (.gpr 30#5) (e.base + 72#64)).setPC shaBase := by
    dsimp only [sSha, i16, Arm64.execInstWithSvc, Arm64.Reg.lr]
    rw [h15_pc, show e.base + 68#64 + 4#64 = e.base + 72#64 from by bv_omega,
      show e.base + 68#64 + BitVec.ofNat 64 (shaOffset e - 68) = shaBase from by
        dsimp only [shaBase, shaAddress]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [show 68 + (shaOffset e - 68) = shaOffset e by omega]]
  have h16_ev : mkEvent (i16 e) s16 =
      { pc := e.base + 68#64, low := sp0 - 144#64, accesses := [], target := some shaBase } := by
    simp [mkEvent, i16, dataAccesses, h15_pc, h15_sp]
    dsimp only [shaBase, shaAddress]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show 68 + (shaOffset e - 68) = shaOffset e by omega]
  -- Properties of sSha
  have hsSha_run : sSha.status = .Running := by rw [hsSha_def]; exact h15_run
  have hsSha_pc : sSha.pc = shaBase := by rw [hsSha_def]; rfl
  have hsSha_sp : sSha.sp = sp0 - 144#64 := by rw [hsSha_def]; exact h15_sp
  have hsSha_mem : sSha.mem = sEnd.mem := by rw [hsSha_def]; rw [← h15_mem]; rfl
  have hsSha_x0 : sSha.readReg64 .x0 = sp0 - 128#64 := by
    rw [hsSha_def, readReg64_setPC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_def, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), hs15_def, readReg64_advancePC,
      writeReg64_readReg64_same _ _ (by decide)]
  have hsSha_x1 : sSha.readReg64 .x1 = addr a.digest := by
    rw [hsSha_def, readReg64_setPC]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_def, readReg64_advancePC,
      writeReg64_readReg64_same _ _ (by decide)]
  have hsSha_x30 : sSha.readReg64 .x30 = e.base + 72#64 := by
    rw [hsSha_def, readReg64_setPC]; change ((s16.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5)) = _
    exact writeReg64_readReg64_same _ 30#5 (by decide) _
  have hsSha_shaCl : (Crypto.ARM64.Imported.program shaBase).CodeLoaded sSha.mem := by
    rw [hsSha_mem]
    exact shaLoaded_of_stack_preserved e sEnd.mem htext hplaced hshaCl0
      (fun p hp => (hstkApart p hp).1) hsb (by rw [hspEq]; exact hroom)
      (by rw [hspEq]; exact hpost.cells)
  -- Set up CallerEntry & PermissionViewInputs
  let inAddr := sp0.toNat - 128
  let mSha : Lantern.Reference.Memory := fun p => sSha.mem.read8 p
  have hinAddr_eq : addr inAddr = sp0 - 128#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [bv_sub_toNat (by omega)]
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [inAddr]; omega)]
  have h128_eq : ∀ j : Nat, addr (inAddr + j) = sp0 - 128#64 + BitVec.ofNat 64 j := fun j => by
    rw [← addr_add_nat_eq, hinAddr_eq]
  have h104_eq : ∀ j : Nat, addr (inAddr + 24 + j) = sp0 - 104#64 + BitVec.ofNat 64 j := fun j => by
    rw [Nat.add_assoc, h128_eq (24 + j), BitVec.ofNat_add, ← BitVec.add_assoc,
      show sp0 - 128#64 + 24#64 = sp0 - 104#64 from by bv_omega]
  have hs2_val : sSha.mem.read64 (addr inAddr) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    rw [hinAddr_eq, hsSha_mem]; exact hpost.s2
  have hs3_val : sSha.mem.read64 (addr (inAddr + 8)) = 24#64 := by
    rw [h128_eq 8, hsSha_mem, show sp0 - 128#64 + 8#64 = sp0 - 120#64 from by bv_omega]; exact hpost.s3
  have hs4_val : sSha.mem.read64 (addr (inAddr + 16)) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [h128_eq 16, hsSha_mem, show sp0 - 128#64 + 16#64 = sp0 - 112#64 from by bv_omega]; exact hpost.s4
  have hmSha_u64 : ∀ off val, sSha.mem.read64 (addr (inAddr + off)) = BitVec.ofNat 64 val →
      val < 2 ^ 64 → u64At mSha (inAddr + off) = val := by
    intro off val hread hlt
    have h1 := read64_toNat_eq_u64At sSha.mem mSha (fun _ => rfl) (inAddr + off)
    rw [hread, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h1
    exact h1.symm
  have hListSz : listSize mSha inAddr = (a.byteCount m) + 24 := by
    have h := hmSha_u64 0 ((a.byteCount m) + 24) (by rw [Nat.add_zero]; exact hs2_val) (by omega)
    dsimp only [listSize]; rwa [Nat.add_zero] at h
  have hListOff : listOffset mSha inAddr = 24 := hmSha_u64 8 24 hs3_val (by omega)
  have hListCnt : listCount mSha inAddr = (a.byteCount m) := hmSha_u64 16 (a.byteCount m) hs4_val (by omega)
  have hhdr : ByteListHeader mSha inAddr :=
    ⟨by dsimp [inAddr]; omega, by rw [hListOff], by rw [hListOff],
     by rw [hListOff, hListCnt, hListSz]; omega,
     by unfold Fits; rw [hListSz]; dsimp [inAddr]; omega⟩
  have hwf : (byteListAt mSha inAddr).WellFormed := byteListAt_wellFormed mSha inAddr hhdr
  have hbytesSz : (byteListAt mSha inAddr).bytes.size = (a.byteCount m) := by
    rw [byteListAt_bytes, byteListBytes, bytesAt_size, hListCnt]
  have hbytesEq : (byteListAt mSha inAddr).bytes = bytesAt m a.bytes (a.byteCount m) := by
    rw [byteListAt_bytes, byteListBytes, hListOff, hListCnt]
    apply ByteArray.ext; apply Array.ext
    · simp [bytesAt_size]
    · intro j hj1 hj2
      have hj : j < (a.byteCount m) := by simpa [bytesAt_size] using hj1
      change (bytesAt mSha (inAddr + 24) (a.byteCount m))[j]'(by rw [bytesAt_size]; exact hj) =
        (bytesAt m a.bytes (a.byteCount m))[j]'(by rw [bytesAt_size]; exact hj)
      rw [bytesAt_getElem _ _ _ _ hj, bytesAt_getElem _ _ _ _ hj]
      have hm1 : mSha (addr (inAddr + 24 + j)) = sSha.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) := by
        dsimp only [mSha]; rw [h104_eq j]
      have hm2 : sSha.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 j) = m (addr (a.bytes + j)) := by
        rw [hsSha_mem]; exact hpost.copied j hj
      exact UInt8.eq_of_toBitVec_eq (hm1.trans hm2)
  have hsp1_nat : sSha.sp.toNat = sp0.toNat - 144 := by rw [hsSha_sp, bv_sub_toNat (by omega)]
  have hsha_nat : shaBase.toNat = e.base.toNat + shaOffset e := by
    have hfit : e.base.toNat + shaOffset e < 2 ^ 64 := by omega
    exact bv_add_toNat hfit
  have hdigNat : (addr a.digest).toNat = a.digest := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hdigFits; omega)]
  have hin_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha (24 + (a.byteCount m))) := by
    intro p ⟨ho, hi⟩
    have hdig : Within a.digest 32 p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
      rw [hsSha_x0, bv_sub_toNat (by omega)] at hi
      exact stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    exact (hstkApart p hstk).2.2 hdig
  have hstk_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerStack sSha) := by
    intro p ⟨ho, hs⟩
    have hdig : Within a.digest 32 p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
      rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
        bv_sub_toNat (by omega)] at hs
      exact stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    exact (hstkApart p hstk).2.2 hdig
  have hout_disj_img : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨ho, hi⟩
    have hdig : Within a.digest 32 p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact ho
    exact hdatApart p hdig (shaBase_image e htext hplaced p hi)
  have hstk_disj_in : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha (24 + (a.byteCount m))) := by
    intro p ⟨hs, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
    dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
    rw [hsSha_x0, bv_sub_toNat (by omega)] at hi
    rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
      bv_sub_toNat (by omega)] at hs
    omega
  have hstk_disj_img : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨hs, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
    rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
      bv_sub_toNat (by omega)] at hs
    exact (hstkApart p (stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega))).1
      (shaBase_image e htext hplaced p hi)
  have hInR : ∀ p, (Crypto.ARM64.Imported.callerInput sSha (24 + (a.byteCount m))).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_x0, bv_sub_toNat (by omega)] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canRead1_of_perm_eq p (hpost.perm p) (hpost.lazy p) (hstkPerm p hstk).1
  have hStkR : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
      bv_sub_toNat (by omega)] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canRead1_of_perm_eq p (hpost.perm p) (hpost.lazy p) (hstkPerm p hstk).1
  have hStkW : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [bv_sub_toNat (by rw [hsSha_sp, bv_sub_toNat (by omega)]; omega), hsSha_sp,
      bv_sub_toNat (by omega)] at hp
    have hstk := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    rw [hsSha_mem]
    exact canWrite1_of_perm_eq p (hpost.perm p) (hstkPerm p hstk).2
  have hOutW : ∀ p, (Crypto.ARM64.Imported.callerOutput sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_x1, hdigNat] at hp
    rw [hsSha_mem]
    exact canWrite1_of_perm_eq p (hpost.perm p) (hwrtPerm p hp).2
  have hentrySha : Crypto.ARM64.Imported.CallerEntry shaBase sSha (byteListAt mSha inAddr) (24 + (a.byteCount m)) :=
    { layout := hwf
      size64 := by rw [byteListAt_size, hListSz]; omega
      accessible := by rw [byteListAt_size, hListSz]; omega
      headerFits := by omega
      length := by rw [hbytesSz]; omega
      messageAligned := by rw [hsSha_x0, bv_sub_toNat (by omega)]; omega
      digestAligned := by rw [hsSha_x1, hdigNat]; exact hdig8
      stackAligned := by rw [hsp1_nat]; omega
      stackAvailable := by rw [hsp1_nat]; omega
      inputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerInput]; rw [hsSha_x0, bv_sub_toNat (by omega)]; omega
      outputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerOutput]; rw [hsSha_x1, hdigNat]; unfold Fits at hdigFits; exact hdigFits
      stackValid := by
        dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack]
        rw [bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
      imageValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerImage]; rw [hsha_nat]; omega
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
            addr (inAddr + (24 + i.val)) := by
          rw [hsSha_x0, ← hinAddr_eq, ← addr_add_nat_eq, byteListAt_offset, hListOff]
        rw [hadd]
        have hi : i.val < (a.byteCount m) := by simpa [hbytesSz] using i.isLt
        have hm1 : sSha.mem.read8 (addr (inAddr + (24 + i.val))) = sSha.mem.read8 (sp0 - 104#64 + BitVec.ofNat 64 i.val) := by
          rw [← h104_eq i.val, Nat.add_assoc]
        have h1 : (byteListAt mSha inAddr).bytes.get! i.val = byteAt m (a.bytes + i.val) := by
          rw [congrArg (fun b : ByteArray => b.get! i.val) hbytesEq]; exact bytesAt_get!_local m a.bytes (a.byteCount m) i.val hi
        rw [hm1, hsSha_mem, hpost.copied i.val hi, h1]; rfl
      pc := hsSha_pc
      running := hsSha_run
      loaded := hsSha_shaCl }
  -- Call CryptoCall.sha256_call
  have hfetch_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.fetchMem u.mem u.pc = some i := fun u i hf => by
    rw [hbaseEq, fetchMem_ofWords_eq e.base shaBase (linkedWords (shaOffset e)) Crypto.ARM64.imageWords.toList
      [] [("crypto_sha256", shaBase)] Arm64.noSyscalls Arm64.noSyscalls]
    exact hf
  have heval_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.evalInst i u = (Crypto.ARM64.Imported.program shaBase).evalInst i u := fun u i _ => by
    rw [hbaseEq]; rfl
  obtain ⟨outSha, evsSha, resSha⟩ := sha256_call hfetch_lift heval_lift hsSha_x1 (by rw [← byteListAt_bytes, hbytesSz]; omega) hentrySha
  -- Extract observations via whole_call_sha256_staticPath + sha256_logical_safe + sha256_observations_equal
  have ciActual : Crypto.ARM64.Imported.CallInputs shaBase sSha (bytesAt m a.bytes (a.byteCount m)) := by
    rw [← hbytesEq]; exact Crypto.ARM64.Imported.caller_entry_inputs _ _ _ _ hentrySha
  obtain ⟨out2, exec2, path2, stableSha, _, _, _, _, hrun2, _⟩ :=
    Crypto.ARM64.Imported.whole_call_sha256_staticPath shaBase sSha (bytesAt m a.bytes (a.byteCount m)) ciActual
  obtain ⟨obsActual, hobsActual⟩ :=
    Crypto.ARM64.Imported.runWords_observed _ sSha out2 exec2
  have hwalk2_raw : DWalk (Crypto.ARM64.Imported.program shaBase) mkEvent 0 sSha out2 (obsActual.map obsToEvent) :=
    dwalk_of_runWordsObserved shaBase
      (Crypto.ARM64.Imported.wholeCallBeforeReturnCode (BitVec.ofNat 64 (bytesAt m a.bytes (a.byteCount m)).size))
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
  have hpvEntry : Crypto.ARM64.Imported.PermissionViewInputs shaBase sSha (byteListAt mSha inAddr) (24 + (a.byteCount m)) authSha :=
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
          bv_add_toNat (by rw [hsSha_x0, bv_sub_toNat (by omega)]; omega)] at hp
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
    Crypto.ARM64.Imported.sha256_logical_safe shaBase sSha (byteListAt mSha inAddr) (24 + (a.byteCount m)) authSha hpvEntry
  have ciLog := Crypto.ARM64.Imported.permission_view_inputs shaBase sSha (byteListAt mSha inAddr) (24 + (a.byteCount m)) authSha hpvEntry
  have hpubSelf : Crypto.ARM64.Imported.SamePublicCall sSha (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha inAddr)) :=
    { input := rfl, output := rfl, stack := rfl, link := rfl,
      offset := by rw [Crypto.ARM64.Imported.logicalState, Crypto.ARM64.Imported.logicalMemory_read64]; rfl }
  obtain ⟨hobs_eq_log, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal shaBase sSha
      (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha inAddr))
      (bytesAt m a.bytes (a.byteCount m)) (byteListAt mSha inAddr).bytes
      ciActual ciLog hpubSelf (by rw [hbytesEq]) outSha outLog obsActual obsLog
      hobsActual logRes.observed
  -- Post-call steps (i17, i18, i19)
  have hout_frame_outside : ∀ p, ¬Within (sp0.toNat - 560) 416 p → ¬Within a.digest 32 p →
      outSha.mem.cells p = sEnd.mem.cells p := by
    intro p hns hnd
    have hge : 416 ≤ (p - Crypto.ARM64.Imported.entryStack sSha).toNat := by
      rw [Crypto.ARM64.Imported.entryStack, hsSha_sp]
      have h1 : (sp0 - 144#64 - 416#64).toNat = sp0.toNat - 560 := by
        rw [bv_sub_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      have hle := addr_sub_outside (a := sp0 - 144#64 - 416#64) (len := 416) (by rw [h1]; omega) (by rw [h1]; exact hns)
      exact hle
    have hdisj : 32 ≤ (p - addr a.digest).toNat :=
      addr_sub_outside (a := addr a.digest) (len := 32)
        (by rw [hdigNat]; unfold Fits at hdigFits; exact hdigFits)
        (by rw [hdigNat]; exact hnd)
    rw [← hsSha_mem]
    exact resSha.frame p hge hdisj
  have hout_s0 : outSha.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5) := by
    rw [← hpost.s0]; apply read64_of_cells_eq; intro j hj
    have hstk : stack e (sp0 - 144#64 + BitVec.ofNat 64 j) := by
      apply stack_of_sub_range e hsb
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    have hns : ¬Within (sp0.toNat - 560) 416 (sp0 - 144#64 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within] at h
      rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at h; omega
    have hfc := hout_frame_outside _ hns (hstkApart _ hstk).2.2
    simp [hfc]
  have hout_s1 : outSha.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5) := by
    rw [← hpost.s1]; apply read64_of_cells_eq; intro j hj
    have hstk : stack e (sp0 - 136#64 + BitVec.ofNat 64 j) := by
      apply stack_of_sub_range e hsb
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      · rw [hspEq, bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
    have hns : ¬Within (sp0.toNat - 560) 416 (sp0 - 136#64 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within] at h
      rw [bv_add_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)] at h; omega
    have hfc := hout_frame_outside _ hns (hstkApart _ hstk).2.2
    simp [hfc]
  have hout_perm0 : ∀ p, Within (sp0.toNat - 144) 16 p →
      outSha.mem.perm p = e.state.mem.perm p ∧ (e.state.mem.isLazyFree p = false → outSha.mem.isLazyFree p = false) := by
    intro p hp
    have hp1' := hp.1; have hp2' := hp.2
    have hstk : stack e p := stack_of_sub_range e hsb p (by rw [hspEq]; omega) (by rw [hspEq]; omega)
    have hfc := hout_frame_outside p (fun h => by have := h.1; have := h.2; omega) (hstkApart p hstk).2.2
    have hp1 : outSha.mem.perm p = sEnd.mem.perm p := by simp [Arm64.Memory.perm, hfc]
    have hl1 : outSha.mem.isLazyFree p = sEnd.mem.isLazyFree p := by
      simp [Arm64.Memory.isLazyFree, hfc]
    exact ⟨hp1.trans (hpost.perm p), fun hlf => hl1.trans (hpost.lazy p hlf)⟩
  have hout_cellsImg : ∀ p, image e p → outSha.mem.cells p = e.state.mem.cells p := by
    intro p hp
    have hns : ¬Within (sp0.toNat - 560) 416 p := fun h =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))).1 hp
    have hnd : ¬Within a.digest 32 p := fun h => hdatApart p h hp
    have hnot144 : ¬Within (sp0.toNat - 144) 144 p := fun h =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))).1 hp
    exact (hout_frame_outside p hns hnd).trans (hpost.cells p hnot144)
  have hout_nv : ∀ k, 19 ≤ k → k ≤ 28 → outSha.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    intro k hk1 hk2
    have h1 := resSha.calleeSaved k hk1 (by omega)
    have hs : sSha.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
      rw [hsSha_def, readReg64_setPC]
      dsimp only [argReg] at *
      have hk30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk1' : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hk0 : BitVec.ofNat 5 k ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [writeReg64_readReg64_diff _ _ _ _ hk30, hs16_def, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hk1', hs15_def, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hk0]
      exact hpost.nv k (by omega) hk2
    exact h1.trans hs
  have hout_x18 : outSha.readReg64 (argReg 18) = e.state.readReg64 (argReg 18) := by
    have h1 := resSha.x18
    rw [hsSha_def, readReg64_setPC] at h1
    dsimp only [argReg] at h1 ⊢
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), hs16_def, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), hs15_def, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide)] at h1
    exact h1.trans (hpost.nv 18 (by omega) (by omega))
  have hout_pc : outSha.pc = e.base + 72#64 := by
    rw [resSha.pc, show argReg 30 = .x30 from rfl, hsSha_x30]
  obtain ⟨f, evsPost, hwPost, hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hf_mem, hf_platform, hevsPost⟩ :=
    eval_post_call e sp0 a htext hplaced hspEq hroom hsb halign hcl0 hbaseEq hstkPerm outSha
      resSha.running hout_pc (resSha.sp.trans hsSha_sp) hout_nv hout_x18 hout_s0 hout_s1 hout_perm0 hout_cellsImg
  -- Compose DWalk: sEnd -> s15 -> s16 -> sSha -> (dwalk_bind0 resSha.dwalk hwPost) -> f
  have he14 : e.prog.evalInst i14 sEnd = s15 := by rw [hbaseEq]; rfl
  have he15 : e.prog.evalInst i15 s15 = s16 := by rw [hbaseEq]; rfl
  have he16 : e.prog.evalInst (i16 e) s16 = sSha := by rw [hbaseEq]; rfl
  have hw16 : DWalk e.prog mkEvent 0 s16 f (mkEvent (i16 e) s16 :: (evsSha ++ evsPost)) :=
    .step h15_run hf16 (by simp [i16, isReturn])
      (by rw [he16]; exact dwalk_bind0 resSha.dwalk hwPost)
  have hw15 : DWalk e.prog mkEvent 0 s15 f (mkEvent i15 s15 :: mkEvent (i16 e) s16 :: (evsSha ++ evsPost)) :=
    .step h14_run hf15 (by simp [i15, isReturn]) (by rw [he15]; exact hw16)
  have hwMidSha : DWalk e.prog mkEvent 0 sEnd f
      ([mkEvent i14 sEnd, mkEvent i15 s15, mkEvent (i16 e) s16] ++ (evsSha ++ evsPost)) :=
    .step hpost.run hf14 (by simp [i14, isReturn]) (by rw [he14]; exact hw15)
  rw [h14_ev, h15_ev, h16_ev, ← List.append_assoc] at hwMidSha
  -- Digest & unchanged memory
  have hdigest_f : HoldsBytes (fun p => f.mem.read8 p) a.digest (sha256Digest m a) := by
    rw [hf_mem]
    have hd := resSha.digest
    rw [← byteListAt_bytes, hbytesEq] at hd; exact hd
  have hunchanged_f : ∀ p, ¬Within a.digest 32 p → ¬stack e p → f.mem.cells p = e.state.mem.cells p := by
    intro p hnd hns
    have hns560 : ¬Within (sp0.toNat - 560) 416 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))
    have hns144 : ¬Within (sp0.toNat - 144) 144 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; rw [hspEq]; omega) (by have := h.2; rw [hspEq]; omega))
    have hfc := (hout_frame_outside p hns560 hnd).trans (hpost.cells p hns144)
    rwa [hf_mem]
  -- Confinement & stack bound on evsSha via logRes
  have hevs_confined : ∀ ev ∈ evsSha, ev.target = none ∧
      (∀ acc ∈ ev.accesses, ∀ i, i < acc.bytes →
        if acc.write then
          Within a.digest 32 (acc.address + BitVec.ofNat 64 i) ∨
          stack e (acc.address + BitVec.ofNat 64 i)
        else
          stack e (acc.address + BitVec.ofNat 64 i) ∨
          image e (acc.address + BitVec.ofNat 64 i)) ∧
      (sp0 - ev.low).toNat ≤ 560 := by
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
  have hsteps_sha : evsSha.length ≤ 512 + 4000 * (((a.byteCount m) + 8) / 64 + 1) := by
    have h := resSha.stepsBound
    rw [← byteListAt_bytes, hbytesEq, bytesAt_size] at h; exact h
  have hsSha_off8 : sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 := by
    have h8 : sSha.readReg64 .x0 + 8#64 = addr (inAddr + 8) := by
      rw [hsSha_x0, ← hinAddr_eq, ← addr_add_nat_eq]
    rw [h8, hs3_val]
  have fpSha : preservedState outSha = preservedState sSha :=
    show preservedState (Crypto.ARM64.Imported.returnStable outSha) =
      preservedState (Crypto.ARM64.Imported.returnStable sSha) from congrArg preservedState stableSha
  have fpStart : preservedState sSha = preservedState e.state := by
    rw [hsSha_def,hs16_def,hs15_def]
    exact hpost.fp
  exact ⟨f, _, evsSha, _, outSha, obsActual, sSha, hwMidSha, hf_platform.trans (fpSha.trans fpStart), rfl, hevs_eq, hsteps_sha, hevsPost,
    hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdigest_f, hunchanged_f, hevs_confined,
    ciActual, ⟨rfl, rfl, rfl, rfl, rfl⟩, hsSha_pc, hsSha_sp, hsSha_x0, hsSha_x1, hsSha_x30,
    hsSha_off8, hobsActual⟩

private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      evs.length ≤ stepBound m a ∧
      f.status = .Running ∧
      preservedState f = preservedState e.state ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → f.mem.cells p = e.state.mem.cells p) ∧
      (∃ evsSha obsActual sSha outSha,
        evs =
          (let sp0 := e.state.sp
           let sp1 := sp0 - 144#64
           let pc0 := e.base
           [ { pc := pc0, low := sp0, accesses := [⟨true, sp1, 8⟩, ⟨true, sp1 + 8#64, 8⟩], target := none },
             { pc := pc0 + 4#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 8#64, low := sp1, accesses := [⟨false, addr a.length, 8⟩], target := none },
             { pc := pc0 + 12#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 16#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 20#64, low := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
             { pc := pc0 + 24#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 28#64, low := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩], target := none },
             { pc := pc0 + 32#64, low := sp1, accesses := [⟨true, sp1 + 32#64, 8⟩], target := none },
             { pc := pc0 + 36#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 40#64, low := sp1, accesses := [], target := none } ] ++
           loopStepEvents pc0 sp0 a (a.byteCount m) (a.byteCount m) ++
           [ { pc := pc0 + 60#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 64#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 68#64, low := sp1, accesses := [], target := some (shaAddress e) } ] ++
           evsSha ++
           [ { pc := pc0 + 72#64, low := sp1, accesses := [], target := none },
             { pc := pc0 + 76#64, low := sp1, accesses := [⟨false, sp1, 8⟩, ⟨false, sp1 + 8#64, 8⟩], target := none },
             { pc := pc0 + 80#64, low := sp0, accesses := [], target := none } ]) ∧
        evsSha = obsActual.map obsToEvent ∧
        Crypto.ARM64.Imported.CallInputs (shaAddress e) sSha (bytesAt m a.bytes (a.byteCount m)) ∧
        sSha.pc = shaAddress e ∧
        sSha.sp = e.state.sp - 144#64 ∧
        sSha.readReg64 .x0 = e.state.sp - 128#64 ∧
        sSha.readReg64 .x1 = addr a.digest ∧
        sSha.readReg64 .x30 = e.base + 72#64 ∧
        sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = 24#64 ∧
        Crypto.ARM64.Imported.runWordsObserved
          (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.bytes (a.byteCount m)).size)) sSha =
          some (outSha, obsActual)) := by
  rcases hent with ⟨hbytes64, hn96, hbytesFits, hdig8, hdigFits, _hapart, _hlenAlign, hlenFits, _hlenApart⟩
  rcases hfix with ⟨hcallerFit, hentOff, hmk, hbaseEq, hcalleeSha, hshaCl0, hbranch⟩
  have htext : e.textBytes = shaOffset e + 896 := by unfold shaOffset at hcallerFit ⊢; omega
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by rw [hadm.pc, hentOff]; simp
  have hmem0 := hadm.memory
  have hcl0 := hadm.loaded
  have hplaced := hadm.placed
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 560 := hadm.stackBytes
  have hroom : 560 ≤ e.state.sp.toNat := hadm.stackRoom
  have hstkApart : ∀ p, stack e p → ¬image e p ∧ ¬Within a.bytes (a.byteCount m) p ∧ ¬Within a.digest 32 p :=
    fun p hp => ⟨(hadm.stackApart p hp).1, fun h => (hadm.stackApart p hp).2.1 (.inl h),
      (hadm.stackApart p hp).2.2⟩
  have hdatApart : ∀ p, Within a.digest 32 p → ¬image e p := hadm.dataApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm : ∀ p, Within a.bytes (a.byteCount m) p → e.state.mem.canRead p 1 = true :=
    fun p hp => hadm.readPerm p (.inl hp)
  have hwrtPerm := hadm.writePerm
  have hx0 : e.state.readReg64 (.gpr 0#5) = addr a.bytes := by
    simpa [argReg, argsList] using hadm.argRegs 0 (by simp [argsList])
  have hx1 : e.state.readReg64 (.gpr 1#5) = addr a.length := by
    simpa [argReg, argsList] using hadm.argRegs 1 (by simp [argsList])
  have hx2 : e.state.readReg64 (.gpr 2#5) = addr a.digest := by
    simpa [argReg, argsList] using hadm.argRegs 2 (by simp [argsList])
  let sp0 := e.state.sp
  let sp1 := sp0 - 144#64
  have hroom' : 560 ≤ sp0.toNat := hroom
  have hsp1_nat : (e.state.sp - 144#64).toNat = e.state.sp.toNat - 144 := bv_sub_toNat (by omega)
  have hsp1_aligned : (sp1 &&& 15#64 == 0#64) = true := by
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (sp1.toNat &&& 15) = 0
    have hroom' : 560 ≤ sp0.toNat := hroom
    have halign' : sp0.toNat % 16 = 0 := halign
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsp1_nat]; omega
  have hcanW_144 : e.state.mem.canWrite sp1 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    have hs := stack_of_sp1_off e hsb hroom 0 j (by omega)
    simp only [BitVec.add_zero] at hs
    exact (hstkPerm _ hs).2
  have hcanW_136 : e.state.mem.canWrite (sp1 + 8#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj
    exact (hstkPerm _ (stack_of_sp1_off e hsb hroom 8 j (by omega))).2
  -- i0: stp x29, x30, [sp, #-144]!
  have hf0 : e.prog.fetchMem e.state.mem e.state.pc = some i0 := by
    rw [hbaseEq, hpc0]; simpa using fetch_linked (shaOffset e) e.base e.state.mem (by simpa [hbaseEq] using hcl0) ⟨0, by omega⟩ i0 (dec0 (shaOffset e))
  obtain ⟨s1, hs1_raw⟩ := mkArmStep i0 e.state
  have hsp_sub144 : e.state.sp + 0xffffffffffffff70#64 = sp1 := by dsimp [sp1, sp0]; bv_omega
  have hspAligned : e.state.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (e.state.sp.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact halign
  have hs1_def : s1 = (((e.state.setMem ((e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (e.state.readReg64 (.gpr 30#5)))).writeReg64 .sp sp1).advancePC) := by
    rw [hs1_raw]; dsimp only [i0]
    have hcw1 : e.state.mem.canWrite (e.state.sp + 0xffffffffffffff70#64) 8 = true := by
      rw [hsp_sub144]; exact hcanW_144
    have hcw2 : e.state.mem.canWrite (e.state.sp + 0xffffffffffffff70#64 + 8#64) 8 = true := by
      rw [hsp_sub144]; exact hcanW_136
    rw [exec_stp_sp_pre_x64 29#5 30#5 0xffffffffffffff70#64 e.state hspAligned hcw1 hcw2, hsp_sub144]
  have h0_ev : mkEvent i0 e.state =
      { pc := e.base, low := sp0, accesses := [⟨true, sp1, 8⟩, ⟨true, sp1 + 8#64, 8⟩], target := none } := by
    simp [mkEvent, i0, dataAccesses, Arm64.evalAddrMode, hpc0, Arm64.MemWidth.bytes, hsp_sub144]; rfl
  -- i1: add x29, sp, #0
  have h0_run : s1.status = .Running := by rw [hs1_def]; exact hrun0
  have h0_pc : s1.pc = e.base + 4#64 := by rw [hs1_def, pc_advancePC]; simp [hpc0]
  have h0_sp : s1.sp = sp1 := by rw [hs1_def, sp_advancePC]; simp [State.writeReg64]
  have h0_perm : ∀ p, s1.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs1_def]; simp only [State.advancePC, State.writeReg64, State.setMem, perm_write64]
  have h0_lazy : ∀ p, e.state.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
    exact isLazyFree_write64_false _ _ _ _ (isLazyFree_write64_false _ _ _ _ hp)
  have h0_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s1.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs1_def]; simp only [State.advancePC, State.writeReg64, State.setMem]
    have hc1 := cells_write64_not_within_144 e.state.mem e.state.mem sp0 (e.state.readReg64 (.gpr 29#5))
      0 (by omega) hroom (fun _ _ => rfl)
    simp only [BitVec.add_zero] at hc1
    have hc2 := cells_write64_not_within_144 (e.state.mem.write64 sp1 (e.state.readReg64 (.gpr 29#5)))
      e.state.mem sp0 (e.state.readReg64 (.gpr 30#5)) 8 (by omega) hroom hc1 p hp
    simpa only [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl] using hc2
  have hcl1 : e.prog.CodeLoaded s1.mem :=
    callerLoaded_of_stack_preserved e s1.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb hroom h0_cells
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := by
    rw [hbaseEq, h0_pc]; simpa using fetch_linked (shaOffset e) e.base s1.mem (by simpa [hbaseEq] using hcl1) ⟨1, by omega⟩ i1 (dec1 (shaOffset e))
  obtain ⟨s2, hs2_raw⟩ := mkArmStep i1 s1
  have hs2_def : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    rw [hs2_raw]; dsimp only [i1]; rw [exec_addSub_add_noflags]; simp [State.readReg64, h0_sp]
  have h1_ev : mkEvent i1 s1 = { pc := e.base + 4#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i1, dataAccesses, h0_pc, h0_sp]
  have h1_run : s2.status = .Running := by rw [hs2_def]; exact h0_run
  have h1_pc : s2.pc = e.base + 8#64 := by rw [hs2_def, pc_advancePC, pc_writeReg64, h0_pc, BitVec.add_assoc]; rfl
  have h1_sp : s2.sp = sp1 := by rw [hs2_def]; exact h0_sp
  have h1_mem : s2.mem = s1.mem := by rw [hs2_def]; rfl
  have hcl2 : e.prog.CodeLoaded s2.mem := by rw [h1_mem]; exact hcl1
  have hlenArg : s2.readReg64 (.gpr 1#5) = addr a.length := by
    rw [hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs1_def, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem, hx1]
  have hlenOutside : ∀ j < 8, ¬Within (sp0.toNat - 144) 144 (addr a.length + BitVec.ofNat 64 j) := by
    intro j hj hw
    change Within (e.state.sp.toNat - 144) 144 _ at hw
    obtain ⟨hlo, hhi⟩ := hw
    have hs := stack_of_sub_range e hsb _ (Nat.le_trans (Nat.sub_le_sub_left (by decide : 144 ≤ 560) _) hlo) (by omega)
    exact (hadm.stackApart _ hs).2.1 (.inr (lengthByteWithin hlenFits hj))
  have hlenRead : s2.mem.canRead (addr a.length) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    rw [h1_mem]
    have hc := h0_cells _ (hlenOutside j hj)
    have hr := hadm.readPerm _ (.inr (lengthByteWithin hlenFits hj))
    simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Memory.perm, Arm64.Memory.isLazyFree, hc] using hr
  have hlenVal : s2.mem.read64 (addr a.length) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [h1_mem, read64_of_cells_eq _ _ _ (fun j hj => h0_cells _ (hlenOutside j hj))]
    apply BitVec.eq_of_toNat_eq
    rw [read64_toNat_eq_u64At _ m hmem0, BitVec.toNat_ofNat]
    have hcnt : a.byteCount m < 2 ^ 64 := by omega
    exact (Nat.mod_eq_of_lt hcnt).symm
  have hfLength : e.prog.fetchMem s2.mem s2.pc = some iLength := by
    rw [hbaseEq, h1_pc]
    simpa using fetch_linked (shaOffset e) e.base s2.mem
      (by simpa [hbaseEq] using hcl2) ⟨2, by omega⟩ iLength (decLength (shaOffset e))
  obtain ⟨sLength, hsLength_raw⟩ := mkArmStep iLength s2
  have hsLength_def : sLength = (s2.writeReg64 (.gpr 1#5) (BitVec.ofNat 64 (a.byteCount m))).advancePC := by
    rw [hsLength_raw]
    have hspCheck : checkAddrSPAligned s2 (.Offset (.gpr 1#5) 0#64) = true := by
      simp [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
    simp [iLength, Arm64.execInstWithSvc, execLdr, hspCheck, evalAddrMode,
      Arm64.State.writeReg, Arm64.MemWidth.bytes, Arm64.Memory.readSized, hlenArg, hlenRead, hlenVal]
  have hLength_pc : sLength.pc = e.base + 12#64 := by
    rw [hsLength_def, pc_advancePC, pc_writeReg64, h1_pc, BitVec.add_assoc]
    rfl
  have hLength_run : sLength.status = .Running := by rw [hsLength_def]; exact h1_run
  have hLength_sp : sLength.sp = sp1 := by rw [hsLength_def]; exact h1_sp
  have hLength_mem : sLength.mem = s2.mem := by rw [hsLength_def]; rfl
  have hLength_ev : mkEvent iLength s2 =
      { pc := e.base + 8#64, low := sp1, accesses := [⟨false, addr a.length, 8⟩], target := none } := by
    simp [mkEvent, iLength, dataAccesses, Arm64.evalAddrMode, hlenArg, h1_pc, h1_sp, Arm64.MemWidth.bytes]
  -- i2: add x9, sp, #16
  have hf2 : e.prog.fetchMem sLength.mem sLength.pc = some i2 := by
    rw [hbaseEq, hLength_pc, hLength_mem]
    simpa using fetch_linked (shaOffset e) e.base s2.mem (by simpa [hbaseEq] using hcl2)
      ⟨3, by omega⟩ i2 (dec2 (shaOffset e))
  obtain ⟨s3, hs3_raw⟩ := mkArmStep i2 sLength
  have hs3_def : s3 = (sLength.writeReg64 (.gpr 9#5) (sp1 + 16#64)).advancePC := by
    rw [hs3_raw]; dsimp only [i2]; rw [exec_addSub_add_noflags]; simp [State.readReg64, hLength_sp]
  have h2_ev : mkEvent i2 sLength = { pc := e.base + 12#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i2, dataAccesses, hLength_pc, hLength_sp]
  -- i3: add x10, x1, #24
  have h2_run : s3.status = .Running := by rw [hs3_def]; exact hLength_run
  have h2_pc : s3.pc = e.base + 16#64 := by rw [hs3_def, pc_advancePC, pc_writeReg64, hLength_pc, BitVec.add_assoc]; rfl
  have h2_sp : s3.sp = sp1 := by rw [hs3_def]; exact hLength_sp
  have h2_mem : s3.mem = s1.mem := by rw [hs3_def, mem_advancePC]; exact hLength_mem.trans h1_mem
  have hcl3 : e.prog.CodeLoaded s3.mem := by rw [h2_mem]; exact hcl1
  have hf3 : e.prog.fetchMem s3.mem s3.pc = some i3 := by
    rw [hbaseEq, h2_pc]; simpa using fetch_linked (shaOffset e) e.base s3.mem (by simpa [hbaseEq] using hcl3) ⟨4, by omega⟩ i3 (dec3 (shaOffset e))
  obtain ⟨s4, hs4_raw⟩ := mkArmStep i3 s3
  have hs3_x1 : s3.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have hs4_def : s4 = (s3.writeReg64 (.gpr 10#5) (BitVec.ofNat 64 ((a.byteCount m) + 24))).advancePC := by
    have hval : s3.readReg64 (.gpr 1#5) + (0x18#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
      rw [hs3_x1]; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [hs4_raw]; dsimp only [i3]; rw [exec_addSub_add_noflags]
    change (s3.writeReg64 (.gpr 10#5) (s3.readReg64 (.gpr 1#5) + (0x18#12 : BitVec 12).zeroExtend 64)).advancePC = _
    rw [hval]
  have h3_ev : mkEvent i3 s3 = { pc := e.base + 16#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i3, dataAccesses, h2_pc, h2_sp]
  -- i4: str x10, [x9]
  have h3_run : s4.status = .Running := by rw [hs4_def]; exact h2_run
  have h3_pc : s4.pc = e.base + 20#64 := by rw [hs4_def, pc_advancePC, pc_writeReg64, h2_pc, BitVec.add_assoc]; rfl
  have h3_sp : s4.sp = sp1 := by rw [hs4_def]; exact h2_sp
  have h3_mem : s4.mem = s1.mem := by rw [hs4_def]; rw [← h2_mem]; rfl
  have hs4_x9 : s4.readReg64 (.gpr 9#5) = sp1 + 16#64 := by
    rw [hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs3_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have hs4_x10 : s4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    rw [hs4_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have hcanW_128 : s4.mem.canWrite (sp1 + 16#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj; rw [h3_mem]
    exact canWrite1_of_perm_eq _ (h0_perm _) (hstkPerm _ (stack_of_sp1_off e hsb hroom 16 j (by omega))).2
  have hcl4 : e.prog.CodeLoaded s4.mem := by rw [h3_mem]; exact hcl1
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 := by
    rw [hbaseEq, h3_pc]; simpa using fetch_linked (shaOffset e) e.base s4.mem (by simpa [hbaseEq] using hcl4) ⟨5, by omega⟩ i4 (dec4 (shaOffset e))
  obtain ⟨s5, hs5_raw⟩ := mkArmStep i4 s4
  have hs5_def : s5 = (s4.setMem (s4.mem.write64 (sp1 + 16#64) (BitVec.ofNat 64 ((a.byteCount m) + 24)))).advancePC := by
    rw [hs5_raw]; dsimp only [i4]
    have hcw : s4.mem.canWrite (s4.readReg64 (.gpr 9#5) + 0#64) 8 = true := by rw [BitVec.add_zero, hs4_x9]; exact hcanW_128
    rw [exec_str_gpr_x64 9#5 10#5 0#64 s4 hcw, BitVec.add_zero, hs4_x9, hs4_x10]
  have h4_ev : mkEvent i4 s4 =
      { pc := e.base + 20#64, low := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none } := by
    simp [mkEvent, i4, dataAccesses, Arm64.evalAddrMode, h3_pc, h3_sp, hs4_x9, Arm64.MemWidth.bytes]
  -- i5: movz x10, #24
  have h4_run : s5.status = .Running := by rw [hs5_def]; exact h3_run
  have h4_pc : s5.pc = e.base + 24#64 := by rw [hs5_def, pc_advancePC, pc_setMem, h3_pc, BitVec.add_assoc]; rfl
  have h4_sp : s5.sp = sp1 := by rw [hs5_def]; exact h3_sp
  have h4_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s5.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs5_def]; simp only [State.advancePC, State.setMem]
    exact cells_write64_not_within_144 s4.mem e.state.mem sp0 (BitVec.ofNat 64 ((a.byteCount m) + 24)) 16 (by omega) hroom
      (fun q hq => by rw [h3_mem]; exact h0_cells q hq) p hp
  have hcl5 : e.prog.CodeLoaded s5.mem :=
    callerLoaded_of_stack_preserved e s5.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb hroom h4_cells
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := by
    rw [hbaseEq, h4_pc]; simpa using fetch_linked (shaOffset e) e.base s5.mem (by simpa [hbaseEq] using hcl5) ⟨6, by omega⟩ i5 (dec5 (shaOffset e))
  obtain ⟨s6, hs6_raw⟩ := mkArmStep i5 s5
  have hs6_def : s6 = (s5.writeReg64 (.gpr 10#5) 24#64).advancePC := by
    rw [hs6_raw]; dsimp only [i5]; rw [exec_movz_64]; rfl
  have h5_ev : mkEvent i5 s5 = { pc := e.base + 24#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i5, dataAccesses, h4_pc, h4_sp]
  -- i6: str x10, [x9, #8]
  have h5_run : s6.status = .Running := by rw [hs6_def]; exact h4_run
  have h5_pc : s6.pc = e.base + 28#64 := by rw [hs6_def, pc_advancePC, pc_writeReg64, h4_pc, BitVec.add_assoc]; rfl
  have h5_sp : s6.sp = sp1 := by rw [hs6_def]; exact h4_sp
  have h5_mem : s6.mem = s5.mem := by rw [hs6_def]; rfl
  have hs6_x9 : s6.readReg64 (.gpr 9#5) = sp1 + 16#64 := by
    rw [hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5_def, readReg64_advancePC, readReg64_setMem]; exact hs4_x9
  have hs6_x10 : s6.readReg64 (.gpr 10#5) = 24#64 := by
    rw [hs6_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have h5_perm : ∀ p, s5.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs5_def]; simp only [State.advancePC, State.setMem, perm_write64, h3_mem]; exact h0_perm p
  have hcanW_120 : s6.mem.canWrite (sp1 + 16#64 + 8#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj; rw [h5_mem, show sp1 + 16#64 + 8#64 = sp1 + 24#64 from by bv_omega]
    exact canWrite1_of_perm_eq _ (h5_perm _) (hstkPerm _ (stack_of_sp1_off e hsb hroom 24 j (by omega))).2
  have hcl6 : e.prog.CodeLoaded s6.mem := by rw [h5_mem]; exact hcl5
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := by
    rw [hbaseEq, h5_pc]; simpa using fetch_linked (shaOffset e) e.base s6.mem (by simpa [hbaseEq] using hcl6) ⟨7, by omega⟩ i6 (dec6 (shaOffset e))
  obtain ⟨s7, hs7_raw⟩ := mkArmStep i6 s6
  have hs7_def : s7 = (s6.setMem (s6.mem.write64 (sp1 + 24#64) 24#64)).advancePC := by
    rw [hs7_raw]; dsimp only [i6]
    have hcw : s6.mem.canWrite (s6.readReg64 (.gpr 9#5) + 8#64) 8 = true := by rw [hs6_x9]; exact hcanW_120
    rw [exec_str_gpr_x64 9#5 10#5 8#64 s6 hcw, hs6_x9, hs6_x10, show sp1 + 16#64 + 8#64 = sp1 + 24#64 from by bv_omega]
  have h6_ev : mkEvent i6 s6 =
      { pc := e.base + 28#64, low := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩], target := none } := by
    simp [mkEvent, i6, dataAccesses, Arm64.evalAddrMode, h5_pc, h5_sp, hs6_x9, Arm64.MemWidth.bytes,
      show sp1 + 16#64 + 8#64 = sp1 + 24#64 from by bv_omega]
  -- i7: str x1, [x9, #16]
  have h6_run : s7.status = .Running := by rw [hs7_def]; exact h5_run
  have h6_pc : s7.pc = e.base + 32#64 := by rw [hs7_def, pc_advancePC, pc_setMem, h5_pc, BitVec.add_assoc]; rfl
  have h6_sp : s7.sp = sp1 := by rw [hs7_def]; exact h5_sp
  have hs7_x9 : s7.readReg64 (.gpr 9#5) = sp1 + 16#64 := by
    rw [hs7_def, readReg64_advancePC, readReg64_setMem]; exact hs6_x9
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hs7_def, readReg64_advancePC, readReg64_setMem, hs6_def, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ (by decide), hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs3_x1
  have h6_perm : ∀ p, s7.mem.perm p = e.state.mem.perm p := fun p => by
    rw [hs7_def]; simp only [State.advancePC, State.setMem, perm_write64, h5_mem]; exact h5_perm p
  have hcanW_112 : s7.mem.canWrite (sp1 + 16#64 + 16#64) 8 = true := by
    apply canWrite8_of_canWrite1; intro j hj; rw [show sp1 + 16#64 + 16#64 = sp1 + 32#64 from by bv_omega]
    exact canWrite1_of_perm_eq _ (h6_perm _) (hstkPerm _ (stack_of_sp1_off e hsb hroom 32 j (by omega))).2
  have h6_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s7.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs7_def]; simp only [State.advancePC, State.setMem]
    exact cells_write64_not_within_144 s6.mem e.state.mem sp0 24#64 24 (by omega) hroom
      (fun q hq => by rw [h5_mem]; exact h4_cells q hq) p hp
  have hcl7 : e.prog.CodeLoaded s7.mem :=
    callerLoaded_of_stack_preserved e s7.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb hroom h6_cells
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some i7 := by
    rw [hbaseEq, h6_pc]; simpa using fetch_linked (shaOffset e) e.base s7.mem (by simpa [hbaseEq] using hcl7) ⟨8, by omega⟩ i7 (dec7 (shaOffset e))
  obtain ⟨s8, hs8_raw⟩ := mkArmStep i7 s7
  have hs8_def : s8 = (s7.setMem (s7.mem.write64 (sp1 + 32#64) (BitVec.ofNat 64 (a.byteCount m)))).advancePC := by
    rw [hs8_raw]; dsimp only [i7]
    have hcw : s7.mem.canWrite (s7.readReg64 (.gpr 9#5) + 16#64) 8 = true := by rw [hs7_x9]; exact hcanW_112
    rw [exec_str_gpr_x64 9#5 1#5 16#64 s7 hcw, hs7_x9, hs7_x1, show sp1 + 16#64 + 16#64 = sp1 + 32#64 from by bv_omega]
  have h7_ev : mkEvent i7 s7 =
      { pc := e.base + 32#64, low := sp1, accesses := [⟨true, sp1 + 32#64, 8⟩], target := none } := by
    simp [mkEvent, i7, dataAccesses, Arm64.evalAddrMode, h6_pc, h6_sp, hs7_x9, Arm64.MemWidth.bytes,
      show sp1 + 16#64 + 16#64 = sp1 + 32#64 from by bv_omega]
  -- i8: add x10, x9, #24
  have h7_run : s8.status = .Running := by rw [hs8_def]; exact h6_run
  have h7_pc : s8.pc = e.base + 36#64 := by rw [hs8_def, pc_advancePC, pc_setMem, h6_pc, BitVec.add_assoc]; rfl
  have h7_sp : s8.sp = sp1 := by rw [hs8_def]; exact h6_sp
  have h7_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s8.mem.cells p = e.state.mem.cells p := by
    intro p hp; rw [hs8_def]; simp only [State.advancePC, State.setMem]
    exact cells_write64_not_within_144 s7.mem e.state.mem sp0 (BitVec.ofNat 64 (a.byteCount m)) 32 (by omega) hroom
      h6_cells p hp
  have hcl8 : e.prog.CodeLoaded s8.mem :=
    callerLoaded_of_stack_preserved e s8.mem htext hplaced hbaseEq hcl0
      (fun p hp => (hstkApart p hp).1) hsb hroom h7_cells
  have hf8 : e.prog.fetchMem s8.mem s8.pc = some i8 := by
    rw [hbaseEq, h7_pc]; simpa using fetch_linked (shaOffset e) e.base s8.mem (by simpa [hbaseEq] using hcl8) ⟨9, by omega⟩ i8 (dec8 (shaOffset e))
  obtain ⟨s9, hs9_raw⟩ := mkArmStep i8 s8
  have hs8_x9 : s8.readReg64 (.gpr 9#5) = sp1 + 16#64 := by
    rw [hs8_def, readReg64_advancePC, readReg64_setMem]; exact hs7_x9
  have hs9_def : s9 = (s8.writeReg64 (.gpr 10#5) (sp0 - 104#64)).advancePC := by
    have hval : s8.readReg64 (.gpr 9#5) + (0x18#12 : BitVec 12).zeroExtend 64 = sp0 - 104#64 := by
      rw [hs8_x9]; dsimp [sp1]; bv_omega
    rw [hs9_raw]; dsimp only [i8]; rw [exec_addSub_add_noflags]
    change (s8.writeReg64 (.gpr 10#5) (s8.readReg64 (.gpr 9#5) + (0x18#12 : BitVec 12).zeroExtend 64)).advancePC = _
    rw [hval]
  have h8_ev : mkEvent i8 s8 = { pc := e.base + 36#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i8, dataAccesses, h7_pc, h7_sp]
  -- i9: cbz x1, +0x14
  have h8_run : s9.status = .Running := by rw [hs9_def]; exact h7_run
  have h8_pc : s9.pc = e.base + 40#64 := by rw [hs9_def, pc_advancePC, pc_writeReg64, h7_pc, BitVec.add_assoc]; rfl
  have h8_sp : s9.sp = sp1 := by rw [hs9_def]; exact h7_sp
  have h8_mem : s9.mem = s8.mem := by rw [hs9_def]; rfl
  have hs9_x1 : s9.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs8_def, readReg64_advancePC, readReg64_setMem]; exact hs7_x1
  have hcl9 : e.prog.CodeLoaded s9.mem := by rw [h8_mem]; exact hcl8
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hbaseEq, h8_pc]; simpa using fetch_linked (shaOffset e) e.base s9.mem (by simpa [hbaseEq] using hcl9) ⟨10, by omega⟩ i9 (dec9 (shaOffset e))
  obtain ⟨s10, hs10_raw⟩ := mkArmStep i9 s9
  have h9_ev : mkEvent i9 s9 = { pc := e.base + 40#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i9, dataAccesses, h8_pc, h8_sp]
  -- Preserved invariants at s9.mem (= s8.mem)
  have hs9_perm : ∀ p, s9.mem.perm p = e.state.mem.perm p := fun p => by
    rw [h8_mem, hs8_def]; simp only [State.advancePC, State.setMem, perm_write64]; exact h6_perm p
  have hs9_lazy : ∀ p, e.state.mem.isLazyFree p = false → s9.mem.isLazyFree p = false := fun p hp => by
    rw [h8_mem, hs8_def]; simp only [State.advancePC, State.setMem]
    refine isLazyFree_write64_false _ _ _ _ ?_
    rw [hs7_def]; simp only [State.advancePC, State.setMem]
    refine isLazyFree_write64_false _ _ _ _ ?_
    rw [h5_mem, hs5_def]; simp only [State.advancePC, State.setMem]
    refine isLazyFree_write64_false _ _ _ _ ?_
    rw [h3_mem]; exact h0_lazy p hp
  have hs9_cells : ∀ p, ¬Within (sp0.toNat - 144) 144 p → s9.mem.cells p = e.state.mem.cells p := by
    rw [h8_mem]; exact h7_cells
  have hs9_s0 : s9.mem.read64 (sp0 - 144#64) = e.state.readReg64 (.gpr 29#5) := by
    have h0eq : sp0 - 144#64 = sp0 - 144#64 + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]
    rw [h8_mem, hs8_def, mem_advancePC, mem_setMem, h0eq,
      read64_write64_disj_144 _ _ _ 0 32 (by omega) (by omega) (by omega) hroom,
      hs7_def, mem_advancePC, mem_setMem,
      read64_write64_disj_144 _ _ _ 0 24 (by omega) (by omega) (by omega) hroom,
      h5_mem, hs5_def, mem_advancePC, mem_setMem,
      read64_write64_disj_144 _ _ _ 0 16 (by omega) (by omega) (by omega) hroom,
      h3_mem, hs1_def, mem_advancePC, mem_writeReg64, mem_setMem,
      read64_write64_disj_144 _ _ _ 0 8 (by omega) (by omega) (by omega) hroom, ← h0eq]
    exact read64_write64_eq _ sp1 _ (by rw [hsp1_nat]; omega)
  have hs9_s1 : s9.mem.read64 (sp0 - 136#64) = e.state.readReg64 (.gpr 30#5) := by
    have h8eq : sp0 - 136#64 = sp0 - 144#64 + BitVec.ofNat 64 8 := by bv_omega
    rw [h8_mem, hs8_def, mem_advancePC, mem_setMem, h8eq,
      read64_write64_disj_144 _ _ _ 8 32 (by omega) (by omega) (by omega) hroom,
      hs7_def, mem_advancePC, mem_setMem,
      read64_write64_disj_144 _ _ _ 8 24 (by omega) (by omega) (by omega) hroom,
      h5_mem, hs5_def, mem_advancePC, mem_setMem,
      read64_write64_disj_144 _ _ _ 8 16 (by omega) (by omega) (by omega) hroom,
      h3_mem, hs1_def, mem_advancePC, mem_writeReg64, mem_setMem, ← h8eq,
      show sp0 - 136#64 = sp1 + 8#64 from by dsimp [sp1]; bv_omega]
    exact read64_write64_eq _ (sp1 + 8#64) _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
  have hs9_s2 : s9.mem.read64 (sp0 - 128#64) = BitVec.ofNat 64 ((a.byteCount m) + 24) := by
    have h16eq : sp0 - 128#64 = sp0 - 144#64 + BitVec.ofNat 64 16 := by bv_omega
    rw [h8_mem, hs8_def, mem_advancePC, mem_setMem, h16eq,
      read64_write64_disj_144 _ _ _ 16 32 (by omega) (by omega) (by omega) hroom,
      hs7_def, mem_advancePC, mem_setMem,
      read64_write64_disj_144 _ _ _ 16 24 (by omega) (by omega) (by omega) hroom,
      h5_mem, hs5_def, mem_advancePC, mem_setMem, ← h16eq,
      show sp0 - 128#64 = sp1 + 16#64 from by dsimp [sp1]; bv_omega]
    exact read64_write64_eq _ (sp1 + 16#64) _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
  have hs9_s3 : s9.mem.read64 (sp0 - 120#64) = 24#64 := by
    have h24eq : sp0 - 120#64 = sp0 - 144#64 + BitVec.ofNat 64 24 := by bv_omega
    rw [h8_mem, hs8_def, mem_advancePC, mem_setMem, h24eq,
      read64_write64_disj_144 _ _ _ 24 32 (by omega) (by omega) (by omega) hroom,
      hs7_def, mem_advancePC, mem_setMem, ← h24eq,
      show sp0 - 120#64 = sp1 + 24#64 from by dsimp [sp1]; bv_omega]
    exact read64_write64_eq _ (sp1 + 24#64) _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
  have hs9_s4 : s9.mem.read64 (sp0 - 112#64) = BitVec.ofNat 64 (a.byteCount m) := by
    rw [h8_mem, hs8_def, mem_advancePC, mem_setMem,
      show sp0 - 112#64 = sp1 + 32#64 from by dsimp [sp1]; bv_omega]
    exact read64_write64_eq _ (sp1 + 32#64) _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
  -- Helper to extract preserved registers at s9
  have hs9_x0 : s9.readReg64 (.gpr 0#5) = addr a.bytes := by
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs8_def, readReg64_advancePC, readReg64_setMem,
      hs7_def, readReg64_advancePC, readReg64_setMem,
      hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs1_def, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]; exact hx0
  have hs9_x2 : s9.readReg64 (.gpr 2#5) = addr a.digest := by
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs8_def, readReg64_advancePC, readReg64_setMem,
      hs7_def, readReg64_advancePC, readReg64_setMem,
      hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs1_def, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]; exact hx2
  have hs9_x29 : s9.readReg64 (.gpr 29#5) = sp1 := by
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs8_def, readReg64_advancePC, readReg64_setMem,
      hs7_def, readReg64_advancePC, readReg64_setMem,
      hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs2_def, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have hs9_x30 : s9.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs8_def, readReg64_advancePC, readReg64_setMem,
      hs7_def, readReg64_advancePC, readReg64_setMem,
      hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      hs1_def, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
  have hs9_nv : ∀ r : Nat, 18 ≤ r → r ≤ 28 → s9.readReg64 (argReg r) = e.state.readReg64 (argReg r) := by
    intro r hr1 hr2
    have hne10 : BitVec.ofNat 5 r ≠ 10#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne9 : BitVec.ofNat 5 r ≠ 9#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne29 : BitVec.ofNat 5 r ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    dsimp only [argReg]
    rw [hs9_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne10,
      hs8_def, readReg64_advancePC, readReg64_setMem,
      hs7_def, readReg64_advancePC, readReg64_setMem,
      hs6_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne10,
      hs5_def, readReg64_advancePC, readReg64_setMem,
      hs4_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne10,
      hs3_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne9,
      hsLength_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by intro h; have := congrArg BitVec.toNat h; simp at this; omega),
      hs2_def, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ hne29,
      hs1_def, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
  -- Case split on (a.byteCount m) = 0 vs (a.byteCount m) = k' + 1
  have hs10_post : ∃ sEnd, LoopPost e sp0 a m sEnd ∧
      ∀ (fFinal : Arm64.State) (evsTail : List Event),
        DWalk e.prog mkEvent 0 sEnd fFinal evsTail →
        DWalk e.prog mkEvent 0 s10 fFinal (loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ evsTail) := by
    cases hn : (a.byteCount m) with
    | zero =>
      have hs10_def : s10 = s9.setPC (e.base + 60#64) := by
        have hz : s9.readReg64 (.gpr 1#5) = 0#64 := by rw [hs9_x1, hn]
        rw [hs10_raw]; dsimp only [i9]
        rw [exec_cbz_x64_taken 1#5 20#64 s9 hz, h8_pc, BitVec.add_assoc]; rfl
      have hpost0 : LoopPost e sp0 a m s10 :=
        { run := by rw [hs10_def]; exact h8_run
          fp := by rw [hs10_def,hs9_def,hs8_def,hs7_def,hs6_def,hs5_def,hs4_def,hs3_def,hsLength_def,hs2_def,hs1_def];rfl
          pc := by rw [hs10_def]; rfl
          sp := by rw [hs10_def]; exact h8_sp
          x2 := by rw [hs10_def, readReg64_setPC]; exact hs9_x2
          x29 := by rw [hs10_def, readReg64_setPC]; exact hs9_x29
          x30 := by rw [hs10_def, readReg64_setPC]; exact hs9_x30
          nv := fun r hr1 hr2 => by rw [hs10_def, readReg64_setPC]; exact hs9_nv r hr1 hr2
          perm := fun p => by rw [hs10_def, mem_setPC]; exact hs9_perm p
          lazy := fun p hp => by rw [hs10_def, mem_setPC]; exact hs9_lazy p hp
          cells := fun p hp => by rw [hs10_def, mem_setPC]; exact hs9_cells p hp
          s0 := by rw [hs10_def, mem_setPC]; exact hs9_s0
          s1 := by rw [hs10_def, mem_setPC]; exact hs9_s1
          s2 := by rw [hs10_def, mem_setPC]; simpa only [hn] using hs9_s2
          s3 := by rw [hs10_def, mem_setPC]; exact hs9_s3
          s4 := by rw [hs10_def, mem_setPC]; simpa only [hn] using hs9_s4
          copied := fun j hj => by omega }
      exact ⟨s10, hpost0, fun fFinal evsTail hw => by
        rw [show loopStepEvents e.base sp0 a 0 0 = [] from rfl, List.nil_append]; exact hw⟩
    | succ k' =>
      have hne0 : (BitVec.ofNat 64 (k' + 1) == 0#64) = false := by
        apply Bool.eq_false_iff.mpr; intro heq
        have ht := congrArg BitVec.toNat (beq_iff_eq.mp heq)
        simp only [BitVec.toNat_ofNat] at ht
        rw [Nat.mod_eq_of_lt (by omega : k' + 1 < 2 ^ 64)] at ht; omega
      have hs10_def : s10 = s9.advancePC := by
        have hnz : (s9.readReg64 (.gpr 1#5) == 0#64) = false := by rw [hs9_x1, hn]; exact hne0
        rw [hs10_raw]; dsimp only [i9]
        exact exec_cbz_x64_not_taken 1#5 20#64 s9 hnz
      have hinv0 : LoopInv e sp0 a m (k' + 1) s10 :=
        { run := by rw [hs10_def]; exact h8_run
          fp := by rw [hs10_def,hs9_def,hs8_def,hs7_def,hs6_def,hs5_def,hs4_def,hs3_def,hsLength_def,hs2_def,hs1_def];rfl
          pc := by rw [hs10_def, pc_advancePC, h8_pc, BitVec.add_assoc]; rfl
          sp := by rw [hs10_def]; exact h8_sp
          x0 := by rw [hs10_def, readReg64_advancePC, hs9_x0, hn, Nat.sub_self, Nat.add_zero]
          x1 := by rw [hs10_def, readReg64_advancePC, hs9_x1, hn]
          x2 := by rw [hs10_def, readReg64_advancePC, hs9_x2]
          x10 := by
            rw [hs10_def, readReg64_advancePC, hs9_def, readReg64_advancePC,
              writeReg64_readReg64_same _ _ (by decide), hn, Nat.sub_self]
            simp
          x29 := by rw [hs10_def, readReg64_advancePC, hs9_x29]
          x30 := by rw [hs10_def, readReg64_advancePC, hs9_x30]
          nv := fun r hr1 hr2 => by rw [hs10_def, readReg64_advancePC]; exact hs9_nv r hr1 hr2
          perm := fun p => by rw [hs10_def]; exact hs9_perm p
          lazy := fun p hp => by rw [hs10_def]; exact hs9_lazy p hp
          cells := fun p hp => by rw [hs10_def]; exact hs9_cells p hp
          s0 := by rw [hs10_def]; exact hs9_s0
          s1 := by rw [hs10_def]; exact hs9_s1
          s2 := by rw [hs10_def]; exact hs9_s2
          s3 := by rw [hs10_def]; exact hs9_s3
          s4 := by rw [hs10_def]; exact hs9_s4
          copied := fun j hj => by omega }
      have hres := copy_loop_step e sp0 a m rfl htext hplaced hroom hsb hbytesFits hn96 hmem0 hcl0
        hbaseEq hstkApart hstkPerm hreadPerm (k' + 1) (by omega) (by omega) s10 hinv0
      simpa [hn] using hres
  obtain ⟨sEnd, hpost, hloop_wrap⟩ := hs10_post
  obtain ⟨f, evsMid, evsSha, evsPost, outSha, obsActual, sSha, hwMid, hf_platform, hmid, hevs_sha, hsbnd,
      hpostEv, hf_pc, hf_sp, hf_run, hf_x0, hf_nv, hf_x18, hdig, hunch, hconf, hci, _,
      hs_pc, hs_sp, hs_x0, hs_x1, hs_x30, hs_off, hobs⟩ :=
    eval_mid_call e sp0 a m halign rfl htext hplaced hroom hsb hn96 hdig8 hdigFits hcl0 hbaseEq
      hshaCl0 hcallerFit hbranch hstkApart hdatApart hstkPerm hwrtPerm sEnd hpost
  have hwBody := hloop_wrap f (evsMid ++ evsSha ++ evsPost) hwMid
  have hw9 : DWalk e.prog mkEvent 0 s9 f (mkEvent i9 s9 :: (loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ (evsMid ++ evsSha ++ evsPost))) :=
    .step h8_run hf9 (by simp [i9, isReturn])
      (by rw [show e.prog.evalInst i9 s9 = s10 from hs10_raw.symm]; exact hwBody)
  have hw8 : DWalk e.prog mkEvent 0 s8 f (mkEvent i8 s8 :: mkEvent i9 s9 :: (loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ (evsMid ++ evsSha ++ evsPost))) :=
    .step h7_run hf8 (by simp [i8, isReturn])
      (by rw [show e.prog.evalInst i8 s8 = s9 from hs9_raw.symm]; exact hw9)
  have hw7 : DWalk e.prog mkEvent 0 s7 f _ :=
    .step h6_run hf7 (by simp [i7, isReturn])
      (by rw [show e.prog.evalInst i7 s7 = s8 from hs8_raw.symm]; exact hw8)
  have hw6 : DWalk e.prog mkEvent 0 s6 f _ :=
    .step h5_run hf6 (by simp [i6, isReturn])
      (by rw [show e.prog.evalInst i6 s6 = s7 from hs7_raw.symm]; exact hw7)
  have hw5 : DWalk e.prog mkEvent 0 s5 f _ :=
    .step h4_run hf5 (by simp [i5, isReturn])
      (by rw [show e.prog.evalInst i5 s5 = s6 from hs6_raw.symm]; exact hw6)
  have hw4 : DWalk e.prog mkEvent 0 s4 f _ :=
    .step h3_run hf4 (by simp [i4, isReturn])
      (by rw [show e.prog.evalInst i4 s4 = s5 from hs5_raw.symm]; exact hw5)
  have hw3 : DWalk e.prog mkEvent 0 s3 f _ :=
    .step h2_run hf3 (by simp [i3, isReturn])
      (by rw [show e.prog.evalInst i3 s3 = s4 from hs4_raw.symm]; exact hw4)
  have hw2 : DWalk e.prog mkEvent 0 sLength f _ :=
    .step hLength_run hf2 (by simp [i2, isReturn])
      (by rw [show e.prog.evalInst i2 sLength = s3 from hs3_raw.symm]; exact hw3)
  have hwLength : DWalk e.prog mkEvent 0 s2 f _ :=
    .step h1_run hfLength (by simp [iLength, isReturn])
      (by rw [show e.prog.evalInst iLength s2 = sLength from hsLength_raw.symm]; exact hw2)
  have hw1 : DWalk e.prog mkEvent 0 s1 f _ :=
    .step h0_run hf1 (by simp [i1, isReturn])
      (by rw [show e.prog.evalInst i1 s1 = s2 from hs2_raw.symm]; exact hwLength)
  have hwAll : DWalk e.prog mkEvent 0 e.state f
      ([mkEvent i0 e.state, mkEvent i1 s1, mkEvent iLength s2, mkEvent i2 sLength, mkEvent i3 s3, mkEvent i4 s4,
        mkEvent i5 s5, mkEvent i6 s6, mkEvent i7 s7, mkEvent i8 s8, mkEvent i9 s9] ++
       (loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ (evsMid ++ evsSha ++ evsPost))) :=
    .step hrun0 hf0 (by simp [i0, isReturn])
      (by rw [show e.prog.evalInst i0 e.state = s1 from hs1_raw.symm]; exact hw1)
  rw [h0_ev, h1_ev, hLength_ev, h2_ev, h3_ev, h4_ev, h5_ev, h6_ev, h7_ev, h8_ev, h9_ev] at hwAll
  rw [← hmk] at hwAll
  let preEvs : List Event :=
    [ { pc := e.base, low := sp0, accesses := [⟨true, sp1, 8⟩, ⟨true, sp1 + 8#64, 8⟩], target := none },
      { pc := e.base + 4#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 8#64, low := sp1, accesses := [⟨false, addr a.length, 8⟩], target := none },
      { pc := e.base + 12#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 16#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 20#64, low := sp1, accesses := [⟨true, sp1 + 16#64, 8⟩], target := none },
      { pc := e.base + 24#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 28#64, low := sp1, accesses := [⟨true, sp1 + 24#64, 8⟩], target := none },
      { pc := e.base + 32#64, low := sp1, accesses := [⟨true, sp1 + 32#64, 8⟩], target := none },
      { pc := e.base + 36#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 40#64, low := sp1, accesses := [], target := none } ]
  let obs := preEvs ++ (loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ (evsMid ++ evsSha ++ evsPost))
  have hobs_eq : obs = preEvs ++ loopStepEvents e.base sp0 a (a.byteCount m) (a.byteCount m) ++ evsMid ++ evsSha ++ evsPost := by
    simp [obs, List.append_assoc]
  -- Check Guarantees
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
    · -- result
      refine ⟨?_, ?_⟩
      · simp [project, hf_x0]; rfl
      · exact hdig
    · -- writes
      intro p hp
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
      have hsub_pre : ∀ ev ∈ preEvs, ∀ acc ∈ ev.accesses, acc.write = true → ∀ i < acc.bytes,
          stack e (acc.address + BitVec.ofNat 64 i) := by
        intro ev' hev' acc' hacc' hwrite i' hi'
        simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at hev'
        rcases hev' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc'
          rcases hacc' with rfl | rfl
          · dsimp only at hi'
            dsimp only [sp1, sp0]; exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
              (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
          · dsimp only at hi'
            have : sp1 + 8#64 + BitVec.ofNat 64 i' = sp1 + BitVec.ofNat 64 (8 + i') := by bv_omega
            rw [this]
            dsimp only [sp1, sp0]; exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
              (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
        all_goals try (simp at hacc'; done)
        · simp only [List.mem_singleton] at hacc'; subst hacc'
          cases hwrite
        · simp only [List.mem_singleton] at hacc'; subst hacc'
          dsimp only at hi'
          have : sp1 + 16#64 + BitVec.ofNat 64 i' = sp1 + BitVec.ofNat 64 (16 + i') := by bv_omega
          rw [this]
          dsimp only [sp1, sp0]; exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
            (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
        · simp only [List.mem_singleton] at hacc'; subst hacc'
          dsimp only at hi'
          have : sp1 + 24#64 + BitVec.ofNat 64 i' = sp1 + BitVec.ofNat 64 (24 + i') := by bv_omega
          rw [this]
          dsimp only [sp1, sp0]; exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
            (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
        · simp only [List.mem_singleton] at hacc'; subst hacc'
          dsimp only at hi'
          have : sp1 + 32#64 + BitVec.ofNat 64 i' = sp1 + BitVec.ofNat 64 (32 + i') := by bv_omega
          rw [this]
          dsimp only [sp1, sp0]; exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
            (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | h2 | (h3 | h4) | h5
      · exact absurd (hsub_pre ev h1 acc hacc_mem hw i hi_mem) hnotStk
      · dsimp only [loopStepEvents, loopIterEvents] at h2; rw [List.mem_flatMap] at h2
        rcases h2 with ⟨off, hoff, hev_off⟩
        rw [List.mem_range] at hoff
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_off
        rcases hev_off with rfl | rfl | rfl | rfl
        · simp at hacc_mem; subst hacc_mem; simp at hw
        · simp at hacc_mem; subst hacc_mem
          have hi0 : i = 0 := by simp at hi_mem; exact hi_mem
          subst hi0; simp only [BitVec.add_zero]
          have hstk : stack e (sp0 - 104#64 + BitVec.ofNat 64 off) := by
            have h104 : (sp0 - 104#64).toNat = sp0.toNat - 104 := bv_sub_toNat (by omega)
            dsimp only [sp0] at h104 ⊢
            exact stack_of_sub_range e hsb _ (by rw [bv_add_toNat (by rw [h104]; omega), h104]; omega)
              (by rw [bv_add_toNat (by rw [h104]; omega), h104]; omega)
          dsimp only at hnotStk; rw [BitVec.add_zero] at hnotStk; exact absurd hstk hnotStk
        · simp at hacc_mem
        · simp at hacc_mem
      · rw [hmid] at h3; simp at h3; rcases h3 with rfl | rfl | rfl <;> simp at hacc_mem
      · have hc := (hconf ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, ↓reduceIte] at hc
        rcases hc with hdig' | hstk'
        · exact Or.inl hdig'
        · exact absurd hstk' hnotStk
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · simp at hacc_mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl <;> simp at hw
        · simp at hacc_mem
    · -- reads
      intro p hp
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
      rcases hev with h1 | h2 | (h3 | h4) | h5
      · simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl <;> simp at hw
        · simp at hacc_mem
        · simp only [List.mem_singleton] at hacc_mem
          subst hacc_mem
          exact Or.inl (Or.inr (lengthByteWithin hlenFits hi_mem))
        · simp at hacc_mem
        · simp at hacc_mem
        · simp only [List.mem_singleton] at hacc_mem; subst hacc_mem; simp at hw
        · simp at hacc_mem
        · simp only [List.mem_singleton] at hacc_mem; subst hacc_mem; simp at hw
        · simp only [List.mem_singleton] at hacc_mem; subst hacc_mem; simp at hw
        · simp at hacc_mem
        · simp at hacc_mem
      · dsimp only [loopStepEvents, loopIterEvents] at h2; rw [List.mem_flatMap] at h2
        rcases h2 with ⟨off, hoff, hev_off⟩
        rw [List.mem_range] at hoff
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_off
        rcases hev_off with rfl | rfl | rfl | rfl
        · simp at hacc_mem; subst hacc_mem
          have hi0 : i = 0 := by simp at hi_mem; exact hi_mem
          subst hi0; simp only [BitVec.add_zero]
          apply Or.inl; apply Or.inl; unfold Within addr
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hbytesFits; omega)]
          simpa [Nat.sub_self] using (by omega : a.bytes ≤ a.bytes + off ∧ a.bytes + off < a.bytes + (a.byteCount m))
        · simp at hacc_mem; subst hacc_mem; simp at hw
        · simp at hacc_mem
        · simp at hacc_mem
      · rw [hmid] at h3; simp at h3; rcases h3 with rfl | rfl | rfl <;> simp at hacc_mem
      · have hc := (hconf ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hc
        rcases hc with hstk' | himg'
        · exact absurd hstk' hnotStk
        · exact absurd himg' hnotImg
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · simp at hacc_mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl
          · dsimp only at hi_mem hnotStk
            have hstk : stack e (sp1 + BitVec.ofNat 64 i) := by
              dsimp only [sp1, sp0] at hsp1_nat ⊢
              exact stack_of_sub_range e hsb _
                (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
                (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
            exact absurd hstk hnotStk
          · dsimp only at hi_mem hnotStk
            have hstk : stack e (sp1 + 8#64 + BitVec.ofNat 64 i) := by
              have hadd : sp1 + 8#64 + BitVec.ofNat 64 i = sp1 + BitVec.ofNat 64 (8 + i) := by bv_omega
              rw [hadd]
              dsimp only [sp1, sp0] at hsp1_nat ⊢
              exact stack_of_sub_range e hsb _
                (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
                (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega)
            have hsp1_8 : sp1 + 8#64 = sp0 - 136#64 := by dsimp only [sp1]; bv_omega
            rw [← hsp1_8] at hnotStk
            exact absurd hstk hnotStk
        · simp at hacc_mem
    · -- unchanged
      intro p hnw _hnr hns
      exact (show f.mem.read8 p = e.state.mem.read8 p by
        simp [Arm64.Memory.read8, hunch p hnw hns]).trans (hmem0 p)
    · -- calls
      intro c hc
      dsimp only [project, calls] at hc
      rw [List.mem_filterMap] at hc
      rcases hc with ⟨ev, hev, htarget⟩
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | h2 | (h3 | h4) | h5
      · simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at htarget
      · dsimp only [loopStepEvents, loopIterEvents] at h2; rw [List.mem_flatMap] at h2
        rcases h2 with ⟨off, _, hev_off⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_off
        rcases hev_off with rfl | rfl | rfl | rfl <;> simp at htarget
      · rw [hmid] at h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with h3 | h3 | h3 <;> rw [h3] at htarget
        · simp at htarget
        · simp at htarget
        · simp only [Option.map_some, Option.some.injEq] at htarget
          rw [← htarget, hcalleeSha]; simp [spec, Sha256Short.spec]
      · rw [(hconf ev h4).1] at htarget; simp at htarget
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl <;> simp at htarget
    · -- stack
      dsimp only [project]
      apply stackUse_le_of_all
      intro ev hev
      simp only [obs, List.mem_append] at hev
      rcases hev with h1 | h2 | (h3 | h4) | h5
      · simp only [preEvs, List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [BitVec.sub_self]; dsimp only [spec, Sha256Short.spec]; simp
        all_goals (dsimp only [spec, Sha256Short.spec]; rw [sub_sub_self_144]; decide)
      · dsimp only [loopStepEvents, loopIterEvents] at h2; rw [List.mem_flatMap] at h2
        rcases h2 with ⟨off, _, hev_off⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev_off
        rcases hev_off with rfl | rfl | rfl | rfl <;>
          (dsimp only [spec, Sha256Short.spec]; rw [sub_sub_self_144]; decide)
      · rw [hmid] at h3; simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
        rcases h3 with rfl | rfl | rfl <;>
          (dsimp only [spec, Sha256Short.spec]; rw [sub_sub_self_144]; decide)
      · exact (hconf ev h4).2.2
      · rw [hpostEv] at h5; simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · dsimp only [spec, Sha256Short.spec]; rw [sub_sub_self_144]; decide
        · dsimp only [spec, Sha256Short.spec]; rw [sub_sub_self_144]; decide
        · rw [BitVec.sub_self]; dsimp only [spec, Sha256Short.spec]; simp
    · -- steps
      dsimp only [project]
      have hpre_len : preEvs.length = 11 := rfl
      simp only [obs, List.length_append, hpre_len, loopStepEvents_length, hmid, hpostEv,
        List.length_cons, List.length_nil]
      change _ ≤ 9000
      omega
  have hret : Returned e f := ⟨hf_pc, hf_sp, hf_nv, hf_x18⟩
  have hlen : obs.length ≤ stepBound m a := by
    have hpre_len : preEvs.length = 11 := rfl
    simp only [obs, List.length_append, hpre_len, loopStepEvents_length, hmid, hpostEv,
      List.length_cons, List.length_nil]
    change _ ≤ 9000
    omega
  refine ⟨obs, f, hwAll, hguar, hret, hlen, hf_run, hf_platform, hunch, evsSha, obsActual, sSha, outSha, ?_, hevs_sha, hci,
    hs_pc, hs_sp, hs_x0, hs_x1, hs_x30, hs_off, hobs⟩
  dsimp only [obs, preEvs]
  rw [hmid, hpostEv, show sp0 - 136#64 = sp1 + 8#64 from by dsimp [sp1]; bv_omega]
  simp only [sp0, sp1, List.append_assoc]

/-- Compose the same physical SHA execution with callers that retain live
stack slots or executable bytes outside the digest and callee frame. -/
theorem runWithFrame (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hadm : machine.admissible e m a) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧
      f.status = .Running ∧
      (∀ p, ¬Within a.digest 32 p → ¬stack e p → f.mem.cells p = e.state.mem.cells p) := by
  obtain ⟨evs, f, walked, guarantees, returned, _, alive, _, frame, _⟩ :=
    eval_fn e m a hent hadm.1 hadm.2
  exact ⟨evs, f, walked, guarantees, returned, alive, frame⟩

theorem runPreserved (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hadm : machine.admissible e m a) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      Returned e f ∧ f.status = .Running ∧ preservedState f = preservedState e.state := by
  obtain ⟨evs, f, walked, guarantees, returned, _, alive, fp, _⟩ :=
    eval_fn e m a hent hadm.1 hadm.2
  exact ⟨evs, f, walked, guarantees, returned, alive, fp⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  obtain ⟨evs, f, hwalk, hguar, hret, _hlen, _⟩ := eval_fn e m a hent hfix hadm
  refine ⟨⟨f, project e f evs, evs, hwalk, rfl⟩, ?_⟩
  intro f' run' ⟨evs', hw', hproj⟩
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk hw'
  rw [hproj]
  exact ⟨hguar, hret⟩

/-- The physical SHA trace depends on the linked layout, entry stack and byte
count. Admissibility supplies the three pointer registers independently. -/
theorem pairedEvents (e1 e2 : Contract.Env) (m1 m2 : Lantern.Reference.Memory) (a : Args)
    (f1 f2 : Arm64.State) (evs1' evs2' : List Event)
    (hent1 : entry m1 a) (hent2 : entry m2 a)
    (ha1 : machine.admissible e1 m1 a) (ha2 : machine.admissible e2 m2 a)
    (hbase : e1.base = e2.base) (htext : e1.textBytes = e2.textBytes)
    (hsp : e1.state.sp = e2.state.sp) (hcount : a.byteCount m1 = a.byteCount m2)
    (hw1' : DWalk e1.prog e1.mkEvent 0 e1.state f1 evs1')
    (hw2' : DWalk e2.prog e2.mkEvent 0 e2.state f2 evs2') :
    evs1' = evs2' ∧ ∀ ev ∈ evs1', ev.target = none ∨ ev.target = some (shaAddress e1) := by
  obtain ⟨hfix1, hadm1⟩ := ha1
  obtain ⟨hfix2, hadm2⟩ := ha2
  obtain ⟨evs1, f1', hw1, _, _, _, _, _, _, evsSha1, obs1, sSha1, outSha1, hevs1, hevsSha1, hci1,
      hs1_pc, hs1_sp, hs1_x0, hs1_x1, hs1_x30, hs1_off, hobs1⟩ :=
    eval_fn e1 m1 a hent1 hfix1 hadm1
  obtain ⟨evs2, f2', hw2, _, _, _, _, _, _, evsSha2, obs2, sSha2, outSha2, hevs2, hevsSha2, hci2,
      hs2_pc, hs2_sp, hs2_x0, hs2_x1, hs2_x30, hs2_off, hobs2⟩ :=
    eval_fn e2 m2 a hent2 hfix2 hadm2
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw1 hw1'
  obtain ⟨rfl, rfl⟩ := DWalk.unique hw2 hw2'
  have hShaAddress : shaAddress e1 = shaAddress e2 := by simp [shaAddress, shaOffset, hbase, htext]
  have hci2' : Crypto.ARM64.Imported.CallInputs (shaAddress e1) sSha2 (bytesAt m2 a.bytes (a.byteCount m2)) := by
    rw [hShaAddress]; exact hci2
  have hpubCall : Crypto.ARM64.Imported.SamePublicCall sSha1 sSha2 :=
    { input := by rw [hs1_x0, hs2_x0, hsp]
      output := by rw [hs1_x1, hs2_x1]
      stack := by rw [hs1_sp, hs2_sp, hsp]
      link := by rw [hs1_x30, hs2_x30, hbase]
      offset := by rw [hs1_off, hs2_off] }
  have hcnt_eq : (bytesAt m1 a.bytes (a.byteCount m1)).size = (bytesAt m2 a.bytes (a.byteCount m2)).size := by
    rw [bytesAt_size, bytesAt_size, hcount]
  have hobs2' : Crypto.ARM64.Imported.runWordsObserved
      (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m2 a.bytes (a.byteCount m2)).size)) sSha2 =
      some (outSha2, obs2) := hobs2
  obtain ⟨hobs_eq, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal (shaAddress e1) sSha1 sSha2
      (bytesAt m1 a.bytes (a.byteCount m1)) (bytesAt m2 a.bytes (a.byteCount m2))
      hci1 hci2' hpubCall hcnt_eq outSha1 outSha2 obs1 obs2 hobs1 hobs2'
  have hevsSha_eq : evsSha1 = evsSha2 := by rw [hevsSha1, hevsSha2, hobs_eq]
  have hevs_eq : evs1 = evs2 := by
    rw [hevs1, hevs2, hbase, hsp, hShaAddress, hcount, hevsSha_eq]

  refine ⟨hevs_eq, ?_⟩
  intro ev h
  rw [hevs1] at h
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with ((((pre | cp) | call) | crypto) | post)
  · rcases pre with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  · simp only [loopStepEvents, List.mem_flatMap] at cp
    obtain ⟨_, _, member⟩ := cp
    simp only [loopIterEvents, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact Or.inl rfl
  · rcases call with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [hevsSha1, List.mem_map] at crypto
    obtain ⟨_, _, rfl⟩ := crypto
    exact Or.inl rfl
  · rcases post with rfl | rfl | rfl <;> exact Or.inl rfl

theorem publicTrace : spec.PublicTrace machine := by
  intro e1 e2 m1 m2 a f1 f2 r1 r2 hent1 hent2 adm1 adm2 hpub hpubMem hex1 hex2
  have hcount := public_byteCount hent1.2.2.2.2.2.2.2.1
    (fun p hp => hpubMem p hp (by simp [spec, Sha256Short.spec]))
  rcases hex1 with ⟨evs1, hw1, hp1⟩
  rcases hex2 with ⟨evs2, hw2, hp2⟩
  rcases hpub with ⟨hbase, htext, _, hsb, _, hsp, _⟩
  obtain ⟨hevs_eq, targets⟩ :=
    pairedEvents e1 e2 m1 m2 a f1 f2 evs1 evs2 hent1 hent2 adm1 adm2 hbase htext hsp hcount hw1 hw2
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

  have hCalls : calls e1 evs1 = calls e2 evs2 := by
    have hShaAddress : shaAddress e1 = shaAddress e2 := by simp [shaAddress, shaOffset, hbase, htext]
    have name1 : e1.calleeName (shaAddress e1) = "crypto_sha256" := adm1.1.2.2.2.2.1
    have name2 : e2.calleeName (shaAddress e1) = "crypto_sha256" := by
      rw [hShaAddress]; exact adm2.1.2.2.2.2.1
    rw [← hevs_eq]
    unfold calls
    have hmap (ev : Event) (member : ev ∈ evs1) :
        ev.target.map e1.calleeName = ev.target.map e2.calleeName := by
      rcases targets ev member with target | target
      · rw [target]; rfl
      · rw [target]; simp [name1, name2]
    have congr (xs : List Event)
        (hx : ∀ ev ∈ xs, ev.target.map e1.calleeName = ev.target.map e2.calleeName) :
        xs.filterMap (fun ev => ev.target.map e1.calleeName) =
          xs.filterMap (fun ev => ev.target.map e2.calleeName) := by
      induction xs with
      | nil => rfl
      | cons ev rest ih =>
        have tail := ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))
        simp only [List.filterMap_cons, hx ev List.mem_cons_self, tail]
    exact congr evs1 hmap
  rw [hp1, hp2]
  exact ⟨hdata_eq false, hdata_eq true, hCalls, rfl, congrArg List.length hevs_eq⟩

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShaBase : BitVec 64 := wBase + 84#64
private def wSp : BitVec 64 := 0x400000#64
private def wRet : BitVec 64 := 0x500000#64
private def wArgs : Args := ⟨0x200000, 0x200100, 0x300000⟩

private def wProg : Arm64.Program := Arm64.Program.ofWords wBase (linkedWords 84) [] Arm64.noSyscalls
private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 84 then
        some (some Perm.rx, wProg.code[p.toNat - wBase.toNat]!)
      else if wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - wShaBase.toNat]!)
      else if wSp.toNat - 560 ≤ p.toNat ∧ p.toNat < wSp.toNat then
        some (some Perm.rw, 0#8)
      else if 0x200100 ≤ p.toNat ∧ p.toNat < 0x200108 then
        some (some Perm.rw, 0#8)
      else if 0x300000 ≤ p.toNat ∧ p.toNat < 0x300020 then
        some (some Perm.rw, 0#8)
      else none }

private def wMemory : Lantern.Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := ((RegFile.empty.write 0#5 (addr wArgs.bytes)).write 1#5 (addr wArgs.length)).write 2#5 (addr wArgs.digest)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 84 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    mkEvent := mkEvent
    stackBytes := 560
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
  have hlen : wProg.code.length = 84 := by change (Arm64.Program.ofWords wBase (linkedWords 84)).code.length = 84; rw [ofWords_code_length, linkedWords_length]
  have hbase : wProg.base = wBase := rfl
  refine codeLoaded_of_cells_fn wProg wMem 84 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = wBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [show wBase.toNat = 0x100000 from rfl]; omega)]
  have hc1 : wBase.toNat ≤ (wProg.base + BitVec.ofNat 64 i).toNat ∧
      (wProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 84 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wProg.base + BitVec.ofNat 64 i).toNat - wBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_left hc1, hidx]

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  have hbase : wShaProg.base = wShaBase := rfl
  have hsha_nat : wShaBase.toNat = 0x100054 := rfl
  have hbase_nat : wBase.toNat = 0x100000 := rfl
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by rw [hbase]; decide) hlen (by rw [hbase]; decide) (fun i _hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = wShaBase.toNat + i := by
    rw [hbase, bv_add_toNat (by rw [hsha_nat]; omega)]
  have hnot1 : ¬(wBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wBase.toNat + 84) := by
    rw [hp, hsha_nat, hbase_nat]; omega
  have hc2 : wShaBase.toNat ≤ (wShaProg.base + BitVec.ofNat 64 i).toNat ∧
      (wShaProg.base + BitVec.ofNat 64 i).toNat < wShaBase.toNat + 896 := by
    rw [hp]; exact ⟨Nat.le_add_right _ _, by omega⟩
  have hidx : (wShaProg.base + BitVec.ofNat 64 i).toNat - wShaBase.toNat = i := by rw [hp]; omega
  dsimp only [wMem]
  rw [ite_eq_right hnot1, ite_eq_left hc2, hidx]

end Witness

private theorem wCount : wArgs.byteCount wMemory = 0 := by decide

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_⟩
  · change entry wMemory wArgs
    unfold entry
    rw [wCount]
    unfold Fits Apart wArgs
    decide
  · refine ⟨⟨by decide, rfl, rfl, rfl, rfl, wShaProg_loaded, by decide⟩, ?_⟩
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
      change wSp.toNat - 560 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      rw [show wSp.toNat = 0x400000 from rfl] at hp
      refine ⟨?_, ?_, ?_⟩
      · intro hc; unfold image Within at hc
        change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (84 + 896) at hc
        rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
      · intro hr; change (Within wArgs.bytes (wArgs.byteCount wMemory) p ∨ Within wArgs.length 8 p) at hr
        rw [wCount] at hr
        unfold Within wArgs at hr; dsimp only at hr; omega
      · intro hw; change Within wArgs.digest 32 p at hw
        unfold Within wArgs at hw; dsimp only at hw; omega
    · intro p hw hc
      change Within wArgs.digest 32 p at hw
      unfold Within wArgs at hw; dsimp only at hw
      unfold image Within at hc
      change wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + (84 + 896) at hc
      rw [show wBase.toNat = 0x100000 from rfl] at hc; omega
    · intro p hp
      unfold stack at hp
      change wSp.toNat - 560 ≤ p.toNat ∧ p.toNat < wSp.toNat at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 84) := by
        rw [show wBase.toNat = 0x100000 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100054 from rfl, show wSp.toNat = 0x400000 from rfl] at *; omega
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
      change (Within wArgs.bytes (wArgs.byteCount wMemory) p ∨ Within wArgs.length 8 p) at hp
      rw [wCount] at hp
      have hp' : 0x200100 ≤ p.toNat ∧ p.toNat < 0x200108 := by
        unfold Within wArgs at hp
        dsimp only at hp
        omega
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 84) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100054 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 560 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        simp only [wMem, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_left hp']
      simp [wEnv, wState, Arm64.Memory.canRead, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Arm64.Perm.rw, Arm64.Perm.rwx]
    · intro p hp
      change Within wArgs.digest 32 p at hp
      unfold Within wArgs at hp; dsimp only at hp
      have hnot1 : ¬(wBase.toNat ≤ p.toNat ∧ p.toNat < wBase.toNat + 84) := by
        rw [show wBase.toNat = 0x100000 from rfl]; omega
      have hnot2 : ¬(wShaBase.toNat ≤ p.toNat ∧ p.toNat < wShaBase.toNat + 896) := by
        rw [show wShaBase.toNat = 0x100054 from rfl]; omega
      have hnot3 : ¬(wSp.toNat - 560 ≤ p.toNat ∧ p.toNat < wSp.toNat) := by
        rw [show wSp.toNat = 0x400000 from rfl]; omega
      have hcell : wMem.cells p = some (some Perm.rw, 0#8) := by
        dsimp only [wMem]
        have hnot4 : ¬(0x200100 ≤ p.toNat ∧ p.toNat < 0x200108) := by omega
        rw [ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_right hnot3, ite_eq_right hnot4, ite_eq_left hp]
      have hmemRw : wMem.perm p = some Perm.rw ∧ wMem.isLazyFree p = false := by
        simp only [Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell]
        exact ⟨rfl, rfl⟩
      simp only [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
        Arm64.Memory.allNoLazyFree, wEnv, wState, hmemRw.1, hmemRw.2]
      exact ⟨rfl, rfl⟩

end Lantern.Proofs.ARM64.lantern_sha256_short

namespace Lantern.ARM64.lantern_sha256_short

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Sha256Short.Args :=
  Lantern.Proofs.ARM64.lantern_sha256_short.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Sha256Short.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_sha256_short.stepBound

theorem equal :
    Lantern.Reference.Sha256Short.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_sha256_short.equal

theorem publicTrace :
    Lantern.Reference.Sha256Short.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_sha256_short.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.Sha256Short.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_sha256_short.nonVacuity

end Lantern.ARM64.lantern_sha256_short
