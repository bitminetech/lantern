import LanternProofs.ARM64.lantern_sha256_at.Prepare
import LanternReference.Sha256At
import LanternProofs.ARM64.Contract
import LanternProofs.ARM64.Helpers
import LanternProofs.ARM64.CryptoCall
import Proofs.ARM64.ImportedSafeCall
import Proofs.ARM64.ImportedConfidentialCall

/-!
Formal ARM64 equivalence (`equal`), public-trace non-interference (`publicTrace`), and
non-vacuity (`nonVacuity`) proofs for `lantern_sha256_at`
(`docs/reference/networking.md`, Role L0, `gloas..gloas` × `mainnet`/`minimal`, calls `crypto_sha256`).
-/
namespace Lantern.Proofs.ARM64.lantern_sha256_at

open Arm64
open Lantern.Models.ARM64
open Lantern.Models.ARM64.lantern_sha256_at
open Lantern.Reference
open Lantern.Reference.ExternalBridge
open Lantern.Reference.Sha256At
open Lantern.Contract
open Lantern.Proofs.ARM64.Contract
open Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.CryptoCall

private theorem bytesAt_getElem (m : Lantern.Reference.Memory) (a n i : Nat) (hi : i < n) :
    (bytesAt m a n)[i]'(by rw [bytesAt_size]; exact hi) = byteAt m (a + i) := by
  change (List.map (fun i => byteAt m (a + i)) (List.range n)).toArray[i]'(by simp [hi]) = byteAt m (a + i)
  simp

private theorem bytesAt_get! (m : Lantern.Reference.Memory) (a n k : Nat) (hk : k < n) :
    (bytesAt m a n).get! k = byteAt m (a + k) := by
  have hsz : k < (bytesAt m a n).data.size := by
    change k < (bytesAt m a n).size; rw [bytesAt_size]; exact hk
  change (bytesAt m a n).data[k]! = byteAt m (a + k)
  rw [getElem!_pos (bytesAt m a n).data k hsz]
  exact bytesAt_getElem m a n k hk

def stepBound (_ : Lantern.Reference.Memory) (a : Args) : Nat :=
  530 + 4000 * ((a.length + 8) / 64 + 1)

def mkEvent (inst : Arm64.Instr) (s : Arm64.State) : Event :=
  { pc := s.pc
    low := s.sp
    accesses := dataAccesses inst s
    target := match inst with
      | .bl offset => some (s.pc + offset)
      | .blr rn => some (s.readReg64 rn)
      | _ => none }

def shaOffset (e : Contract.Env) : Nat := e.textBytes - 896

def shaAddress (e : Contract.Env) : BitVec 64 := e.base + BitVec.ofNat 64 (shaOffset e)

def callDisp (e : Contract.Env) : BitVec 64 := shaAddress e - (e.base + 56#64)

def linkedArr (e : Contract.Env) : Array (BitVec 32) := Linked.relocatedWords (callDisp e)

def linkedWords (e : Contract.Env) : List (BitVec 32) := (linkedArr e).toList

theorem linkedArr_size (e : Contract.Env) : (linkedArr e).size = 19 := by
  simp [linkedArr, Linked.relocatedWords, Linked.bodySize]

theorem linkedWords_length (e : Contract.Env) : (linkedWords e).length = 19 := by
  simp [linkedWords, linkedArr_size]

def fixEnv (e : Contract.Env) : Prop :=
  76 ≤ shaOffset e ∧ e.entryOffset = 0 ∧ e.mkEvent = mkEvent ∧
  e.prog = Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls ∧
  e.calleeName (shaAddress e) = "crypto_sha256" ∧
  (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded e.state.mem ∧
  decode (linkedArr e)[14]! = some (.bl (callDisp e))

private def platformState (s : Arm64.State) := (s.vregs, s.fpsr, s.tpidrEl0)

private def ReturnedWithPlatform (e : Contract.Env) (f : Arm64.State) : Prop :=
  Returned e f ∧ platformState f = platformState e.state

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.ARM64.Contract.machine spec argsList fixEnv with returned := ReturnedWithPlatform }

/-! ## Decoded Instructions -/

private def i0 : Arm64.Instr := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xfffffffffffffff0#64)
private def i1 : Arm64.Instr := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false
private abbrev i2 : Arm64.Instr := .addSubShift .W64 .SUB (.gpr 4#5) (.gpr 1#5) (.gpr 0#5) .LSL 0
private abbrev i3 : Arm64.Instr := .addSubShift .W64 .ADD (.gpr 5#5) (.gpr 4#5) (.gpr 2#5) .LSL 0
private def i4 : Arm64.Instr := .stp .W64 (.gpr 5#5) (.gpr 4#5) (.Offset (.gpr 0#5) 0#64)
private def i5 : Arm64.Instr := .str .X64 (.gpr 2#5) (.Offset (.gpr 0#5) 0x10#64)
private def i6 : Arm64.Instr := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 3#5) .LSL 0
private def i7 (e : Contract.Env) : Arm64.Instr := .bl (callDisp e)
private abbrev iResume : Arm64.Instr := .b 8#64
private def i8 : Arm64.Instr := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x10#64)
private def i9 : Arm64.Instr := .ret (.gpr 30#5)

private theorem dec0 (e : Contract.Env) : decode (linkedArr e)[0]! = some i0 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 0 ≠ 14))] using
    (show decode words0[0]! = some i0 from by decide)

private theorem dec1 (e : Contract.Env) : decode (linkedArr e)[1]! = some i1 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 1 ≠ 14))] using
    (show decode words0[1]! = some i1 from by decide)

private theorem dec4 (e : Contract.Env) : decode (linkedArr e)[11]! = some i4 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 11 ≠ 14))] using
    (show decode words0[11]! = some i4 from by decide)

private theorem dec5 (e : Contract.Env) : decode (linkedArr e)[12]! = some i5 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 12 ≠ 14))] using
    (show decode words0[12]! = some i5 from by decide)

private theorem dec6 (e : Contract.Env) : decode (linkedArr e)[13]! = some i6 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 13 ≠ 14))] using
    (show decode words0[13]! = some i6 from by decide)

private theorem dec8 (e : Contract.Env) : decode (linkedArr e)[17]! = some i8 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 17 ≠ 14))] using
    (show decode words0[17]! = some i8 from by decide)

private theorem dec9 (e : Contract.Env) : decode (linkedArr e)[18]! = some i9 := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 18 ≠ 14))] using
    (show decode words0[18]! = some i9 from by decide)

private theorem decodeResume (e : Contract.Env) : decode (linkedArr e)[15]! = some iResume := by
  simpa only [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ (Ne.symm (by decide : 15 ≠ 14))] using
    Linked.branches.2.2

private theorem decodeFixed (e : Contract.Env) (k : Nat) (h : k ≠ 14) :
    decode (linkedArr e)[k]! = decode words0[k]! := by
  rw [linkedArr, Linked.relocatedWords, Array.getElem!_set!_ne words0 _ _ _ h.symm]

private theorem codeLoaded_ofWords_noSyscalls (base : BitVec 64) (words : List (BitVec 32)) (m : Arm64.Memory) :
    (Arm64.Program.ofWords base words [] Arm64.noSyscalls).CodeLoaded m ↔
      (Arm64.Program.ofWords base words).CodeLoaded m := by
  simp only [Arm64.Program.CodeLoaded, Arm64.Program.ofWords]

private theorem fetch_linked (e : Contract.Env) (mem : Arm64.Memory)
    (hcl : (Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).CodeLoaded mem)
    (k : Fin 19) (inst : Arm64.Instr)
    (hdec : decode (linkedArr e)[k.val]! = some inst) :
    (Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).fetchMem
      mem (e.base + BitVec.ofNat 64 (4 * k.val)) = some inst := by
  have hcl' : (Arm64.Program.ofWords e.base (linkedArr e).toList).CodeLoaded mem :=
    (codeLoaded_ofWords_noSyscalls e.base (linkedWords e) mem).mp hcl
  have hk : k.val < (linkedArr e).size := by rw [linkedArr_size]; exact k.isLt
  have hf := fetch_word_at e.base (linkedArr e) mem hcl' ⟨k.val, hk⟩
  rw [getElem!_pos (linkedArr e) k.val hk] at hdec
  exact hf.trans hdec

/-! ## Arithmetic, Stack & Memory Helpers -/

private theorem pc_setPC_local (s : Arm64.State) (pc : BitVec 64) :
    (s.setPC pc).pc = pc := rfl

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

private theorem stack_of_sub_range (e : Contract.Env) (hbound : e.stackBytes = 432)
    (p : BitVec 64)
    (hlo : e.state.sp.toNat - 432 ≤ p.toNat) (hhi : p.toNat < e.state.sp.toNat) :
    stack e p := by
  refine ⟨?_, hhi⟩
  rw [hbound]; exact hlo

private theorem shaOff_end (e : Contract.Env) (hoff : 76 ≤ shaOffset e) :
    shaOffset e + 896 = e.textBytes := by unfold shaOffset at *; omega

private theorem shaAddr_toNat (e : Contract.Env) (hoff : 76 ≤ shaOffset e)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) :
    (shaAddress e).toNat = e.base.toNat + shaOffset e := by
  have hEnd := shaOff_end e hoff
  unfold shaAddress
  exact bv_add_toNat (by omega)

private theorem shaBase_image (e : Contract.Env) (htext : 76 ≤ shaOffset e)
    (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64) (p : BitVec 64)
    (hp : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Contains p) :
    image e p := by
  have hs := shaAddr_toNat e htext hplaced
  have hEnd := shaOff_end e htext
  have h1 := hp.1
  have h2 := hp.2
  dsimp only [Crypto.ARM64.Imported.callerImage] at h1 h2
  rw [hs] at h1 h2
  exact ⟨by omega, by omega⟩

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

private theorem callerLoaded_of_pres (e : Contract.Env) (m : Arm64.Memory)
    (htext : 76 ≤ shaOffset e) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hbaseEq : e.prog = Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls)
    (hcl0 : e.prog.CodeLoaded e.state.mem)
    (hcells : ∀ p, image e p → m.cells p = e.state.mem.cells p) :
    e.prog.CodeLoaded m := by
  rw [hbaseEq]
  apply codeLoaded_of_mem_eq (by simpa [hbaseEq] using hcl0)
  intro i hi
  have hlen : (Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).code.length = 76 := by
    change (Arm64.Program.ofWords e.base (linkedWords e)).code.length = 76
    rw [ofWords_code_length, linkedWords_length]
  have hEnd := shaOff_end e htext
  have hp : (e.base + BitVec.ofNat 64 i).toNat = e.base.toNat + i := by
    rw [bv_add_toNat (by rw [hlen] at hi; omega)]
  have himg : image e (e.base + BitVec.ofNat 64 i) := by
    refine ⟨by rw [hp]; omega, by rw [hp]; rw [hlen] at hi; omega⟩
  have hbase_w : (Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).base = e.base := rfl
  rw [hbase_w]
  exact hcells _ himg

private theorem shaLoaded_of_pres (e : Contract.Env) (m : Arm64.Memory)
    (htext : 76 ≤ shaOffset e) (hplaced : e.base.toNat + e.textBytes ≤ 2 ^ 64)
    (hcl0 : (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded e.state.mem)
    (hcells : ∀ p, image e p → m.cells p = e.state.mem.cells p) :
    (Crypto.ARM64.Imported.program (shaAddress e)).CodeLoaded m := by
  apply codeLoaded_of_mem_eq hcl0
  intro i hi
  have hlen : (Crypto.ARM64.Imported.program (shaAddress e)).code.length = 896 :=
    Crypto.ARM64.Imported.program_code_length _
  have hsNat := shaAddr_toNat e htext hplaced
  have hEnd := shaOff_end e htext
  have hvalid : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Valid := by
    show (shaAddress e).toNat + 896 ≤ 2 ^ 64
    rw [hsNat]; omega
  have hc : (Crypto.ARM64.Imported.callerImage (shaAddress e)).Contains ((shaAddress e) + BitVec.ofNat 64 i) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ hvalid i (by rw [hlen] at hi; exact hi)
  have himg := shaBase_image e htext hplaced _ hc
  have hbase_s : (Crypto.ARM64.Imported.program (shaAddress e)).base = shaAddress e := rfl
  rw [hbase_s]
  exact hcells _ himg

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

private theorem read64_write64_eq (m : Arm64.Memory) (a : Nat) (v : BitVec 64) (hfit : Fits a 8) :
    (m.write64 (addr a) v).read64 (addr a) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_toNat_eq_u64At (m.write64 (addr a) v) _ (fun _ => rfl) a, readLE_write64 m a v hfit]

private theorem stack_of_sp1_off (e : Contract.Env) (hsb : e.stackBytes = 432)
    (hroom : 432 ≤ e.state.sp.toNat) (off j : Nat) (hoff : off + j < 16) :
    stack e (e.state.sp - 16#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have h16 : (e.state.sp - 16#64).toNat = e.state.sp.toNat - 16 := bv_sub_toNat (by omega)
  have hoff_nat : (e.state.sp - 16#64 + BitVec.ofNat 64 off).toNat = e.state.sp.toNat - 16 + off := by
    rw [bv_add_toNat (by rw [h16]; omega), h16]
  have htot : (e.state.sp - 16#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat =
      e.state.sp.toNat - 16 + off + j := by
    rw [bv_add_toNat (by rw [hoff_nat]; omega), hoff_nat]
  refine ⟨?_, by rw [htot]; omega⟩
  rw [hsb, htot]; omega

private theorem sub_sub_self_16 (sp0 : BitVec 64) : sp0 - (sp0 - 16#64) = 16#64 := by bv_omega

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

/-! ## Instruction Execution Lemmas -/

private theorem exec_addSub_add_noflags (rd rn : Arm64.Reg) (imm12 : BitVec 12) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .ADD rd rn imm12 false) s =
      (s.writeReg64 rd (s.readReg64 rn + imm12.zeroExtend 64)).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_false_res,
    State.writeReg, State.readReg]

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

private theorem exec_sub_rr (rd rn rm : BitVec 5) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubShift .W64 .SUB (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) - s.readReg64 (.gpr rm))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, shiftVal, shift64, evalAddSub,
    State.writeReg, State.readReg]
  congr 2
  unfold AddWithCarry64; dsimp only
  apply BitVec.eq_of_toNat_eq
  have hx := (s.readReg64 (.gpr rn)).isLt
  have hy := (s.readReg64 (.gpr rm)).isLt
  simp [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_setWidth]
  omega

private theorem exec_add_rr (rd rn rm : BitVec 5) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubShift .W64 .ADD (.gpr rd) (.gpr rn) (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rn) + s.readReg64 (.gpr rm))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execAddSubShift, shiftVal, shift64, evalAddSub,
    addWithCarry64_false_res, State.writeReg, State.readReg]

private theorem exec_mov_rr (rd rm : BitVec 5) (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0) s =
      (s.writeReg64 (.gpr rd) (s.readReg64 (.gpr rm))).advancePC := by
  simp [Arm64.execInstWithSvc, Arm64.execLogicalShift, shiftVal, shift64, evalLogical,
    State.writeReg, State.readReg]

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

private theorem exec_str_gpr_x64 (rn rt : BitVec 5) (off : BitVec 64) (s : Arm64.State)
    (hcw : s.mem.canWrite (s.readReg64 (.gpr rn) + off) 8 = true) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.str .X64 (.gpr rt) (.Offset (.gpr rn) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr rn) + off) (s.readReg64 (.gpr rt)))).advancePC := by
  have hc : Arm64.checkAddrSPAligned s (.Offset (.gpr rn) off) = true := rfl
  have hev : Arm64.evalAddrMode s (.Offset (.gpr rn) off) = (s.readReg64 (.gpr rn) + off, none) := rfl
  simp only [Arm64.execInstWithSvc, Arm64.execStr, hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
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

private theorem fetchMem_ofWords_eq (base1 base2 : BitVec 64) (w1 w2 : List (BitVec 32))
    (sym1 sym2 : List (String × BitVec 64)) (svc1 svc2 : Arm64.State → Arm64.State)
    (m : Arm64.Memory) (pc : BitVec 64) :
    (Arm64.Program.ofWords base1 w1 sym1 svc1).fetchMem m pc =
      (Arm64.Program.ofWords base2 w2 sym2 svc2).fetchMem m pc := by
  simp [Arm64.Program.fetchMem, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
    Arm64.Program.ofWords]

/-! ## Bridging `runWordsObserved` and `DWalk` -/

private def toModelAccess (a : Crypto.ARM64.Imported.DataAccess) : Lantern.Models.ARM64.DataAccess :=
  ⟨a.write, a.address, a.bytes⟩

private def obsToEvent (obs : Crypto.ARM64.Imported.InstructionObservation) : Event :=
  { pc := obs.pc
    low := obs.sp
    accesses := obs.accesses.map toModelAccess
    target := none }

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
        have hstep := DWalk.step (prog := Crypto.ARM64.Imported.program base) (mkEv := mkEvent)
          beforeRunning hfetched hinner (by rw [heval, hdepth]; exact ihWalk)
        rw [List.map_cons, ← mkEvent_of_permitted instruction s allowed]
        exact hstep

/-! ## Caller Pre-Call Events & Evaluation -/

def preEvents (e : Contract.Env) (sp0 : BitVec 64) (a : Args) : List Event :=
  [ { pc := e.base, low := sp0, accesses := [⟨true, sp0 - 16#64, 8⟩, ⟨true, sp0 - 8#64, 8⟩], target := none },
    { pc := e.base + 4#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 8#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 12#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 16#64, low := sp0 - 16#64, accesses := [⟨false, addr a.lengthAddr, 8⟩], target := none },
    { pc := e.base + 20#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 24#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 28#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 32#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 36#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 40#64, low := sp0 - 16#64, accesses := [], target := none },
    { pc := e.base + 44#64, low := sp0 - 16#64, accesses := [⟨true, addr a.header, 8⟩, ⟨true, addr a.header + 8#64, 8⟩], target := none },
    { pc := e.base + 48#64, low := sp0 - 16#64, accesses := [⟨true, addr a.header + 16#64, 8⟩], target := none },
    { pc := e.base + 52#64, low := sp0 - 16#64, accesses := [], target := none } ]

private theorem preEvents_length (e : Contract.Env) (sp0 : BitVec 64) (a : Args) :
    (preEvents e sp0 a).length = 14 := rfl

private theorem sp_aligned_sub16 (s : Arm64.State) (h : s.sp.toNat % 16 = 0) :
    (s.sp - 16#64).toNat % 16 = 0 := by
  have hlt := s.sp.isLt
  bv_omega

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

private theorem preEvents_writes_mem (e : Contract.Env) (a : Args)
    (hsb : e.stackBytes = 432) (hroom : 432 ≤ e.state.sp.toNat)
    (hHdrFit : Fits a.header 24)
    (ev : Event) (hev : ev ∈ preEvents e e.state.sp a)
    (acc : DataAccess) (hacc : acc ∈ ev.accesses) (hw : acc.write = true)
    (i : Nat) (hi : i < acc.bytes) :
    Within a.header 24 (acc.address + BitVec.ofNat 64 i) ∨
    stack e (acc.address + BitVec.ofNat 64 i) := by
  dsimp only [preEvents] at hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try { solve | simp at hacc }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · right; simpa using stack_of_sp1_off e hsb hroom 0 i (by dsimp only at hi; omega)
    · right
      rw [show e.state.sp - 8#64 = e.state.sp - 16#64 + 8#64 from by bv_omega]
      exact stack_of_sp1_off e hsb hroom 8 i (by dsimp only at hi; omega)
  · have same : acc = ⟨false, addr a.lengthAddr, 8⟩ := List.mem_singleton.mp hacc
    subst acc
    cases hw
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl
    · left; simpa using within_add_nat_range a.header 0 i 24 hHdrFit (by omega) (by dsimp only at hi; omega)
    · left; exact within_add_nat_range a.header 8 i 24 hHdrFit (by omega) (by dsimp only at hi; omega)
  · simp only [List.mem_singleton] at hacc; subst hacc
    left; exact within_add_nat_range a.header 16 i 24 hHdrFit (by omega) (by dsimp only at hi; omega)

private theorem preEvents_reads_mem (e : Contract.Env) (a : Args)
    (fit : Fits a.lengthAddr 8) (ev : Event) (hev : ev ∈ preEvents e e.state.sp a)
    (acc : DataAccess) (hacc : acc ∈ ev.accesses) (hw : acc.write = false)
    (i : Nat) (hi : i < acc.bytes) :
    Within a.lengthAddr 8 (acc.address + BitVec.ofNat 64 i) := by
  dsimp only [preEvents] at hev
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
  rcases hev with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try { solve | simp at hacc }
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> cases hw
  · have same : acc = ⟨false, addr a.lengthAddr, 8⟩ := List.mem_singleton.mp hacc
    subst acc
    simpa using within_add_nat_range a.lengthAddr 0 i 8 fit (by decide) hi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl <;> cases hw
  · have same : acc = ⟨true, addr a.header + 16#64, 8⟩ := List.mem_singleton.mp hacc
    subst acc
    cases hw

set_option maxHeartbeats 800000 in
private theorem readLE_congr (m1 m2 : Reference.Memory) (a n : Nat)
    (h : ∀ i < n, m1 (addr (a + i)) = m2 (addr (a + i))) :
    readLE m1 a n = readLE m2 a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [readLE, byteAt]
    have h0 := h 0 (Nat.succ_pos n)
    rw [Nat.add_zero] at h0
    rw [h0]
    congr 1
    apply congrArg (Nat.mul 256)
    exact ih (a + 1) (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega))

private def checkedPC (a : Args) : BitVec 64 := if validSize a then 44#64 else 64#64

private def guardEvents (e : Contract.Env) (a : Args) (n : Nat) : List Event :=
  (preEvents e e.state.sp a).take n

private structure Checked (e : Contract.Env) (a : Args) (saved checked : Arm64.State) : Prop where
  cells : ∀ p, ¬Within (e.state.sp.toNat - 16) 16 p → saved.mem.cells p = e.state.mem.cells p
  perm : ∀ p, saved.mem.perm p = e.state.mem.perm p
  lazyFree : ∀ p, e.state.mem.isLazyFree p = false → saved.mem.isLazyFree p = false
  x29 : saved.mem.read64 (e.state.sp - 16#64) = e.state.readReg64 (.gpr 29#5)
  x30 : saved.mem.read64 (e.state.sp - 16#64 + 8#64) = e.state.readReg64 (.gpr 30#5)
  preservedImage : ∀ p, image e p → saved.mem.cells p = e.state.mem.cells p
  mem : checked.mem = saved.mem
  running : checked.status = .Running
  sp : checked.sp = e.state.sp - 16#64
  gprs : ∀ k, 18 ≤ k → k ≤ 28 → checked.readReg64 (argReg k) = e.state.readReg64 (argReg k)
  platform : platformState checked = platformState e.state
  prepend : ∀ {f evs}, DWalk e.prog mkEvent 0 checked f evs →
    DWalk e.prog mkEvent 0 e.state f (guardEvents e a (if 2 ^ 61 ≤ a.length then 8 else 11) ++ evs)
  pc : checked.pc = e.base + checkedPC a
  success : validSize a →
    checked.readReg64 .x0 = addr a.header ∧
    checked.readReg64 (.gpr 2#5) = addr a.length ∧
    checked.readReg64 (.gpr 3#5) = addr a.out ∧
    checked.readReg64 (.gpr 4#5) = addr (a.bytes - a.header) ∧
    checked.readReg64 (.gpr 5#5) = addr (byteListSize a)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem prepare (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m) :
    ∃ saved checked, Checked e a saved checked := by
  rcases hfix with ⟨htext, hentOff, _, hbaseEq, _, _, _⟩
  rcases hent with ⟨_, _, hHdrLe, hBytesLt, _, _, _, hLenFits, hlenInput, _, _, _, _⟩
  have hplaced := hadm.placed
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by simpa [hentOff] using hadm.pc
  have hmem0 := hadm.memory
  have hx0_0 : e.state.readReg64 .x0 = addr a.bytes := hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : e.state.readReg64 .x1 = addr a.lengthAddr := hadm.argRegs 1 (by simp [argsList])
  have hx2_0 : e.state.readReg64 .x2 = addr a.header := hadm.argRegs 2 (by simp [argsList])
  have hx3_0 : e.state.readReg64 .x3 = addr a.out := hadm.argRegs 3 (by simp [argsList])
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 432 := hadm.stackBytes
  have hroom : 432 ≤ e.state.sp.toNat := hadm.stackRoom
  have hcl0 := hadm.loaded
  have hstkApart := hadm.stackApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  let sp0 := e.state.sp
  let sp1 := sp0 - 16#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 16 := bv_sub_toNat (by dsimp [sp0]; omega)
  have hHdrLt : a.header < 2 ^ 64 := by omega
  have hLenLt64 : a.length < 2 ^ 64 := hlenInput.1
  let extent := (a.bytes - a.header) + a.length
  have hcanW_stk : ∀ (mCur : Arm64.Memory) (hperm : ∀ p, mCur.perm p = e.state.mem.perm p),
      ∀ off, off + 8 ≤ 16 → mCur.canWrite (sp1 + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm off hoff
    apply canWrite8_of_canWrite1; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom off j (by omega)
    exact canWrite1_of_perm_eq _ (hperm _) (hstkPerm _ hstk).2
  have hfetch_k : ∀ (sCur : Arm64.State) (k : Fin 19) (inst : Arm64.Instr),
      decode (linkedArr e)[k.val]! = some inst →
      (∀ p, image e p → sCur.mem.cells p = e.state.mem.cells p) →
      sCur.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem sCur.mem sCur.pc = some inst := by
    intro sCur k inst hdec hcells hpc
    have hcl := callerLoaded_of_pres e sCur.mem htext hplaced hbaseEq hcl0 hcells
    rw [hbaseEq, hpc]
    exact fetch_linked e sCur.mem (by simpa [hbaseEq] using hcl) k inst hdec
  -- Step 0: stp x29, x30, [sp, #-16]!
  let s0 := e.state
  have hs0_spAlign : s0.spAligned = true := by
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (e.state.sp.toNat &&& 15) = 0
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, halign]
  have hf0 : e.prog.fetchMem s0.mem s0.pc = some i0 :=
    hfetch_k s0 0 i0 (dec0 e) (fun _ _ => rfl) (by simpa using hpc0)
  have hcw0_1 : s0.mem.canWrite (s0.sp + 0xfffffffffffffff0#64) 8 = true := by
    rw [show s0.sp + 0xfffffffffffffff0#64 = sp1 + BitVec.ofNat 64 0 from by
      change e.state.sp + 0xfffffffffffffff0#64 = (e.state.sp - 16#64) + BitVec.ofNat 64 0; bv_omega]
    exact hcanW_stk s0.mem (fun _ => rfl) 0 (by omega)
  have hcw0_2 : s0.mem.canWrite (s0.sp + 0xfffffffffffffff0#64 + 8#64) 8 = true := by
    rw [show s0.sp + 0xfffffffffffffff0#64 + 8#64 = sp1 + BitVec.ofNat 64 8 from by
      change e.state.sp + 0xfffffffffffffff0#64 + 8#64 = (e.state.sp - 16#64) + BitVec.ofNat 64 8; bv_omega]
    exact hcanW_stk s0.mem (fun _ => rfl) 8 (by omega)
  have hev0 : mkEvent i0 s0 =
      ({ pc := e.base, low := sp0,
         accesses := [⟨true, sp0 - 16#64, 8⟩, ⟨true, sp0 - 8#64, 8⟩], target := none } : Event) := by
    simp [mkEvent, i0, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hpc0, s0, sp0]
    exact ⟨by bv_omega, by bv_omega⟩
  let s1 := e.prog.evalInst i0 s0
  have hs1_eq : s1 = (((s0.setMem ((s0.mem.write64 sp1 (s0.readReg64 (.gpr 29#5))).write64
      (sp1 + 8#64) (s0.readReg64 (.gpr 30#5)))).writeReg64 .sp sp1).advancePC) := by
    dsimp [s1]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i0 s0 = _
    have h := exec_stp_sp_pre_x64 29#5 30#5 0xfffffffffffffff0#64 s0 hs0_spAlign hcw0_1 hcw0_2
    rw [show s0.sp + 0xfffffffffffffff0#64 = sp1 from by change e.state.sp + 0xfffffffffffffff0#64 = e.state.sp - 16#64; bv_omega] at h
    exact h
  have hs1_pc : s1.pc = e.base + 4#64 := by rw [hs1_eq, pc_advancePC, pc_writeReg64, pc_setMem, hpc0]
  have hs1_sp : s1.sp = sp1 := by rw [hs1_eq]; rfl
  have hs1_run : s1.status = .Running := by rw [hs1_eq]; exact hrun0
  have hs1_gpr : ∀ r, s1.readReg64 (.gpr r) = s0.readReg64 (.gpr r) := fun r => by
    rw [hs1_eq, readReg64_advancePC, readReg64_writeReg64_sp, readReg64_setMem]
  have hsp1_8_nat : (sp1 + 8#64).toNat = sp0.toNat - 8 := by
    dsimp only [sp0] at *
    rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
  have hs1_cells : ∀ p, ¬Within (sp0.toNat - 16) 16 p → s1.mem.cells p = s0.mem.cells p := by
    intro p hp; rw [hs1_eq, mem_advancePC, mem_writeReg64, mem_setMem]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within
      rw [bv_add_toNat (by rw [hsp1_8_nat]; omega), hsp1_8_nat]; exact ⟨by omega, by omega⟩))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; unfold Within
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; exact ⟨by omega, by omega⟩))]
  have hs1_perm : ∀ p, s1.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs1_eq, mem_advancePC, mem_writeReg64, mem_setMem, perm_write64, perm_write64]
  have hs1_lazy : ∀ p, s0.mem.isLazyFree p = false → s1.mem.isLazyFree p = false := fun p hp => by
    rw [hs1_eq, mem_advancePC, mem_writeReg64, mem_setMem]
    exact isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ hp)
  have hs1_s0 : s1.mem.read64 sp1 = s0.readReg64 (.gpr 29#5) := by
    rw [hs1_eq, mem_advancePC, mem_writeReg64, mem_setMem]
    have h1 := read64_of_cells_eq (m1 := (s0.mem.write64 sp1 (s0.readReg64 (.gpr 29#5))).write64 (sp1 + 8#64) (s0.readReg64 (.gpr 30#5)))
      (m2 := s0.mem.write64 sp1 (s0.readReg64 (.gpr 29#5))) sp1 (fun j hj => by
      apply cells_write64_outside; intro k hk heq
      have ht := congrArg BitVec.toNat heq
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat,
        bv_add_toNat (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega),
        bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at ht
      omega)
    rw [h1]
    have hsp1_eq : sp1 = addr (sp0.toNat - 16) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [addr]; rw [hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hsp1_eq]
    exact read64_write64_eq s0.mem (sp0.toNat - 16) _ (by unfold Fits; dsimp only [sp0] at *; omega)
  have hs1_s1 : s1.mem.read64 (sp1 + 8#64) = s0.readReg64 (.gpr 30#5) := by
    rw [hs1_eq, mem_advancePC, mem_writeReg64, mem_setMem]
    have hsp1_8 : sp1 + 8#64 = addr (sp0.toNat - 8) := by
      apply BitVec.eq_of_toNat_eq; dsimp only [addr]
      dsimp only [sp0] at *
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hsp1_8]
    exact read64_write64_eq _ (sp0.toNat - 8) _ (by unfold Fits; dsimp only [sp0] at *; omega)
  have hs1_img : ∀ p, image e p → s1.mem.cells p = s0.mem.cells p := fun p hp =>
    hs1_cells p (fun hsub => (hstkApart p (stack_of_sub_range e hsb p
      (by have := hsub.1; dsimp only [sp0] at *; omega)
      (by have := hsub.2; dsimp only [sp0] at *; omega))).1 hp)
  -- Step 1: mov x29, sp
  have hf1 : e.prog.fetchMem s1.mem s1.pc = some i1 := hfetch_k s1 1 i1 (dec1 e) hs1_img hs1_pc
  have hev1 : mkEvent i1 s1 = { pc := e.base + 4#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i1, dataAccesses, hs1_pc, hs1_sp]
  let s2 := e.prog.evalInst i1 s1
  have hs2_eq : s2 = (s1.writeReg64 (.gpr 29#5) sp1).advancePC := by
    dsimp [s2]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i1 s1 = _
    simpa [i1, hs1_sp, Arm64.State.readReg64] using exec_addSub_add_noflags (.gpr 29#5) .sp 0#12 s1
  have hs2_pc : s2.pc = e.base + 8#64 := by rw [hs2_eq, pc_advancePC, pc_writeReg64, hs1_pc, BitVec.add_assoc]; rfl
  have hs2_sp : s2.sp = sp1 := by rw [hs2_eq, sp_advancePC]; exact hs1_sp
  have hs2_run : s2.status = .Running := by rw [hs2_eq]; exact hs1_run
  have hs2_mem : s2.mem = s1.mem := by rw [hs2_eq, mem_advancePC, mem_writeReg64]
  have hs2_gpr : ∀ k ≠ 29#5, s2.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := fun k hk => by
    rw [hs2_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by intro h; cases h; exact hk rfl), hs1_gpr]
  have lenRead : s2.mem.canRead (addr a.lengthAddr) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    have hr : spec.readable m a (addr a.lengthAddr + BitVec.ofNat 64 j) :=
      Or.inl (by simpa using within_add_nat_range a.lengthAddr 0 j 8 hLenFits (by decide) hj)
    rw [hs2_mem]
    exact canRead1_of_perm_eq _ (hs1_perm _) (hs1_lazy _) (hreadPerm _ hr)
  have lenVal : s2.mem.read64 (addr a.lengthAddr) = addr a.length := by
    have h0 : s2.mem.read64 (addr a.lengthAddr) = s0.mem.read64 (addr a.lengthAddr) := by
      rw [hs2_mem]
      apply read64_of_cells_eq
      intro j hj
      apply hs1_cells
      intro hsub
      have hr : spec.readable m a (addr a.lengthAddr + BitVec.ofNat 64 j) :=
        Or.inl (by simpa using within_add_nat_range a.lengthAddr 0 j 8 hLenFits (by decide) hj)
      have hstk := stack_of_sub_range e hsb (addr a.lengthAddr + BitVec.ofNat 64 j)
        (by have := hsub.1; dsimp only [sp0] at *; omega)
        (by have := hsub.2; dsimp only [sp0] at *; omega)
      exact (hstkApart _ hstk).2.1 hr
    apply BitVec.eq_of_toNat_eq
    rw [h0, read64_toNat_eq_u64At s0.mem m hmem0 a.lengthAddr, hlenInput.2]
    exact (Nat.mod_eq_of_lt hLenLt64).symm
  have offsetVal : addr a.bytes - addr a.header = addr (a.bytes - a.header) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr, BitVec.toNat_sub, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hBytesLt, Nat.mod_eq_of_lt hHdrLt,
      Nat.mod_eq_of_lt (by omega : a.bytes - a.header < 2 ^ 64)]
    have eq : 2 ^ 64 - a.header + a.bytes = 2 ^ 64 + (a.bytes - a.header) := by omega
    rw [eq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hLenWord : (addr a.length).toNat = a.length := Nat.mod_eq_of_lt hLenLt64
  have hOffWord : (addr (a.bytes - a.header)).toNat = a.bytes - a.header :=
    Nat.mod_eq_of_lt (by omega)
  have lhs0 : Prepare.rx s2 0#5 = addr a.bytes := (hs2_gpr 0#5 (by decide)).trans hx0_0
  have lhs1 : Prepare.rx s2 1#5 = addr a.lengthAddr := (hs2_gpr 1#5 (by decide)).trans hx1_0
  have lhs2 : Prepare.rx s2 2#5 = addr a.header := (hs2_gpr 2#5 (by decide)).trans hx2_0
  have lhs3 : Prepare.rx s2 3#5 = addr a.out := (hs2_gpr 3#5 (by decide)).trans hx3_0
  let g0 := s2
  have pcG0 : g0.pc = e.base + 8#64 := hs2_pc
  have memG0 : g0.mem = s1.mem := hs2_mem
  have runG0 : g0.status = .Running := hs2_run
  have spG0 : g0.sp = sp1 := hs2_sp
  have fetchG0 : e.prog.fetchMem g0.mem g0.pc = some (Prepare.move 4#5 0#5) :=
    hfetch_k g0 2 (Prepare.move 4#5 0#5) ((decodeFixed e 2 (by decide)).trans Prepare.inputInstructions.1)
      (fun p hp => by rw [memG0]; exact hs1_img p hp) pcG0
  let g1 := e.prog.evalInst (Prepare.move 4#5 0#5) g0
  have eg1 : g1 = (g0.writeReg64 (.gpr 4#5) (addr a.bytes)).advancePC := by
    change e.prog.evalInst _ g0 = _
    rw [hbaseEq]
    have hx0 : g0.readReg64 (.gpr 0#5) = addr a.bytes := lhs0
    exact (Prepare.move_exec 4#5 0#5 g0).trans (by rw [hx0])
  have evG0 : mkEvent (Prepare.move 4#5 0#5) g0 =
      { pc := e.base + 8#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG0, spG0]
  have pcG1 : g1.pc = e.base + 12#64 := by
    rw [eg1, pc_advancePC]
    change g0.pc + 4#64 = _
    rw [pcG0, BitVec.add_assoc]
    rfl
  have memG1 : g1.mem = s1.mem := eg1.symm ▸ memG0
  have runG1 : g1.status = .Running := eg1.symm ▸ runG0
  have spG1 : g1.sp = sp1 := eg1.symm ▸ spG0
  have fetchG1 : e.prog.fetchMem g1.mem g1.pc = some (Prepare.move 0#5 2#5) :=
    hfetch_k g1 3 (Prepare.move 0#5 2#5) ((decodeFixed e 3 (by decide)).trans Prepare.inputInstructions.2.1)
      (fun p hp => by rw [memG1]; exact hs1_img p hp) pcG1
  let g2 := e.prog.evalInst (Prepare.move 0#5 2#5) g1
  have eg2 : g2 = (g1.writeReg64 (.gpr 0#5) (addr a.header)).advancePC := by
    have hx2 : g1.readReg64 (.gpr 2#5) = addr a.header := by
      rw [eg1, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact lhs2
    change e.prog.evalInst _ g1 = _
    rw [hbaseEq]
    exact (Prepare.move_exec 0#5 2#5 g1).trans (by rw [hx2])
  have lenArg : g2.readReg64 (.gpr 1#5) = addr a.lengthAddr := by
    rw [eg2, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
      eg1, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
    exact lhs1
  have evG1 : mkEvent (Prepare.move 0#5 2#5) g1 =
      { pc := e.base + 12#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG1, spG1]
  have pcG2 : g2.pc = e.base + 16#64 := by
    rw [eg2, pc_advancePC]
    change g1.pc + 4#64 = _
    rw [pcG1, BitVec.add_assoc]
    rfl
  have memG2 : g2.mem = s1.mem := eg2.symm ▸ memG1
  have runG2 : g2.status = .Running := eg2.symm ▸ runG1
  have spG2 : g2.sp = sp1 := eg2.symm ▸ spG1
  have fetchG2 : e.prog.fetchMem g2.mem g2.pc = some Prepare.loadLength :=
    hfetch_k g2 4 Prepare.loadLength ((decodeFixed e 4 (by decide)).trans Prepare.inputInstructions.2.2.1)
      (fun p hp => by rw [memG2]; exact hs1_img p hp) pcG2
  let g3 := e.prog.evalInst Prepare.loadLength g2
  have eg3 : g3 = (g2.writeReg64 (.gpr 2#5) (addr a.length)).advancePC := by
    have hr : g2.mem.canRead (g2.readReg64 (.gpr 1#5)) 8 = true := by
      rw [lenArg, memG2, ← hs2_mem]; exact lenRead
    change e.prog.evalInst _ g2 = _
    rw [hbaseEq]
    exact (Prepare.load_exec g2 hr).trans (by rw [lenArg, memG2, ← hs2_mem, lenVal])
  have evG2 : mkEvent Prepare.loadLength g2 =
      { pc := e.base + 16#64, low := sp1, accesses := [⟨false, addr a.lengthAddr, 8⟩],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG2, spG2, Arm64.evalAddrMode, Arm64.MemWidth.bytes, lenArg]
  have pcG3 : g3.pc = e.base + 20#64 := by
    rw [eg3, pc_advancePC]
    change g2.pc + 4#64 = _
    rw [pcG2, BitVec.add_assoc]
    rfl
  have memG3 : g3.mem = s1.mem := eg3.symm ▸ memG2
  have runG3 : g3.status = .Running := eg3.symm ▸ runG2
  have spG3 : g3.sp = sp1 := eg3.symm ▸ spG2
  have fetchG3 : e.prog.fetchMem g3.mem g3.pc = some (Prepare.move 1#5 4#5) :=
    hfetch_k g3 5 (Prepare.move 1#5 4#5) ((decodeFixed e 5 (by decide)).trans Prepare.inputInstructions.2.2.2.1)
      (fun p hp => by rw [memG3]; exact hs1_img p hp) pcG3
  let g4 := e.prog.evalInst (Prepare.move 1#5 4#5) g3
  have eg4 : g4 = (g3.writeReg64 (.gpr 1#5) (addr a.bytes)).advancePC := by
    have hx4 : g3.readReg64 (.gpr 4#5) = addr a.bytes := by
      rw [eg3, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
        eg2, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
        eg1, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    change e.prog.evalInst _ g3 = _
    rw [hbaseEq]
    exact (Prepare.move_exec 1#5 4#5 g3).trans (by rw [hx4])
  have evG3 : mkEvent (Prepare.move 1#5 4#5) g3 =
      { pc := e.base + 20#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG3, spG3]
  have pcG4 : g4.pc = e.base + 24#64 := by
    rw [eg4, pc_advancePC]
    change g3.pc + 4#64 = _
    rw [pcG3, BitVec.add_assoc]
    rfl
  have memG4 : g4.mem = s1.mem := eg4.symm ▸ memG3
  have runG4 : g4.status = .Running := eg4.symm ▸ runG3
  have spG4 : g4.sp = sp1 := eg4.symm ▸ spG3
  have fetchG4 : e.prog.fetchMem g4.mem g4.pc = some Guards.shiftLength :=
    hfetch_k g4 6 Guards.shiftLength ((decodeFixed e 6 (by decide)).trans Guards.guardInstructions.1)
      (fun p hp => by rw [memG4]; exact hs1_img p hp) pcG4
  let g5 := e.prog.evalInst Guards.shiftLength g4
  have eg5 : g5 = (g4.writeReg64 (.gpr 4#5) ((addr a.length) >>> (61 : Nat))).advancePC := by
    have hx2 : g4.readReg64 (.gpr 2#5) = addr a.length := by
      rw [eg4, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide),
        eg3, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    change e.prog.evalInst _ g4 = _
    rw [hbaseEq]
    exact (Guards.shiftLength_exec g4).trans (by rw [hx2])
  have evG4 : mkEvent Guards.shiftLength g4 =
      { pc := e.base + 24#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG4, spG4]
  have pcG5 : g5.pc = e.base + 28#64 := by
    rw [eg5, pc_advancePC]
    change g4.pc + 4#64 = _
    rw [pcG4, BitVec.add_assoc]
    rfl
  have memG5 : g5.mem = s1.mem := eg5.symm ▸ memG4
  have runG5 : g5.status = .Running := eg5.symm ▸ runG4
  have spG5 : g5.sp = sp1 := eg5.symm ▸ spG4
  have fetchG5 : e.prog.fetchMem g5.mem g5.pc = some Guards.jumpLength :=
    hfetch_k g5 7 Guards.jumpLength ((decodeFixed e 7 (by decide)).trans Guards.guardInstructions.2.1)
      (fun p hp => by rw [memG5]; exact hs1_img p hp) pcG5
  let g6 := e.prog.evalInst Guards.jumpLength g5
  have highVal : (g5.readReg64 (.gpr 4#5) ≠ 0) ↔ 2 ^ 61 ≤ a.length := by
    rw [eg5, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide), Guards.lengthGuard, hLenWord]
  have eg6' : g6 = if 2 ^ 61 ≤ a.length then g5.setPC (g5.pc + 36#64) else g5.advancePC := by
    change e.prog.evalInst _ g5 = _
    rw [hbaseEq]
    change Arm64.execInstWithSvc Arm64.noSyscalls Guards.jumpLength g5 = _
    rw [Guards.jumpLength_exec]
    exact if_congr highVal rfl rfl
  have lenState : Prepare.checkLength s2 = g6 := by
    simp only [Prepare.checkLength, Prepare.step, g6, g5, g4, g3, g2, g1, g0, hbaseEq]
    rfl
  have facts6 := Prepare.checkLength_state s2 (by rwa [lhs1])
  rw [lenState, lhs0, lhs1, lhs2, lhs3, lenVal] at facts6
  obtain ⟨pcG6', g6_x0, g6_x1, g6_x2, g6_x3, memG6', runG6', spG6', _, _⟩ := facts6
  dsimp only [Prepare.rx] at g6_x0 g6_x1 g6_x2 g6_x3
  have evG5 : mkEvent Guards.jumpLength g5 =
      { pc := e.base + 28#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG5, spG5]
  have memG6 : g6.mem = s1.mem := memG6'.trans hs2_mem
  have runG6 : g6.status = .Running := runG6'.trans hs2_run
  have spG6 : g6.sp = sp1 := spG6'.trans hs2_sp
  have platformG5 : platformState g5 = platformState s0 := by
    rw [eg5, eg4, eg3, eg2, eg1]
    change platformState s2 = platformState s0
    rw [hs2_eq, hs1_eq]
    rfl
  have nvG5 : ∀ k, 18 ≤ k → k ≤ 28 → g5.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hn0 : (BitVec.ofNat 5 k : BitVec 5) ≠ 0#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hn1 : (BitVec.ofNat 5 k : BitVec 5) ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hn2 : (BitVec.ofNat 5 k : BitVec 5) ≠ 2#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hn4 : (BitVec.ofNat 5 k : BitVec 5) ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hn29 : (BitVec.ofNat 5 k : BitVec 5) ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change g5.readReg64 (.gpr _) = _
    rw [eg5, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hn4, eg4, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hn1, eg3, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hn2, eg2, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hn0, eg1, readReg64_advancePC,
      writeReg64_readReg64_diff _ _ _ _ hn4]
    exact hs2_gpr _ hn29
  have finish8 : ∀ {f evs}, DWalk e.prog mkEvent 0 g6 f evs →
      DWalk e.prog mkEvent 0 s0 f (guardEvents e a 8 ++ evs) := by
    intro f evs h
    dsimp only [guardEvents, preEvents]
    change DWalk e.prog mkEvent 0 s0 f ([_ , _, _, _, _, _, _, _] ++ evs)
    rw [← hev0, ← hev1, ← evG0, ← evG1, ← evG2, ← evG3, ← evG4, ← evG5]
    exact .step hrun0 hf0 (by decide) (.step hs1_run hf1 (by decide)
      (.step runG0 fetchG0 (by decide) (.step runG1 fetchG1 (by decide)
      (.step runG2 fetchG2 (by decide) (.step runG3 fetchG3 (by decide)
      (.step runG4 fetchG4 (by decide) (.step runG5 fetchG5 (by decide) h)))))))
  by_cases high : 2 ^ 61 ≤ a.length
  · have epc : g6.pc = e.base + 64#64 := by
      rw [eg6', ite_eq_left high, pc_setPC_local, pcG5, BitVec.add_assoc]; rfl
    have nv : ∀ k, 18 ≤ k → k ≤ 28 → g6.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
      intro k h1 h2
      rw [eg6', ite_eq_left high, readReg64_setPC]
      exact nvG5 k h1 h2
    refine ⟨s1, g6, ?_⟩
    refine ⟨hs1_cells, hs1_perm, hs1_lazy, hs1_s0, hs1_s1, hs1_img,
      memG6, runG6, spG6, nv, ?_, ?_, ?_, ?_⟩
    · rw [eg6', ite_eq_left high]; exact platformG5
    · rw [ite_eq_left high]; exact finish8
    · simp [checkedPC, show ¬ validSize a from fun h => Nat.not_lt_of_ge high h.1, epc]
    · exact fun h => False.elim (Nat.not_lt_of_ge high h.1)
  have eg6 : g6 = g5.advancePC := by rw [eg6', ite_eq_right high]
  have pcG6 : g6.pc = e.base + 32#64 := by
    rw [eg6, pc_advancePC]
    rw [pcG5, BitVec.add_assoc]
    rfl
  have fetchG6 : e.prog.fetchMem g6.mem g6.pc = some Prepare.subtractOffset :=
    hfetch_k g6 8 Prepare.subtractOffset ((decodeFixed e 8 (by decide)).trans Prepare.inputInstructions.2.2.2.2)
      (fun p hp => by rw [memG6]; exact hs1_img p hp) pcG6
  let g7 := e.prog.evalInst Prepare.subtractOffset g6
  have eg7 : g7 = (g6.writeReg64 (.gpr 4#5) (addr (a.bytes - a.header))).advancePC := by
    change e.prog.evalInst _ g6 = _
    rw [hbaseEq]
    exact (Prepare.subtract_exec g6).trans (by rw [g6_x0, g6_x1, offsetVal])
  have evG6 : mkEvent Prepare.subtractOffset g6 =
      { pc := e.base + 32#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG6, spG6]
  have pcG7 : g7.pc = e.base + 36#64 := by
    rw [eg7, pc_advancePC]
    change g6.pc + 4#64 = _
    rw [pcG6, BitVec.add_assoc]
    rfl
  have memG7 : g7.mem = s1.mem := eg7.symm ▸ memG6
  have runG7 : g7.status = .Running := eg7.symm ▸ runG6
  have spG7 : g7.sp = sp1 := eg7.symm ▸ spG6
  have fetchG7 : e.prog.fetchMem g7.mem g7.pc = some Guards.addSize :=
    hfetch_k g7 9 Guards.addSize ((decodeFixed e 9 (by decide)).trans Guards.guardInstructions.2.2.1)
      (fun p hp => by rw [memG7]; exact hs1_img p hp) pcG7
  let g8 := e.prog.evalInst Guards.addSize g7
  have eg8 : g8 =
      ((g7.writeReg64 (.gpr 5#5) (addr extent)).setPState
        (AddWithCarry64 (addr (a.bytes - a.header)) (addr a.length) false).2).advancePC := by
    have x4 : g7.readReg64 (.gpr 4#5) = addr (a.bytes - a.header) := by
      rw [eg7, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
    have x2 : g7.readReg64 (.gpr 2#5) = addr a.length := by
      rw [eg7, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide)]
      exact g6_x2
    have hs : addr (a.bytes - a.header) + addr a.length = addr extent := by
      exact (BitVec.ofNat_add ..).symm
    change e.prog.evalInst _ g7 = _
    rw [hbaseEq]
    have hex := Guards.addSize_exec g7
    rw [x4, x2] at hex
    rw [← hs, ← addWithCarry64_false_res]
    exact hex
  have evG7 : mkEvent Guards.addSize g7 =
      { pc := e.base + 36#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG7, spG7]
  have pcG8 : g8.pc = e.base + 40#64 := by
    rw [eg8, pc_advancePC]
    change g7.pc + 4#64 = _
    rw [pcG7, BitVec.add_assoc]
    rfl
  have memG8 : g8.mem = s1.mem := eg8.symm ▸ memG7
  have runG8 : g8.status = .Running := eg8.symm ▸ runG7
  have spG8 : g8.sp = sp1 := eg8.symm ▸ spG7
  have fetchG8 : e.prog.fetchMem g8.mem g8.pc = some Guards.jumpSize :=
    hfetch_k g8 10 Guards.jumpSize ((decodeFixed e 10 (by decide)).trans Guards.guardInstructions.2.2.2)
      (fun p hp => by rw [memG8]; exact hs1_img p hp) pcG8
  let g9 := e.prog.evalInst Guards.jumpSize g8
  have eg9 : g9 = if 2 ^ 64 ≤ byteListSize a then g8.setPC (g8.pc + 24#64) else g8.advancePC := by
    have hcarry : g8.pstate.c = decide (2 ^ 64 ≤ byteListSize a) := by
      rw [eg8]
      change (AddWithCarry64 (addr (a.bytes - a.header)) (addr a.length) false).2.c = _
      rw [Guards.sumCarry, hLenWord, hOffWord]
      rfl
    change e.prog.evalInst _ g8 = _
    rw [hbaseEq]
    change Arm64.execInstWithSvc Arm64.noSyscalls Guards.jumpSize g8 = _
    rw [Guards.jumpSize_exec, hcarry]
    exact if_congr (Iff.of_eq decide_eq_true_eq) rfl rfl
  have evG8 : mkEvent Guards.jumpSize g8 =
      { pc := e.base + 40#64, low := sp1, accesses := [],
        target := none } := by
    simp [mkEvent, dataAccesses, pcG8, spG8]
  have pcG9 : g9.pc = e.base + checkedPC a := by
    rw [eg9]
    unfold checkedPC
    by_cases h : 2 ^ 64 ≤ byteListSize a
    · have bad : ¬ validSize a := fun v => Nat.not_lt_of_ge h v.2
      rw [ite_eq_left h, ite_eq_right bad, pc_setPC_local, pcG8, BitVec.add_assoc]; rfl
    · have good : validSize a := ⟨Nat.lt_of_not_ge high, Nat.lt_of_not_ge h⟩
      rw [ite_eq_right h, ite_eq_left good, pc_advancePC, pcG8, BitVec.add_assoc]; rfl
  have memG9 : g9.mem = s1.mem := by rw [eg9]; split <;> exact memG8
  have runG9 : g9.status = .Running := by rw [eg9]; split <;> exact runG8
  have spG9 : g9.sp = sp1 := by rw [eg9]; split <;> exact spG8
  let s4 := g9
  have hs4_mem : s4.mem = s1.mem := memG9
  have hs4_run : s4.status = .Running := runG9
  have hs4_sp : s4.sp = sp1 := spG9
  have hExtent : Prepare.checkExtent g6 = s4 := by
    simp only [Prepare.checkExtent, Prepare.step, s4, g9, g8, g7, hbaseEq]
    rfl
  have facts9 := Prepare.checkExtent_state g6
  dsimp only [Prepare.rx] at facts9
  rw [hExtent, g6_x0, g6_x1, g6_x2, g6_x3, offsetVal] at facts9
  obtain ⟨_, hs4_x0, _, hs4_x2, hs4_x3, hs4_x4, hs4_x5, _, _, _, _, _⟩ := facts9
  have hs4_x5 : s4.readReg64 (.gpr 5#5) = addr extent := hs4_x5.trans (BitVec.ofNat_add ..).symm
  have nv : ∀ k, 18 ≤ k → k ≤ 28 → s4.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hn4 : (BitVec.ofNat 5 k : BitVec 5) ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hn5 : (BitVec.ofNat 5 k : BitVec 5) ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    change g9.readReg64 (.gpr _) = _
    rw [eg9]
    split <;> first | rw [readReg64_setPC] | rw [readReg64_advancePC]
    all_goals
      rw [eg8, readReg64_advancePC]
      change (g7.writeReg64 (.gpr 5#5) _).readReg64 (.gpr _) = _
      rw [writeReg64_readReg64_diff _ _ _ _ hn5, eg7, readReg64_advancePC,
        writeReg64_readReg64_diff _ _ _ _ hn4, eg6, readReg64_advancePC]
      exact nvG5 k hk1 hk2
  refine ⟨s1, s4, hs1_cells, hs1_perm, hs1_lazy, hs1_s0, hs1_s1, hs1_img,
    hs4_mem, hs4_run, hs4_sp, nv, ?_, ?_, pcG9, ?_⟩
  · change platformState g9 = _
    rw [eg9]
    split <;> rw [eg8, eg7, eg6] <;> exact platformG5
  · rw [ite_eq_right high]
    intro f evs h
    have w : DWalk e.prog mkEvent 0 g6 f
      ([{ pc := e.base + 32#64, low := sp1, accesses := [], target := none },
        { pc := e.base + 36#64, low := sp1, accesses := [], target := none },
        { pc := e.base + 40#64, low := sp1, accesses := [], target := none }] ++ evs) := by
      rw [← evG6, ← evG7, ← evG8]
      exact .step runG6 fetchG6 (by decide) (.step runG7 fetchG7 (by decide)
        (.step runG8 fetchG8 (by decide) h))
    exact finish8 w
  · exact fun _ => ⟨hs4_x0, hs4_x2, hs4_x3, hs4_x4, hs4_x5⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem eval_fn (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (good : validSize a) :
    ∃ (evs : List Event) (f : Arm64.State),
      DWalk e.prog e.mkEvent 0 e.state f evs ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f evs) ∧
      ReturnedWithPlatform e f ∧
      evs.length ≤ stepBound m a ∧
      ∃ evsSha obsActual sSha outSha,
        evs = preEvents e e.state.sp a ++
          [{ pc := e.base + 56#64, low := e.state.sp - 16#64, accesses := [], target := some (shaAddress e) }] ++
          evsSha ++
          [ { pc := e.base + 60#64, low := e.state.sp - 16#64, accesses := [], target := none },
            { pc := e.base + 68#64, low := e.state.sp - 16#64,
              accesses := [⟨false, e.state.sp - 16#64, 8⟩, ⟨false, e.state.sp - 8#64, 8⟩], target := none },
            { pc := e.base + 72#64, low := e.state.sp, accesses := [], target := none } ] ∧
        evsSha = obsActual.map obsToEvent ∧
        Crypto.ARM64.Imported.CallInputs (shaAddress e) sSha (bytesAt m a.bytes a.length) ∧
        sSha.pc = shaAddress e ∧
        sSha.sp = e.state.sp - 16#64 ∧
        sSha.readReg64 .x0 = addr a.header ∧
        sSha.readReg64 .x1 = addr a.out ∧
        sSha.readReg64 .x30 = e.base + 60#64 ∧
        sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = BitVec.ofNat 64 (a.bytes - a.header) ∧
        Crypto.ARM64.Imported.runWordsObserved
          (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.bytes a.length).size)) sSha =
          some (outSha, obsActual) := by
  obtain ⟨s1, s4, prep⟩ := prepare e m a hent hfix hadm
  rcases hfix with ⟨htext, hentOff, hmk, hbaseEq, hcalleeSha, hshaCl0, hdecCall⟩
  rcases hent with ⟨hHdr8, hBytes8, hHdrLe, hBytesLt, hOut8, hOutFits, _, hLenFits,
    hlenInput, _, _, hHdrOut, hSuccess⟩
  have hLenBound := good.1
  have hSizeLt : (a.bytes - a.header) + a.length < 2 ^ 64 := good.2
  obtain ⟨hBytesFits, hApart⟩ := hSuccess good
  have hEnd := shaOff_end e htext
  change Apart a.header (a.bytes - a.header + a.length) a.out 32 at hApart
  have hplaced := hadm.placed
  have hrun0 := hadm.running
  have hpc0 : e.state.pc = e.base := by simpa [hentOff] using hadm.pc
  have hmem0 := hadm.memory
  have hx0_0 : e.state.readReg64 .x0 = addr a.bytes := hadm.argRegs 0 (by simp [argsList])
  have hx1_0 : e.state.readReg64 .x1 = addr a.lengthAddr := hadm.argRegs 1 (by simp [argsList])
  have hx2_0 : e.state.readReg64 .x2 = addr a.header := hadm.argRegs 2 (by simp [argsList])
  have hx3_0 : e.state.readReg64 .x3 = addr a.out := hadm.argRegs 3 (by simp [argsList])
  have halign := hadm.spAligned
  have hsb : e.stackBytes = 432 := hadm.stackBytes
  have hroom : 432 ≤ e.state.sp.toNat := hadm.stackRoom
  have hcl0 := hadm.loaded
  have hstkApart := hadm.stackApart
  have hdatApart := hadm.dataApart
  have hstkPerm := hadm.stackPerm
  have hreadPerm := hadm.readPerm
  have hwrtPerm := hadm.writePerm
  let sp0 := e.state.sp
  have hroom0 : 432 ≤ sp0.toNat := hroom
  have hsp0_nat : sp0.toNat = e.state.sp.toNat := rfl
  let sp1 := sp0 - 16#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 16 := bv_sub_toNat (by dsimp [sp0]; omega)
  have hHdrLt : a.header < 2 ^ 64 := by omega
  have hLenLt64 : a.length < 2 ^ 64 := by omega
  have hOutLt : a.out < 2 ^ 64 := by unfold Fits at hOutFits; omega
  have hHdrFit : Fits a.header 24 := by unfold Fits; omega
  have hHdrFit0 : Fits a.header 8 := by unfold Fits; omega
  have hHdrFit8 : Fits (a.header + 8) 8 := by unfold Fits; omega
  have hHdrFit16 : Fits (a.header + 16) 8 := by unfold Fits; omega
  let extent : Nat := (a.bytes - a.header) + a.length
  have hHdrFitAll : Fits a.header extent := by unfold Fits at hBytesFits ⊢; dsimp [extent]; omega
  -- Helper: stack and header permissions
  have hcanW_stk : ∀ (mCur : Arm64.Memory) (hperm : ∀ p, mCur.perm p = e.state.mem.perm p),
      ∀ off, off + 8 ≤ 16 → mCur.canWrite (sp1 + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm off hoff
    apply canWrite8_of_canWrite1; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom off j (by omega)
    exact canWrite1_of_perm_eq _ (hperm _) (hstkPerm _ hstk).2
  have hcanR_stk : ∀ (mCur : Arm64.Memory) (hperm : ∀ p, mCur.perm p = e.state.mem.perm p)
      (hlazy : ∀ p, e.state.mem.isLazyFree p = false → mCur.isLazyFree p = false),
      ∀ off, off + 8 ≤ 16 → mCur.canRead (sp1 + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm hlazy off hoff
    apply canRead8_of_canRead1; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom off j (by omega)
    exact canRead1_of_perm_eq _ (hperm _) (hlazy _) (hstkPerm _ hstk).1
  have hcanW_hdr : ∀ (mCur : Arm64.Memory) (hperm : ∀ p, mCur.perm p = e.state.mem.perm p),
      ∀ off, off + 8 ≤ 24 → mCur.canWrite (addr a.header + BitVec.ofNat 64 off) 8 = true := by
    intro mCur hperm off hoff
    apply canWrite8_of_canWrite1; intro j hj
    have hw : writable m a (addr a.header + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
      Or.inl (within_add_nat_range a.header off j 24 hHdrFit hoff (by omega))
    exact canWrite1_of_perm_eq _ (hperm _) (hwrtPerm _ hw).2
  have hfetch_k : ∀ (sCur : Arm64.State) (k : Fin 19) (inst : Arm64.Instr),
      decode (linkedArr e)[k.val]! = some inst →
      (∀ p, image e p → sCur.mem.cells p = e.state.mem.cells p) →
      sCur.pc = e.base + BitVec.ofNat 64 (4 * k.val) →
      e.prog.fetchMem sCur.mem sCur.pc = some inst := by
    intro sCur k inst hdec hcells hpc
    have hcl := callerLoaded_of_pres e sCur.mem htext hplaced hbaseEq hcl0 hcells
    rw [hbaseEq, hpc]
    exact fetch_linked e sCur.mem (by simpa [hbaseEq] using hcl) k inst hdec
  let s0 := e.state
  have hs1_cells := prep.cells
  have hs1_perm := prep.perm
  have hs1_lazy := prep.lazyFree
  have hs1_s0 := prep.x29
  have hs1_s1 := prep.x30
  have hs1_img := prep.preservedImage
  have hs4_mem := prep.mem
  have hs4_run := prep.running
  have hs4_sp := prep.sp
  have hs4_nv := prep.gprs
  have hs4_pc : s4.pc = e.base + 44#64 := by
    rw [prep.pc, checkedPC, ite_eq_left good]
  obtain ⟨hs4_x0, hs4_x2, hs4_x3, hs4_x4, hs4_x5⟩ := prep.success good
  -- Step 4: stp x5, x4, [x0]
  have hf4 : e.prog.fetchMem s4.mem s4.pc = some i4 :=
    hfetch_k s4 11 i4 (dec4 e) (fun p hp => by rw [hs4_mem]; exact hs1_img p hp) hs4_pc
  have hcw4_1 : s4.mem.canWrite (s4.readReg64 (.gpr 0#5) + 0#64) 8 = true := by
    rw [hs4_x0, hs4_mem]; exact hcanW_hdr s1.mem hs1_perm 0 (by omega)
  have hcw4_2 : s4.mem.canWrite (s4.readReg64 (.gpr 0#5) + 0#64 + 8#64) 8 = true := by
    rw [hs4_x0, hs4_mem, BitVec.add_zero]; exact hcanW_hdr s1.mem hs1_perm 8 (by omega)
  have hev4 : mkEvent i4 s4 =
      ({ pc := e.base + 44#64, low := sp1,
         accesses := [⟨true, addr a.header, 8⟩, ⟨true, addr a.header + 8#64, 8⟩], target := none } : Event) := by
    simp [mkEvent, i4, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hs4_pc, hs4_sp, hs4_x0, sp1, sp0]
  let s5 := e.prog.evalInst i4 s4
  have hs5_eq : s5 = (s4.setMem ((s1.mem.write64 (addr a.header) (addr extent)).write64
      (addr (a.header + 8)) (addr (a.bytes - a.header)))).advancePC := by
    dsimp [s5]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i4 s4 = _
    have h := exec_stp_gpr_x64 0#5 5#5 4#5 0#64 s4 hcw4_1 hcw4_2
    rw [hs4_x0, hs4_x5, hs4_x4, hs4_mem, BitVec.add_zero, addr_add_nat_eq] at h
    exact h
  have hs5_pc : s5.pc = e.base + 48#64 := by rw [hs5_eq, pc_advancePC, pc_setMem, hs4_pc, BitVec.add_assoc]; rfl
  have hs5_sp : s5.sp = sp1 := by rw [hs5_eq, sp_advancePC]; exact hs4_sp
  have hs5_run : s5.status = .Running := by rw [hs5_eq]; exact hs4_run
  have hs5_x0 : s5.readReg64 (.gpr 0#5) = addr a.header := by
    rw [hs5_eq, readReg64_advancePC, readReg64_setMem]; exact hs4_x0
  have hs5_x2 : s5.readReg64 (.gpr 2#5) = addr a.length := by
    rw [hs5_eq, readReg64_advancePC, readReg64_setMem, hs4_x2]
  have hs5_x3 : s5.readReg64 (.gpr 3#5) = addr a.out := by
    rw [hs5_eq, readReg64_advancePC, readReg64_setMem, hs4_x3]
  have hs5_perm : ∀ p, s5.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs5_eq, mem_advancePC, mem_setMem, perm_write64, perm_write64, hs1_perm p]
  have hs5_lazy : ∀ p, s0.mem.isLazyFree p = false → s5.mem.isLazyFree p = false := fun p hp => by
    rw [hs5_eq, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ p _ (isLazyFree_write64_false _ _ p _ (hs1_lazy p hp))
  have hs5_cells : ∀ p, ¬Within a.header 16 p → s5.mem.cells p = s1.mem.cells p := by
    intro p hp; rw [hs5_eq, mem_advancePC, mem_setMem]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; have := within_add_nat_range a.header 8 j 16 (by unfold Fits; omega) (by omega) hj
      rwa [addr_add_nat_eq] at this))]
    rw [cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; simpa using within_add_nat_range a.header 0 j 16 (by unfold Fits; omega) (by omega) hj))]
  have hs5_img : ∀ p, image e p → s5.mem.cells p = s0.mem.cells p := fun p hp => by
    rw [hs5_cells p (fun hw => hdatApart p (Or.inl (by unfold Within at hw ⊢; omega)) hp)]
    exact hs1_img p hp
  -- Step 5: str x2, [x0, #16]
  have hf5 : e.prog.fetchMem s5.mem s5.pc = some i5 := hfetch_k s5 12 i5 (dec5 e) hs5_img hs5_pc
  have hcw5 : s5.mem.canWrite (s5.readReg64 (.gpr 0#5) + 0x10#64) 8 = true := by
    rw [hs5_x0]; exact hcanW_hdr s5.mem hs5_perm 16 (by omega)
  have hev5 : mkEvent i5 s5 =
      ({ pc := e.base + 48#64, low := sp1,
         accesses := [⟨true, addr a.header + 16#64, 8⟩], target := none } : Event) := by
    simp [mkEvent, i5, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, hs5_pc, hs5_sp, hs5_x0]
  let s6 := e.prog.evalInst i5 s5
  have hs6_eq : s6 = (s5.setMem (s5.mem.write64 (addr (a.header + 16)) (addr a.length))).advancePC := by
    dsimp [s6]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i5 s5 = _
    have h := exec_str_gpr_x64 0#5 2#5 0x10#64 s5 hcw5
    rw [hs5_x0, hs5_x2, addr_add_nat_eq] at h
    exact h
  have hs6_pc : s6.pc = e.base + 52#64 := by rw [hs6_eq, pc_advancePC, pc_setMem, hs5_pc, BitVec.add_assoc]; rfl
  have hs6_sp : s6.sp = sp1 := by rw [hs6_eq, sp_advancePC]; exact hs5_sp
  have hs6_run : s6.status = .Running := by rw [hs6_eq]; exact hs5_run
  have hs6_x0 : s6.readReg64 (.gpr 0#5) = addr a.header := by
    rw [hs6_eq, readReg64_advancePC, readReg64_setMem]; exact hs5_x0
  have hs6_x3 : s6.readReg64 (.gpr 3#5) = addr a.out := by
    rw [hs6_eq, readReg64_advancePC, readReg64_setMem]; exact hs5_x3
  have hs6_perm : ∀ p, s6.mem.perm p = s0.mem.perm p := fun p => by
    rw [hs6_eq, mem_advancePC, mem_setMem, perm_write64, hs5_perm p]
  have hs6_lazy : ∀ p, s0.mem.isLazyFree p = false → s6.mem.isLazyFree p = false := fun p hp => by
    rw [hs6_eq, mem_advancePC, mem_setMem]
    exact isLazyFree_write64_false _ _ p _ (hs5_lazy p hp)
  have hs6_cells : ∀ p, ¬Within (a.header + 16) 8 p → s6.mem.cells p = s5.mem.cells p := by
    intro p hp; rw [hs6_eq, mem_advancePC, mem_setMem]
    exact cells_write64_outside _ _ _ _ (fun j hj heq => hp (by
      rw [heq]; have := within_add_nat_range (a.header + 16) 0 j 8 hHdrFit16 (by omega) hj
      simpa using this))
  have hs6_outside : ∀ p, ¬Within a.header 24 p → ¬Within (sp0.toNat - 16) 16 p →
      s6.mem.cells p = s0.mem.cells p := by
    intro p hnh hns
    rw [hs6_cells p (fun hw => hnh (by unfold Within at hw ⊢; omega)),
      hs5_cells p (fun hw => hnh (by unfold Within at hw ⊢; omega)),
      hs1_cells p hns]
  have hs6_img : ∀ p, image e p → s6.mem.cells p = s0.mem.cells p := fun p hp => by
    rw [hs6_cells p (fun hw => hdatApart p (Or.inl (by unfold Within at hw ⊢; omega)) hp)]
    exact hs5_img p hp
  -- Step 6: mov x1, x3
  have hf6 : e.prog.fetchMem s6.mem s6.pc = some i6 := hfetch_k s6 13 i6 (dec6 e) hs6_img hs6_pc
  have hev6 : mkEvent i6 s6 = { pc := e.base + 52#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, i6, dataAccesses, hs6_pc, hs6_sp]
  let s7 := e.prog.evalInst i6 s6
  have hs7_eq : s7 = (s6.writeReg64 (.gpr 1#5) (addr a.out)).advancePC := by
    dsimp [s7]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i6 s6 = _
    have h := exec_mov_rr 1#5 3#5 s6
    rwa [hs6_x3] at h
  have hs7_pc : s7.pc = e.base + 56#64 := by rw [hs7_eq, pc_advancePC, pc_writeReg64, hs6_pc, BitVec.add_assoc]; rfl
  have hs7_sp : s7.sp = sp1 := by rw [hs7_eq, sp_advancePC]; exact hs6_sp
  have hs7_run : s7.status = .Running := by rw [hs7_eq]; exact hs6_run
  have hs7_mem : s7.mem = s6.mem := by rw [hs7_eq, mem_advancePC, mem_writeReg64]
  have hs7_x0 : s7.readReg64 (.gpr 0#5) = addr a.header := by
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ (by decide), hs6_x0]
  have hs7_x1 : s7.readReg64 (.gpr 1#5) = addr a.out := by
    rw [hs7_eq, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  -- Header words in s7.mem
  have hs7_hdr0 : s7.mem.read64 (addr a.header) = addr extent := by
    rw [hs7_mem]
    have h1 : s6.mem.read64 (addr a.header) = s5.mem.read64 (addr a.header) := by
      apply read64_of_cells_eq; intro j hj; apply hs6_cells
      have := within_add_nat_range a.header 0 j 8 hHdrFit0 (by omega) hj
      simp only [BitVec.add_zero] at this; unfold Within at this ⊢; omega
    rw [h1, hs5_eq, mem_advancePC, mem_setMem]
    have h2 : ((s1.mem.write64 (addr a.header) (addr extent)).write64 (addr (a.header + 8)) (addr (a.bytes - a.header))).read64 (addr a.header) =
        (s1.mem.write64 (addr a.header) (addr extent)).read64 (addr a.header) := by
      apply read64_of_cells_eq; intro j hj; apply cells_write64_outside; intro k hk heq
      have ht := congrArg BitVec.toNat heq
      rw [addr_add_nat a.header j (by unfold Fits at hHdrFit0; omega),
        addr_add_nat (a.header + 8) k (by unfold Fits at hHdrFit8; omega)] at ht
      simp only [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hHdrFit0; omega : a.header + j < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold Fits at hHdrFit8; omega : a.header + 8 + k < 2 ^ 64)] at ht
      omega
    rw [h2]
    exact read64_write64_eq s1.mem a.header (addr extent) hHdrFit0
  have hs7_hdr8 : s7.mem.read64 (addr (a.header + 8)) = addr (a.bytes - a.header) := by
    rw [hs7_mem]
    have h1 : s6.mem.read64 (addr (a.header + 8)) = s5.mem.read64 (addr (a.header + 8)) := by
      apply read64_of_cells_eq; intro j hj; apply hs6_cells
      have := within_add_nat_range a.header 8 j 16 (by unfold Fits; omega) (by omega) hj
      rw [addr_add_nat_eq] at this; unfold Within at this ⊢; omega
    rw [h1, hs5_eq, mem_advancePC, mem_setMem]
    exact read64_write64_eq _ (a.header + 8) (addr (a.bytes - a.header)) hHdrFit8
  have hs7_hdr16 : s7.mem.read64 (addr (a.header + 16)) = addr a.length := by
    rw [hs7_mem, hs6_eq, mem_advancePC, mem_setMem]
    exact read64_write64_eq s5.mem (a.header + 16) (addr a.length) hHdrFit16
  have hs7_s0 : s7.mem.read64 sp1 = s0.readReg64 (.gpr 29#5) := by
    rw [hs7_mem]; rw [← hs1_s0]; apply read64_of_cells_eq; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom 0 j (by omega)
    simp only [BitVec.add_zero] at hstk
    have hnh : ¬Within a.header 24 (sp1 + BitVec.ofNat 64 j) := (hstkApart _ hstk).2.2 ∘ Or.inl
    rw [hs6_cells _ (fun hw => hnh (by unfold Within at hw ⊢; omega)),
      hs5_cells _ (fun hw => hnh (by unfold Within at hw ⊢; omega))]
  have hs7_s1 : s7.mem.read64 (sp1 + 8#64) = s0.readReg64 (.gpr 30#5) := by
    rw [hs7_mem]; rw [← hs1_s1]; apply read64_of_cells_eq; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom 8 j (by omega)
    have hnh : ¬Within a.header 24 (sp1 + 8#64 + BitVec.ofNat 64 j) := (hstkApart _ hstk).2.2 ∘ Or.inl
    rw [hs6_cells _ (fun hw => hnh (by unfold Within at hw ⊢; omega)),
      hs5_cells _ (fun hw => hnh (by unfold Within at hw ⊢; omega))]
  -- Step 7: bl crypto_sha256 -> sSha
  let shaBase := shaAddress e
  have blTarget : e.base + 56#64 + callDisp e = shaBase := by
    unfold callDisp shaBase
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have hf7 : e.prog.fetchMem s7.mem s7.pc = some (i7 e) :=
    hfetch_k s7 14 (i7 e) hdecCall (fun p hp => by rw [hs7_mem]; exact hs6_img p hp) hs7_pc
  have hev7 : mkEvent (i7 e) s7 = { pc := e.base + 56#64, low := sp1, accesses := [], target := some shaBase } := by
    simp only [mkEvent, i7, hs7_pc, hs7_sp, dataAccesses, blTarget]
  let sSha := e.prog.evalInst (i7 e) s7
  have hsSha_def : sSha = (s7.writeReg64 (.gpr 30#5) (s7.pc + 4#64)).setPC (s7.pc + callDisp e) := by
    dsimp [sSha]; rw [hbaseEq]; rfl
  have hsSha_pc : sSha.pc = shaBase := by
    rw [hsSha_def]; change s7.pc + callDisp e = shaBase
    rw [hs7_pc, blTarget]
  have hsSha_sp : sSha.sp = sp1 := by rw [hsSha_def]; exact hs7_sp
  have hsSha_run : sSha.status = .Running := by rw [hsSha_def]; exact hs7_run
  have hsSha_mem : sSha.mem = s7.mem := by rw [hsSha_def, mem_setPC, mem_writeReg64]
  have hsSha_x0 : sSha.readReg64 .x0 = addr a.header := by
    rw [hsSha_def, readReg64_setPC]; change (s7.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs7_x0
  have hsSha_x1 : sSha.readReg64 .x1 = addr a.out := by
    rw [hsSha_def, readReg64_setPC]; change (s7.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 1#5) = _
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide)]; exact hs7_x1
  have hsSha_x30 : sSha.readReg64 .x30 = e.base + 60#64 := by
    rw [hsSha_def, readReg64_setPC]; change (s7.writeReg64 (.gpr 30#5) _).readReg64 (.gpr 30#5) = _
    rw [writeReg64_readReg64_same _ 30#5 (by decide), hs7_pc, BitVec.add_assoc]; rfl
  -- CallerEntry for crypto_sha256 at sSha
  let mSha : Lantern.Reference.Memory := fun p => sSha.mem.read8 p
  have hmSha_u64 : ∀ off v, off + 8 ≤ 24 → sSha.mem.read64 (addr (a.header + off)) = BitVec.ofNat 64 v →
      v < 2 ^ 64 → u64At mSha (a.header + off) = v := by
    intro off v hoff hrd hv
    have h1 := read64_toNat_eq_u64At sSha.mem mSha (fun _ => rfl) (a.header + off)
    rw [hrd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at h1
    exact h1.symm
  have hsSha_hdr0 : sSha.mem.read64 (addr a.header) = addr extent := by rw [hsSha_mem]; exact hs7_hdr0
  have hsSha_hdr8 : sSha.mem.read64 (addr (a.header + 8)) = addr (a.bytes - a.header) := by
    rw [hsSha_mem]; exact hs7_hdr8
  have hsSha_hdr16 : sSha.mem.read64 (addr (a.header + 16)) = addr a.length := by
    rw [hsSha_mem]; exact hs7_hdr16
  have hListSz : listSize mSha a.header = extent := by
    unfold listSize; apply hmSha_u64 0 extent (by omega) hsSha_hdr0 hSizeLt
  have hListOff : listOffset mSha a.header = a.bytes - a.header := by
    unfold listOffset; apply hmSha_u64 8 (a.bytes - a.header) (by omega) hsSha_hdr8 (by omega)
  have hListCnt : listCount mSha a.header = a.length := by
    unfold listCount; apply hmSha_u64 16 a.length (by omega) hsSha_hdr16 (by omega)
  have hhdr : ByteListHeader mSha a.header :=
    ⟨hHdr8, by rw [hListOff]; omega, by rw [hListOff]; omega,
     by rw [hListOff, hListCnt, hListSz],
     by unfold Fits; rw [hListSz]; unfold Fits at hHdrFitAll; exact hHdrFitAll⟩
  have hwf : (byteListAt mSha a.header).WellFormed := byteListAt_wellFormed mSha a.header hhdr
  have hbytesSz : (byteListAt mSha a.header).bytes.size = a.length := by
    rw [byteListAt_bytes, byteListBytes, bytesAt_size, hListCnt]
  have hPayloadSame : ∀ i < a.length, mSha (addr (a.bytes + i)) = m (addr (a.bytes + i)) := by
    intro i hi
    dsimp only [mSha]
    rw [hsSha_mem, hs7_mem]
    have hw : Within a.bytes a.length (addr (a.bytes + i)) := by
      unfold Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hBytesFits; omega)]; omega
    have hnh : ¬Within a.header 24 (addr (a.bytes + i)) := by
      unfold Within at hw ⊢; omega
    have hns : ¬Within (sp0.toNat - 16) 16 (addr (a.bytes + i)) := by
      intro hsub
      have hst := stack_of_sub_range e hsb (addr (a.bytes + i)) (by have := hsub.1; omega) (by have := hsub.2; omega)
      exact (hstkApart _ hst).2.1 (Or.inr ⟨good, by unfold Within at hw ⊢; dsimp [byteListSize]; omega⟩)
    simp only [Arm64.Memory.read8, hs6_outside _ hnh hns]
    exact hmem0 (addr (a.bytes + i))
  have hbytesEq : (byteListAt mSha a.header).bytes = bytesAt m a.bytes a.length := by
    rw [byteListAt_bytes]
    exact byteListBytes_eq_bytesAt m mSha a.header a.bytes a.length (by omega) hListOff hListCnt hPayloadSame
  have hsSha_shaCl : (Crypto.ARM64.Imported.program shaBase).CodeLoaded sSha.mem :=
    shaLoaded_of_pres e sSha.mem htext hplaced hshaCl0 (fun p hp => by rw [hsSha_mem, hs7_mem]; exact hs6_img p hp)
  have hsha_nat : shaBase.toNat = e.base.toNat + shaOffset e := by
    exact shaAddr_toNat e htext hplaced
  have hx0_nat : (sSha.readReg64 .x0).toNat = a.header := by
    rw [hsSha_x0, addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHdrLt]
  have hdigNat : (addr a.out).toNat = a.out := by
    rw [addr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hOutLt]
  have hin_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha extent) := by
    intro p ⟨ho, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
    dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
    rw [hsSha_x1, hdigNat] at ho
    rw [hx0_nat] at hi
    rcases hApart with hA | hA <;> omega
  have hstk_disj_out : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerStack sSha) := by
    intro p ⟨ho, hs⟩
    have hdig : writable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact Or.inr ho
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
      rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
      exact stack_of_sub_range e hsb p (by omega) (by omega)
    exact (hstkApart p hstk).2.2 hdig
  have hout_disj_img : (Crypto.ARM64.Imported.callerOutput sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨ho, hi⟩
    have hdig : writable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at ho
      rw [hsSha_x1, hdigNat] at ho; exact Or.inr ho
    exact hdatApart p hdig (shaBase_image e htext hplaced p hi)
  have hstk_disj_in : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerInput sSha extent) := by
    intro p ⟨hs, hi⟩
    have hstk : stack e p := by
      dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
      rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
      exact stack_of_sub_range e hsb p (by omega) (by omega)
    have hrd : readable m a p := by
      dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hi
      rw [hx0_nat] at hi; exact Or.inr ⟨good, hi⟩
    exact (hstkApart p hstk).2.1 hrd
  have hstk_disj_img : (Crypto.ARM64.Imported.callerStack sSha).Disjoint
      (Crypto.ARM64.Imported.callerImage shaBase) := by
    intro p ⟨hs, hi⟩
    dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hs
    rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hs
    exact (hstkApart p (stack_of_sub_range e hsb p (by omega) (by omega))).1
      (shaBase_image e htext hplaced p hi)
  have hInR : ∀ p, (Crypto.ARM64.Imported.callerInput sSha extent).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerInput, Crypto.Baseline.Region.Contains] at hp
    rw [hx0_nat] at hp
    rw [hsSha_mem, hs7_mem]
    exact canRead1_of_perm_eq p (hs6_perm p) (hs6_lazy p) (hreadPerm p (Or.inr ⟨good, hp⟩))
  have hStkR : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canRead p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hp
    have hstk := stack_of_sub_range e hsb p (by omega) (by omega)
    rw [hsSha_mem, hs7_mem]
    exact canRead1_of_perm_eq p (hs6_perm p) (hs6_lazy p) (hstkPerm p hstk).1
  have hStkW : ∀ p, (Crypto.ARM64.Imported.callerStack sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hp
    have hstk := stack_of_sub_range e hsb p (by omega) (by omega)
    rw [hsSha_mem, hs7_mem]
    exact canWrite1_of_perm_eq p (hs6_perm p) (hstkPerm p hstk).2
  have hOutW : ∀ p, (Crypto.ARM64.Imported.callerOutput sSha).Contains p → sSha.mem.canWrite p 1 = true := by
    intro p hp; dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at hp
    rw [hsSha_x1, hdigNat] at hp
    rw [hsSha_mem, hs7_mem]
    exact canWrite1_of_perm_eq p (hs6_perm p) (hwrtPerm p (Or.inr hp)).2
  have hentrySha : Crypto.ARM64.Imported.CallerEntry shaBase sSha (byteListAt mSha a.header) extent :=
    { layout := hwf
      size64 := by rw [byteListAt_size, hListSz]; exact hSizeLt
      accessible := by rw [byteListAt_size, hListSz]
      headerFits := by dsimp [extent]; omega
      length := by rw [hbytesSz]; exact hLenBound
      messageAligned := by rw [hx0_nat]; exact hHdr8
      digestAligned := by rw [hsSha_x1, hdigNat]; exact hOut8
      stackAligned := by rw [hsSha_sp]; exact sp_aligned_sub16 s0 halign
      stackAvailable := by rw [hsSha_sp, hsp1_nat]; omega
      inputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerInput]; rw [hx0_nat]; unfold Fits at hHdrFitAll; exact hHdrFitAll
      outputValid := by dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerOutput]; rw [hsSha_x1, hdigNat]; unfold Fits at hOutFits; exact hOutFits
      stackValid := by
        dsimp only [Crypto.Baseline.Region.Valid, Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack]
        rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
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
      sizeValue := by rw [hsSha_x0, hsSha_hdr0, byteListAt_size, hListSz]
      offsetValue := by
        have h8 : sSha.readReg64 .x0 + 8#64 = addr (a.header + 8) := by
          rw [hsSha_x0]; exact addr_add_nat_eq a.header 8
        rw [h8, hsSha_hdr8, byteListAt_offset, hListOff]
      countValue := by
        have h16 : sSha.readReg64 .x0 + 16#64 = addr (a.header + 16) := by
          rw [hsSha_x0]; exact addr_add_nat_eq a.header 16
        rw [h16, hsSha_hdr16, hbytesSz]
      bytes := fun i => by
        have hadd : sSha.readReg64 .x0 + BitVec.ofNat 64 ((byteListAt mSha a.header).offset + i.val) =
            addr (a.bytes + i.val) := by
          rw [hsSha_x0, byteListAt_offset, hListOff, addr_add_nat_eq, ← Nat.add_assoc,
            Nat.add_sub_cancel' (by omega)]
        rw [hadd]
        have hi : i.val < a.length := by simpa [hbytesSz] using i.isLt
        have h1 : (byteListAt mSha a.header).bytes.get! i.val = byteAt mSha (a.bytes + i.val) :=
          (congrArg (fun b : ByteArray => b.get! i.val) (byteListAt_bytes mSha a.header ▸ hbytesEq)).trans
            (bytesAt_get! m a.bytes a.length i.val hi) |>.trans (by
              have := hPayloadSame i.val hi; exact UInt8.eq_of_toBitVec_eq this.symm)
        rw [h1]; rfl
      pc := hsSha_pc
      running := hsSha_run
      loaded := hsSha_shaCl }
  -- Call CryptoCall.sha256_call
  have hfetch_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.fetchMem u.mem u.pc = some i := fun u i hf => by
    rw [hbaseEq, fetchMem_ofWords_eq e.base shaBase (linkedWords e) Crypto.ARM64.imageWords.toList
      [] [("crypto_sha256", shaBase)] Arm64.noSyscalls Arm64.noSyscalls]
    exact hf
  have heval_lift : ∀ (u : Arm64.State) (i : Arm64.Instr),
      (Crypto.ARM64.Imported.program shaBase).fetchMem u.mem u.pc = some i →
      e.prog.evalInst i u = (Crypto.ARM64.Imported.program shaBase).evalInst i u := fun u i _ => by
    rw [hbaseEq]; rfl
  obtain ⟨outSha, evsSha, resSha⟩ :=
    sha256_call hfetch_lift heval_lift hsSha_x1 (by rw [← byteListAt_bytes, hbytesSz]; exact hLenBound) hentrySha
  have ciActual : Crypto.ARM64.Imported.CallInputs shaBase sSha (bytesAt m a.bytes a.length) := by
    rw [← hbytesEq]; exact Crypto.ARM64.Imported.caller_entry_inputs _ _ _ _ hentrySha
  obtain ⟨out2, exec2, path2, stableSha, _, _, _, _, hrun2, _⟩ :=
    Crypto.ARM64.Imported.whole_call_sha256_staticPath shaBase sSha (bytesAt m a.bytes a.length) ciActual
  obtain ⟨obsActual, hobsActual⟩ :=
    Crypto.ARM64.Imported.runWords_observed _ sSha out2 exec2
  have hobs_ci : Crypto.ARM64.Imported.runWordsObserved
      (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 (bytesAt m a.bytes a.length).size)) sSha =
      some (out2, obsActual) := hobsActual
  have hcodeBound := Crypto.ARM64.Imported.whole_call_code_bound (BitVec.ofNat 64 a.length)
  have hbound64 : a.length < 2 ^ 64 := hLenLt64
  have hcount : (BitVec.ofNat 64 a.length).toNat = a.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbound64]
  rw [hcount] at hcodeBound
  have hlenEq : (Crypto.ARM64.Imported.wholeCallBeforeReturnCode (BitVec.ofNat 64 a.length)).length + 1 =
      (Crypto.ARM64.Imported.wholeCallCode (BitVec.ofNat 64 a.length)).length := by
    rw [Crypto.ARM64.Imported.whole_call_final_return, List.length_append, List.length_singleton]
  obtain ⟨evsSha', pairsSha', hwSha', hevsSha', hplenSha', hncSha'⟩ :=
    dwalk_of_staticPath shaBase mkEvent
      (Crypto.ARM64.Imported.wholeCallBeforeReturnCode (BitVec.ofNat 64 a.length))
      Crypto.ARM64.imageWords[150]! .x30 sSha out2 Crypto.ARM64.Imported.final_return_decode
      (Crypto.ARM64.Imported.whole_call_without_return (BitVec.ofNat 64 a.length)).2
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]
          exact Crypto.ARM64.Imported.whole_call_permitted (BitVec.ofNat 64 a.length))
      ciActual.loaded
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; simpa [bytesAt_size] using exec2)
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; simpa [bytesAt_size] using path2)
      hrun2
  have hwSha'_lift : DWalk e.prog mkEvent 0 sSha out2 evsSha' :=
    dwalk_transfer hfetch_lift heval_lift hwSha'
  have hwalk_sha : DWalk e.prog mkEvent 0 sSha outSha evsSha := resSha.dwalk
  obtain ⟨rfl, rfl⟩ := DWalk.unique hwalk_sha hwSha'_lift
  have hevs_obs_eq : evsSha = obsActual.map obsToEvent := by
    have hw_obs := dwalk_of_runWordsObserved shaBase
      (Crypto.ARM64.Imported.wholeCallBeforeReturnCode (BitVec.ofNat 64 a.length))
      Crypto.ARM64.imageWords[150]! .x30 sSha outSha obsActual
      Crypto.ARM64.Imported.final_return_decode
      (Crypto.ARM64.Imported.whole_call_without_return (BitVec.ofNat 64 a.length)).2
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]
          exact Crypto.ARM64.Imported.whole_call_permitted (BitVec.ofNat 64 a.length))
      ciActual.loaded
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; simpa [bytesAt_size] using hobsActual)
      (by rw [← Crypto.ARM64.Imported.whole_call_final_return]; simpa [bytesAt_size] using path2)
      resSha.running
    have hw_obs_lift : DWalk e.prog mkEvent 0 sSha outSha (obsActual.map obsToEvent) :=
      dwalk_transfer hfetch_lift heval_lift hw_obs
    exact (DWalk.unique hwalk_sha hw_obs_lift).2
  -- Confidentiality / confinement for obsActual via sha256_logical_safe
  let authSha : Crypto.Baseline.Authority :=
    ⟨fun p => sSha.mem.canRead p 1 = true,
     fun p => sSha.mem.canWrite p 1 = true,
     fun p => sSha.mem.canExec p 1 = true⟩
  have hpvEntry : Crypto.ARM64.Imported.PermissionViewInputs shaBase sSha (byteListAt mSha a.header) extent authSha :=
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
        rw [byteListAt_offset, hListOff, hbytesSz, bv_add_toNat (by rw [hx0_nat]; omega)] at hp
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
    Crypto.ARM64.Imported.sha256_logical_safe shaBase sSha (byteListAt mSha a.header) extent authSha hpvEntry
  have ciLog := Crypto.ARM64.Imported.permission_view_inputs shaBase sSha (byteListAt mSha a.header) extent authSha hpvEntry
  have hpubSelf : Crypto.ARM64.Imported.SamePublicCall sSha (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha a.header)) :=
    { input := rfl, output := rfl, stack := rfl, link := rfl,
      offset := by rw [Crypto.ARM64.Imported.logicalState, Crypto.ARM64.Imported.logicalMemory_read64]; rfl }
  obtain ⟨hobs_eq_log, _⟩ :=
    Crypto.ARM64.Imported.sha256_observations_equal shaBase sSha
      (Crypto.ARM64.Imported.logicalState shaBase sSha (byteListAt mSha a.header))
      (bytesAt m a.bytes a.length) (byteListAt mSha a.header).bytes
      ciActual ciLog hpubSelf (by rw [hbytesEq]) outSha outLog obsActual obsLog
      hobs_ci logRes.observed
  have hout_frame_outside : ∀ p, ¬Within (sp0.toNat - 432) 416 p → ¬Within a.out 32 p →
      outSha.mem.cells p = s7.mem.cells p := by
    intro p hns hnd
    have hge : 416 ≤ (p - Crypto.ARM64.Imported.entryStack sSha).toNat := by
      rw [Crypto.ARM64.Imported.entryStack, hsSha_sp]
      have h1 : (sp0 - 16#64 - 416#64).toNat = sp0.toNat - 432 := by
        dsimp only [sp0] at *
        rw [bv_sub_toNat (by rw [bv_sub_toNat (by omega)]; omega), bv_sub_toNat (by omega)]; omega
      exact addr_sub_outside (a := sp0 - 16#64 - 416#64) (len := 416) (by rw [h1]; omega) (by rw [h1]; exact hns)
    have hdisj : 32 ≤ (p - addr a.out).toNat :=
      addr_sub_outside (a := addr a.out) (len := 32)
        (by rw [hdigNat]; unfold Fits at hOutFits; exact hOutFits)
        (by rw [hdigNat]; exact hnd)
    rw [← hsSha_mem]
    exact resSha.frame p hge hdisj
  have hout_s0 : outSha.mem.read64 sp1 = s0.readReg64 (.gpr 29#5) := by
    rw [← hs7_s0]; apply read64_of_cells_eq; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom 0 j (by omega)
    simp only [BitVec.add_zero] at hstk
    have hns : ¬Within (sp0.toNat - 432) 416 (sp1 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within, sp0] at *
      rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at h; omega
    exact hout_frame_outside _ hns (fun ho => (hstkApart _ hstk).2.2 (Or.inr ho))
  have hout_s1 : outSha.mem.read64 (sp1 + 8#64) = s0.readReg64 (.gpr 30#5) := by
    rw [← hs7_s1]; apply read64_of_cells_eq; intro j hj
    have hstk := stack_of_sp1_off e hsb hroom 8 j (by omega)
    have hns : ¬Within (sp0.toNat - 432) 416 (sp1 + 8#64 + BitVec.ofNat 64 j) := by
      intro h; dsimp only [Within, sp0] at *
      rw [bv_add_toNat (by rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega),
        bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at h; omega
    exact hout_frame_outside _ hns (fun ho => (hstkApart _ hstk).2.2 (Or.inr ho))
  have hout_cells_pres : ∀ p, ¬Within (sp0.toNat - 432) 416 p → ¬Within a.out 32 p →
      ¬Within a.header 24 p → ¬Within (sp0.toNat - 16) 16 p →
      outSha.mem.cells p = s0.mem.cells p := by
    intro p hns416 hnd hnh hns16
    rw [hout_frame_outside p hns416 hnd, hs7_mem, hs6_outside p hnh hns16]
  have hout_img : ∀ p, image e p → outSha.mem.cells p = s0.mem.cells p := by
    intro p hp; dsimp only [sp0] at *
    have hstk := fun hsub : Within (sp0.toNat - 432) 416 p =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := hsub.1; dsimp only [sp0] at *; omega) (by have := hsub.2; dsimp only [sp0] at *; omega))).1 hp
    have hstk16 := fun hsub : Within (sp0.toNat - 16) 16 p =>
      (hstkApart p (stack_of_sub_range e hsb p (by have := hsub.1; dsimp only [sp0] at *; omega) (by have := hsub.2; dsimp only [sp0] at *; omega))).1 hp
    have hnd := fun ho => hdatApart p (Or.inr ho) hp
    have hnh := fun hh => hdatApart p (Or.inl hh) hp
    exact hout_cells_pres p hstk hnd hnh hstk16
  have hout_perm0 : ∀ p, Within (sp0.toNat - 16) 16 p →
      outSha.mem.perm p = s0.mem.perm p ∧ (s0.mem.isLazyFree p = false → outSha.mem.isLazyFree p = false) := by
    intro p hp; dsimp only [sp0] at *
    have hp1' := hp.1; have hp2' := hp.2
    have hstk : stack e p := stack_of_sub_range e hsb p (by omega) (by omega)
    have hns416 : ¬Within (sp0.toNat - 432) 416 p := by
      intro h; dsimp only [sp0] at *; have := h.1; have := h.2; omega
    have hnd : ¬Within a.out 32 p := fun ho => (hstkApart p hstk).2.2 (Or.inr ho)
    have hfc := hout_frame_outside p hns416 hnd
    have hp1 : outSha.mem.perm p = s7.mem.perm p := by simp [Arm64.Memory.perm, hfc]
    have hl1 : outSha.mem.isLazyFree p = s7.mem.isLazyFree p := by simp [Arm64.Memory.isLazyFree, hfc]
    rw [hs7_mem] at hp1 hl1
    exact ⟨hp1.trans (hs6_perm p), fun hlf => hl1.trans (hs6_lazy p hlf)⟩
  have hs7_nv : ∀ k, 18 ≤ k → k ≤ 28 → s7.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne1 : BitVec.ofNat 5 k ≠ 1#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne5 : BitVec.ofNat 5 k ≠ 5#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne4 : BitVec.ofNat 5 k ≠ 4#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [hs7_eq, readReg64_advancePC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ _ _ _ hne1,
      hs6_eq, readReg64_advancePC, readReg64_setMem,
      hs5_eq, readReg64_advancePC, readReg64_setMem]
    exact hs4_nv k hk1 hk2
  have hsSha_nv : ∀ k, 18 ≤ k → k ≤ 28 → sSha.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [hsSha_def, readReg64_setPC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ _ _ _ hne30]
    exact hs7_nv k hk1 hk2
  have hout_nv : ∀ k, 19 ≤ k → k ≤ 28 → outSha.readReg64 (argReg k) = s0.readReg64 (argReg k) := fun k hk1 hk2 =>
    (resSha.calleeSaved k hk1 (by omega)).trans (hsSha_nv k (by omega) hk2)
  have hout_x18 : outSha.readReg64 (argReg 18) = s0.readReg64 (argReg 18) :=
    resSha.x18.trans (hsSha_nv 18 (by omega) (by omega))
  have hout_pc : outSha.pc = e.base + 60#64 := resSha.pc.trans hsSha_x30
  have hout_sp : outSha.sp = sp1 := resSha.sp.trans hsSha_sp
  -- Post-call steps 8 and 9: ldp x29, x30, [sp], #0x10; ret
  have hcl_out : e.prog.CodeLoaded outSha.mem :=
    callerLoaded_of_pres e outSha.mem htext hplaced hbaseEq hcl0 hout_img
  have hfResume : e.prog.fetchMem outSha.mem outSha.pc = some iResume := by
    rw [hbaseEq, hout_pc]
    exact fetch_linked e outSha.mem (hbaseEq ▸ hcl_out) 15 iResume (decodeResume e)
  let sResume := e.prog.evalInst iResume outSha
  have hsResume : sResume = outSha.setPC (e.base + 68#64) := by
    dsimp only [sResume]; rw [hbaseEq]
    change outSha.setPC (outSha.pc + 8#64) = _
    rw [hout_pc, BitVec.add_assoc]; rfl
  have hresumeRun : sResume.status = .Running := hsResume.symm ▸ resSha.running
  have hresumeEvent : mkEvent iResume outSha =
      { pc := e.base + 60#64, low := sp1, accesses := [], target := none } := by
    simp [mkEvent, dataAccesses, hout_pc, hout_sp]
  have hf8 : e.prog.fetchMem sResume.mem sResume.pc = some i8 := by
    have hd : (Arm64.Program.ofWords e.base (linkedWords e) [] Arm64.noSyscalls).CodeLoaded outSha.mem := by
      rwa [← hbaseEq]
    rw [hsResume, hbaseEq]
    exact fetch_linked e outSha.mem hd 17 i8 (dec8 e)
  have hsp1_aligned : outSha.spAligned = true := by
    rw [Arm64.State.spAligned, hout_sp]; exact sp_aligned_sub16 s0 halign |> fun h => by
      apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
      change (sp1.toNat &&& 15) = 0
      have hal : sp0.toNat % 16 = 0 := halign
      rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hsp1_nat]; omega
  have hcanR_s0 : outSha.mem.canRead sp1 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hw : Within (sp0.toNat - 16) 16 (sp1 + BitVec.ofNat 64 j) := by
      unfold Within; rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
    have hstk := stack_of_sp1_off e hsb hroom 0 j (by omega)
    simp only [BitVec.add_zero] at hstk
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk).1
  have hcanR_s1 : outSha.mem.canRead (sp1 + 8#64) 8 = true := by
    apply canRead8_of_canRead1; intro j hj
    have hadd : sp1 + 8#64 + BitVec.ofNat 64 j = sp1 + BitVec.ofNat 64 (8 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd]
    have hw : Within (sp0.toNat - 16) 16 (sp1 + BitVec.ofNat 64 (8 + j)) := by
      unfold Within; rw [bv_add_toNat (by rw [hsp1_nat]; omega), hsp1_nat]; omega
    have hstk := stack_of_sp1_off e hsb hroom 8 j (by omega)
    have hstk' : stack e (sp1 + BitVec.ofNat 64 (8 + j)) := by
      dsimp only [sp1, sp0] at *; rw [← hadd]; exact hstk
    exact canRead1_of_perm_eq _ (hout_perm0 _ hw).1 (hout_perm0 _ hw).2 (hstkPerm _ hstk').1
  let s9 := e.prog.evalInst i8 sResume
  let restoredStart := outSha.setPC (e.base + 68#64)
  have hs9_def : s9 = (((restoredStart.writeReg64 .sp sp0).writeReg64 (.gpr 29#5)
      (s0.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5) (s0.readReg64 (.gpr 30#5))).advancePC := by
    have hcr1 : outSha.mem.canRead outSha.sp 8 = true := by rw [hout_sp]; exact hcanR_s0
    have hcr2 : outSha.mem.canRead (outSha.sp + 8#64) 8 = true := by rw [hout_sp]; exact hcanR_s1
    dsimp only [s9]; rw [hbaseEq, hsResume]
    change Arm64.execInstWithSvc Arm64.noSyscalls i8 (outSha.setPC (e.base + 68#64)) = _
    have h := exec_ldp_sp_post_x64 29#5 30#5 0x10#64 (outSha.setPC (e.base + 68#64)) hsp1_aligned hcr1 hcr2
    change _ = (((restoredStart.writeReg64 .sp (outSha.sp + 0x10#64)).writeReg64
      (.gpr 29#5) (outSha.mem.read64 outSha.sp)).writeReg64
      (.gpr 30#5) (outSha.mem.read64 (outSha.sp + 8#64))).advancePC at h
    rw [hout_sp, hout_s0, hout_s1, show sp1 + 0x10#64 = sp0 from by dsimp [sp1]; bv_omega] at h
    exact h
  have h9_run : s9.status = .Running := by rw [hs9_def]; exact resSha.running
  have h9_pc : s9.pc = e.base + 72#64 := by
    rw [hs9_def, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64]
    change (e.base + 68#64) + 4#64 = e.base + 72#64
    rw [BitVec.add_assoc]; rfl
  have h9_sp : s9.sp = sp0 := by rw [hs9_def, sp_advancePC]; simp [State.writeReg64, RegFile.write]
  have h9_mem : s9.mem = outSha.mem := by rw [hs9_def]; rfl
  have h8_ev : mkEvent i8 sResume =
      { pc := e.base + 68#64, low := sp1,
        accesses := [⟨false, sp1, 8⟩, ⟨false, sp0 - 8#64, 8⟩], target := none } := by
    simp [mkEvent, i8, dataAccesses, Arm64.evalAddrMode, hsResume, State.setPC, hout_sp, Arm64.MemWidth.bytes]
    dsimp [sp1]; bv_omega
  have hcl9 : e.prog.CodeLoaded s9.mem := by rw [h9_mem]; exact hcl_out
  have hf9 : e.prog.fetchMem s9.mem s9.pc = some i9 := by
    rw [hbaseEq, h9_pc]
    exact fetch_linked e s9.mem (by simpa [hbaseEq] using hcl9) 18 i9 (dec9 e)
  let f := e.prog.evalInst i9 s9
  have hf_def : f = s9.setPC (s0.readReg64 (.gpr 30#5)) := by
    dsimp only [f]; rw [hbaseEq]; change Arm64.execInstWithSvc Arm64.noSyscalls i9 s9 = _; dsimp only [i9, Arm64.execInstWithSvc]
    have hx30 : s9.readReg64 (.gpr 30#5) = s0.readReg64 (.gpr 30#5) := by
      rw [hs9_def, readReg64_advancePC]; exact writeReg64_readReg64_same _ 30#5 (by decide) _
    rw [hx30]
  have h9_ev : mkEvent i9 s9 =
      { pc := e.base + 72#64, low := sp0, accesses := [], target := none } := by
    simp [mkEvent, i9, dataAccesses, h9_pc, h9_sp]
  have hwLast : DWalk e.prog mkEvent 0 s9 f [mkEvent i9 s9] :=
    DWalk.last h9_run hf9 rfl (by change f.status = .Running; rw [hf_def]; exact h9_run)
  have hwPost : DWalk e.prog mkEvent 0 outSha f
      [mkEvent iResume outSha, mkEvent i8 sResume, mkEvent i9 s9] :=
    .step resSha.running hfResume (by simp [isReturn]) (.step hresumeRun hf8 (by simp [i8, isReturn]) hwLast)
  rw [hresumeEvent, h8_ev, h9_ev] at hwPost
  have hf_pc : f.pc = s0.readReg64 (argReg 30) := by rw [hf_def]; rfl
  have hf_sp : f.sp = sp0 := by rw [hf_def]; exact h9_sp
  have hf_x0 : f.readReg64 (argReg 0) = 0#64 := by
    rw [hf_def, readReg64_setPC, hs9_def, readReg64_advancePC]
    change (((outSha.writeReg64 .sp sp0).writeReg64 (.gpr 29#5) _).writeReg64 (.gpr 30#5) _).readReg64 (.gpr 0#5) = 0#64
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp]
    exact resSha.status
  have hf_nv : ∀ k, 19 ≤ k → k ≤ 29 → f.readReg64 (argReg k) = s0.readReg64 (argReg k) := by
    intro k hk1 hk2
    rw [hf_def, readReg64_setPC, hs9_def, readReg64_advancePC]; dsimp only [argReg] at *
    by_cases hk29 : k = 29
    · subst hk29; rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · have hne30 : BitVec.ofNat 5 k ≠ 30#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      have hne29 : BitVec.ofNat 5 k ≠ 29#5 := by intro h; have := congrArg BitVec.toNat h; simp at this; omega
      rw [writeReg64_readReg64_diff _ _ _ _ hne30, writeReg64_readReg64_diff _ _ _ _ hne29,
        readReg64_writeReg64_sp]
      exact hout_nv k hk1 (by omega)
  have hf_x18 : f.readReg64 (argReg 18) = s0.readReg64 (argReg 18) := by
    rw [hf_def, readReg64_setPC, hs9_def, readReg64_advancePC]; dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_diff _ _ _ _ (by decide),
      readReg64_writeReg64_sp]
    exact hout_x18
  have hf_mem : f.mem = outSha.mem := by rw [hf_def]; exact h9_mem
  -- Stitch full DWalk
  have he7 : e.prog.evalInst (i7 e) s7 = sSha := rfl
  have hcomb : DWalk e.prog mkEvent 1 sSha f
      (evsSha ++ [mkEvent iResume outSha, mkEvent i8 sResume, mkEvent i9 s9]) := by
    rw [← hresumeEvent, ← h8_ev, ← h9_ev] at hwPost
    exact dwalk_bind0 resSha.dwalk hwPost
  rw [hresumeEvent, h8_ev, h9_ev] at hcomb
  have hd7 : depthAfter (i7 e) 0 = 1 := depthAfter_call 0 (by simp [i7, isCall])
  have hw7 : DWalk e.prog mkEvent 0 s7 f ([mkEvent (i7 e) s7] ++ (evsSha ++ [
      { pc := e.base + 60#64, low := sp1, accesses := [], target := none },
      { pc := e.base + 68#64, low := sp1, accesses := [⟨false, sp1, 8⟩, ⟨false, sp0 - 8#64, 8⟩], target := none },
      { pc := e.base + 72#64, low := sp0, accesses := [], target := none }])) :=
    .step hs7_run hf7 (by simp [i7, isReturn]) (by rw [he7, hd7]; exact hcomb)
  have hwPre : DWalk e.prog mkEvent 0 s0 f (preEvents e sp0 a ++ ([mkEvent (i7 e) s7] ++ (evsSha ++
      [ { pc := e.base + 60#64, low := sp1, accesses := [], target := none },
        { pc := e.base + 68#64, low := sp1, accesses := [⟨false, sp1, 8⟩, ⟨false, sp0 - 8#64, 8⟩], target := none },
        { pc := e.base + 72#64, low := sp0, accesses := [], target := none } ]))) := by
    have hTrim := prep.prepend (.step hs4_run hf4 (by simp [i4, isReturn])
      (.step hs5_run hf5 (by simp [i5, isReturn]) (.step hs6_run hf6 (by simp [i6, isReturn]) hw7)))
    rw [ite_eq_right (Nat.not_le.mpr hLenBound), hev4, hev5, hev6] at hTrim
    exact hTrim
  rw [hev7] at hwPre
  let obs := preEvents e sp0 a ++
    [{ pc := e.base + 56#64, low := sp1, accesses := [], target := some shaBase }] ++
    evsSha ++
    [ { pc := e.base + 60#64, low := sp1, accesses := [], target := none },
        { pc := e.base + 68#64, low := sp1, accesses := [⟨false, sp1, 8⟩, ⟨false, sp0 - 8#64, 8⟩], target := none },
      { pc := e.base + 72#64, low := sp0, accesses := [], target := none } ]
  have hwAll : DWalk e.prog e.mkEvent 0 s0 f obs := by
    rw [hmk]
    simpa [obs, List.append_assoc] using hwPre
  -- Result properties in f.mem
  have hf_hdr_pres : ∀ p, Within a.header 24 p → f.mem.read8 p = sSha.mem.read8 p := by
    intro p hp
    have hns416 : ¬Within (sp0.toNat - 432) 416 p := by
      intro hs; dsimp only [sp0] at *
      exact (hstkApart p (stack_of_sub_range e hsb p (by have := hs.1; omega) (by have := hs.2; omega))).2.2 (Or.inl hp)
    have hnd : ¬Within a.out 32 p := by
      intro ho; unfold Apart at hApart; unfold Within at hp ho; omega
    rw [hf_mem]
    simp [Arm64.Memory.read8, hout_frame_outside p hns416 hnd, hsSha_mem]
  have hres_f : result m a Status.OK (fun p => f.mem.read8 p) := by
    unfold result
    rw [ite_eq_left good]
    refine ⟨rfl, ⟨hSizeLt, ?_⟩, ⟨by omega, ?_⟩, ⟨hLenLt64, ?_⟩, ?_⟩
    · change u64At (fun p => f.mem.read8 p) a.header = extent
      have hcongr : u64At (fun p => f.mem.read8 p) a.header = u64At mSha a.header := by
        unfold u64At; apply readLE_congr; intro i hi
        rw [← addr_add_nat_eq]
        exact hf_hdr_pres _ (by simpa using within_add_nat_range a.header 0 i 24 hHdrFit (by omega) hi)
      exact hcongr.trans hListSz
    · have hcongr : u64At (fun p => f.mem.read8 p) (a.header + 8) = u64At mSha (a.header + 8) := by
        unfold u64At; apply readLE_congr; intro i hi
        rw [← addr_add_nat_eq]
        exact hf_hdr_pres _ (by have := within_add_nat_range a.header 8 i 24 hHdrFit (by omega) hi; rwa [addr_add_nat_eq] at this)
      exact hcongr.trans hListOff
    · have hcongr : u64At (fun p => f.mem.read8 p) (a.header + 16) = u64At mSha (a.header + 16) := by
        unfold u64At; apply readLE_congr; intro i hi
        rw [← addr_add_nat_eq]
        exact hf_hdr_pres _ (by have := within_add_nat_range a.header 16 i 24 hHdrFit (by omega) hi; rwa [addr_add_nat_eq] at this)
      exact hcongr.trans hListCnt
    · rw [hf_mem]
      have hd := resSha.digest
      rw [← byteListAt_bytes, hbytesEq] at hd
      exact hd
  have hunchanged_f : ∀ p, ¬writable m a p → ¬stack e p → f.mem.read8 p = m p := by
    intro p hnw hns
    have hns416 : ¬Within (sp0.toNat - 432) 416 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; dsimp only [sp0] at *; omega) (by have := h.2; dsimp only [sp0] at *; omega))
    have hns16 : ¬Within (sp0.toNat - 16) 16 p := fun h =>
      hns (stack_of_sub_range e hsb p (by have := h.1; dsimp only [sp0] at *; omega) (by have := h.2; dsimp only [sp0] at *; omega))
    have hnh : ¬Within a.header 24 p := fun h => hnw (Or.inl h)
    have hnd : ¬Within a.out 32 p := fun h => hnw (Or.inr h)
    have hfc := (hout_frame_outside p hns416 hnd).trans (hs7_mem ▸ hs6_outside p hnh hns16)
    rw [hf_mem]; simp [Arm64.Memory.read8, hfc]; exact hmem0 p
  -- Confinement for evsSha
  have hevs_confined : ∀ ev ∈ evsSha, ev.target = none ∧
      (∀ acc ∈ ev.accesses, ∀ i, i < acc.bytes →
        if acc.write then
          Within a.out 32 (acc.address + BitVec.ofNat 64 i) ∨
          stack e (acc.address + BitVec.ofNat 64 i)
        else
          readable m a (acc.address + BitVec.ofNat 64 i) ∨
          stack e (acc.address + BitVec.ofNat 64 i) ∨
          image e (acc.address + BitVec.ofNat 64 i)) ∧
      (sp0 - ev.low).toNat ≤ 432 := by
    intro ev hev
    rw [hevs_obs_eq, hobs_eq_log, List.mem_map] at hev
    obtain ⟨obsE, hobs_mem, rfl⟩ := hev
    refine ⟨rfl, ?_, ?_⟩
    · intro acc hacc i hi
      dsimp only [obsToEvent] at hacc
      rw [List.mem_map] at hacc
      obtain ⟨acc', hacc', rfl⟩ := hacc
      have hvw := logRes.confined obsE hobs_mem acc' hacc' i hi
      dsimp only [toModelAccess]
      by_cases hw : acc'.write = true
      · simp only [hw, ↓reduceIte] at hvw ⊢
        rcases hvw with hout | hsk
        · left; dsimp only [Crypto.ARM64.Imported.callerOutput, Crypto.Baseline.Region.Contains] at hout
          rw [hsSha_x1, hdigNat] at hout; exact hout
        · right; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hsk
          dsimp only [sp0] at *
          rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hsk
          exact stack_of_sub_range e hsb _ (by omega) (by omega)
      · have hwf' : acc'.write = false := Bool.eq_false_iff.mpr hw
        simp only [hwf', Bool.false_eq_true, ↓reduceIte] at hvw ⊢
        rcases hvw with hhd | hpl | him | hsk
        · left; dsimp only [Crypto.ARM64.Imported.callerHeader, Crypto.Baseline.Region.Contains] at hhd
          have hx0n : (addr a.header).toNat = a.header := by rw [← hsSha_x0, hx0_nat]
          rw [hx0_nat] at hhd
          apply Or.inr
          refine ⟨good, ?_⟩
          change Within a.header extent _
          unfold Within; dsimp only [extent]; exact ⟨hhd.1, by have := hhd.2; omega⟩
        · left; dsimp only [Crypto.ARM64.Imported.callerPayload, Crypto.Baseline.Region.Contains] at hpl
          have hx0n : (addr a.header).toNat = a.header := by rw [← hsSha_x0, hx0_nat]
          rw [byteListAt_offset, hListOff, hbytesSz, bv_add_toNat (by rw [hx0_nat]; omega), hx0_nat] at hpl
          apply Or.inr
          refine ⟨good, ?_⟩
          change Within a.header extent _
          unfold Within; dsimp only [extent]; exact ⟨by have := hpl.1; omega, by have := hpl.2; omega⟩
        · right; right; exact shaBase_image e htext hplaced _ him
        · right; left; dsimp only [Crypto.ARM64.Imported.callerStack, Crypto.ARM64.Imported.entryStack, Crypto.Baseline.Region.Contains] at hsk
          dsimp only [sp0] at *
          rw [hsSha_sp, bv_sub_toNat (by rw [hsp1_nat]; omega), hsp1_nat] at hsk
          exact stack_of_sub_range e hsb _ (by omega) (by omega)
    · have hsb_obs := logRes.stackBound obsE hobs_mem
      rw [hsSha_sp, hsp1_nat] at hsb_obs
      have hle2 : obsE.sp.toNat ≤ sp0.toNat := by omega
      dsimp only [obsToEvent]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle2)]
      omega
  have hsteps_sha : evsSha.length ≤ 512 + 4000 * ((a.length + 8) / 64 + 1) := by
    have h := resSha.stepsBound
    rw [← byteListAt_bytes, hbytesEq, bytesAt_size] at h
    exact h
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
    · change result m a (f.readReg64 (argReg 0)).toNat _
      rw [hf_x0]; exact hres_f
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
      simp only [obs, List.mem_append] at hev
      rcases hev with ((h1 | h3) | h4) | h5
      · rcases preEvents_writes_mem e a hsb hroom hHdrFit ev h1 acc hacc_mem hw i hi_mem with hhdr | hstk
        · exact Or.inl (Or.inl hhdr)
        · exact absurd hstk hnotStk
      · simp only [List.mem_singleton] at h3; rw [h3] at hacc_mem; simp at hacc_mem
      · have hcw := (hevs_confined ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, ↓reduceIte] at hcw
        rcases hcw with hout | hstk
        · exact Or.inl (Or.inr hout)
        · exact absurd hstk hnotStk
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · simp at hacc_mem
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
      rcases hev with ((h1 | h3) | h4) | h5
      · exact Or.inl (Or.inl (preEvents_reads_mem e a hLenFits ev h1 acc hacc_mem hw i hi_mem))
      · simp only [List.mem_singleton] at h3; rw [h3] at hacc_mem; simp at hacc_mem
      · have hcr := (hevs_confined ev h4).2.1 acc hacc_mem i hi_mem
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hcr
        rcases hcr with hrd | hstk | himg
        · exact Or.inl hrd
        · exact absurd hstk hnotStk
        · exact absurd himg hnotImg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · simp at hacc_mem
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc_mem
          rcases hacc_mem with rfl | rfl
          · exact absurd (by simpa [sp1] using stack_of_sp1_off e hsb hroom 0 i (by dsimp only at hi_mem; omega)) hnotStk
          · have hsp0_8 : sp0 - 8#64 = sp1 + 8#64 := by dsimp [sp1]; bv_omega
            rw [hsp0_8] at hnotStk
            exact absurd (stack_of_sp1_off e hsb hroom 8 i (by dsimp only at hi_mem; omega)) hnotStk
        · simp at hacc_mem
    · exact fun p hw _ hs => hunchanged_f p hw hs
    · intro c hc
      dsimp only [project, calls] at hc
      rw [List.mem_filterMap] at hc
      rcases hc with ⟨ev, hev, htarget⟩
      simp only [obs, List.mem_append] at hev
      rcases hev with ((h1 | h3) | h4) | h5
      · dsimp only [preEvents] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at htarget
      · simp only [List.mem_singleton] at h3; rw [h3] at htarget
        simp only [Option.map_some, Option.some.injEq] at htarget
        rw [← htarget, hcalleeSha]; simp [spec, Sha256At.spec]
      · rw [(hevs_confined ev h4).1] at htarget; simp at htarget
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl <;> simp at htarget
    · dsimp only [project]
      apply stackUse_le_of_all
      intro ev hev
      simp only [obs, List.mem_append] at hev
      rcases hev with ((h1 | h3) | h4) | h5
      · dsimp only [preEvents] at h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · rw [BitVec.sub_self]; dsimp only [spec, Sha256At.spec]; simp
        all_goals (
          dsimp only [spec, Sha256At.spec, sp1]
          have h16 : (sp0 - (sp0 - 16#64)).toNat = 16 := by bv_omega
          rw [h16]; decide)
      · simp only [List.mem_singleton] at h3; rw [h3]
        dsimp only [spec, Sha256At.spec]
        have h16 : (sp0 - sp1).toNat = 16 := by dsimp [sp1]; bv_omega
        rw [h16]; decide
      · exact (hevs_confined ev h4).2.2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
        rcases h5 with rfl | rfl | rfl
        · dsimp only [spec, Sha256At.spec]
          have h16 : (sp0 - sp1).toNat = 16 := by dsimp [sp1]; bv_omega
          rw [h16]; decide
        · dsimp only [spec, Sha256At.spec]
          have h16 : (sp0 - sp1).toNat = 16 := by dsimp [sp1]; bv_omega
          rw [h16]; decide
        · rw [BitVec.sub_self]; dsimp only [spec, Sha256At.spec]; simp
    · dsimp only [project, stepBound]
      simp only [obs, List.length_append, preEvents_length, List.length_cons, List.length_nil]
      omega
  have fpSha : platformState outSha = platformState sSha :=
    show platformState (Crypto.ARM64.Imported.returnStable outSha) =
      platformState (Crypto.ARM64.Imported.returnStable sSha) from congrArg platformState stableSha
  have fpEntry : platformState sSha = platformState e.state := by
    have h := prep.platform
    have ht : platformState sSha = platformState s7 := by
      change platformState (e.prog.evalInst (i7 e) s7) = _
      rw [hbaseEq]
      rfl
    rw [ht, hs7_eq, hs6_eq, hs5_eq]
    exact h
  have fpReturn : platformState f = platformState outSha := by
    rw [hf_def, hs9_def]
    rfl
  have hret : ReturnedWithPlatform e f :=
    ⟨⟨hf_pc, hf_sp, hf_nv, hf_x18⟩, fpReturn.trans (fpSha.trans fpEntry)⟩
  have hlen : obs.length ≤ stepBound m a := by
    simp only [obs, List.length_append, preEvents_length, List.length_cons, List.length_nil, stepBound]
    omega
  have hsSha_off8 : sSha.mem.read64 (sSha.readReg64 .x0 + 8#64) = BitVec.ofNat 64 (a.bytes - a.header) := by
    have h8 : sSha.readReg64 .x0 + 8#64 = addr (a.header + 8) := by
      rw [hsSha_x0, addr_add_nat_eq]
    rw [h8, hsSha_hdr8]
  refine ⟨obs, f, hwAll, hguar, hret, hlen, evsSha, obsActual, sSha, outSha, ?_, hevs_obs_eq, ciActual,
    hsSha_pc, hsSha_sp, hsSha_x0, hsSha_x1, hsSha_x30, hsSha_off8, ?_⟩
  · simp only [obs, sp1, shaBase, sp0, List.append_assoc]
  · simpa [bytesAt_size] using hobsActual



private abbrev iOverflow : Instr := .moveWide .W64 .MOVZ .x0 4#16 0

private theorem decodeOverflow (e : Contract.Env) : decode (linkedArr e)[16]! = some iOverflow :=
  (decodeFixed e 16 (by decide)).trans (by decide)

private def overflowTail (e : Contract.Env) : List Event :=
  [ { pc := e.base + 64#64, low := e.state.sp - 16#64, accesses := [], target := none },
    { pc := e.base + 68#64, low := e.state.sp - 16#64,
      accesses := [⟨false, e.state.sp - 16#64, 8⟩, ⟨false, e.state.sp - 8#64, 8⟩], target := none },
    { pc := e.base + 72#64, low := e.state.sp, accesses := [], target := none } ]

private def overflowEvents (e : Contract.Env) (a : Args) : List Event :=
  guardEvents e a (if 2 ^ 61 ≤ a.length then 8 else 11) ++ overflowTail e

private theorem overflowAccesses (e : Contract.Env) (a : Args) :
    (overflowEvents e a).flatMap Event.accesses =
      [⟨true, e.state.sp - 16#64, 8⟩, ⟨true, e.state.sp - 8#64, 8⟩,
       ⟨false, addr a.lengthAddr, 8⟩,
       ⟨false, e.state.sp - 16#64, 8⟩, ⟨false, e.state.sp - 8#64, 8⟩] := by
  by_cases high : 2 ^ 61 ≤ a.length <;> simp only [overflowEvents, high, ↓reduceIte] <;> rfl

private theorem overflowCalls (e : Contract.Env) (a : Args) : calls e (overflowEvents e a) = [] := by
  by_cases high : 2 ^ 61 ≤ a.length <;> simp only [overflowEvents, high, ↓reduceIte] <;> rfl

private theorem overflowStack (e : Contract.Env) (a : Args) :
    stackUse e (overflowEvents e a) ≤ 432 := by
  apply stackUse_le_of_all
  intro ev hev
  have h16 : (e.state.sp - (e.state.sp - 16#64)).toNat = 16 := by bv_omega
  simp only [overflowEvents, List.mem_append] at hev
  rcases hev with hp | ht
  · have hall := List.mem_of_mem_take hp
    dsimp only [preEvents] at hall
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hall
    rcases hall with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [h16]
  · simp only [overflowTail, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · change (e.state.sp - (e.state.sp - 16#64)).toNat ≤ 432; rw [h16]; decide
    · change (e.state.sp - (e.state.sp - 16#64)).toNat ≤ 432; rw [h16]; decide
    · simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem eval_overflow (e : Contract.Env) (m : Reference.Memory) (a : Args)
    (hent : entry m a) (hfix : fixEnv e)
    (hadm : Admissible (argsList a) (spec.stackBound .arm64 m a) (spec.readable m a) (spec.writable m a) e m)
    (bad : ¬validSize a) :
    ∃ f, DWalk e.prog e.mkEvent 0 e.state f (overflowEvents e a) ∧
      spec.Guarantees .arm64 stepBound (stack e) m a (project e f (overflowEvents e a)) ∧
      ReturnedWithPlatform e f := by
  obtain ⟨saved, checked, h⟩ := prepare e m a hent hfix hadm
  rcases hfix with ⟨htext, _, hmk, hprog, _, _, _⟩
  have hs : e.stackBytes = 432 := hadm.stackBytes
  have hr : 432 ≤ e.state.sp.toNat := hadm.stackRoom
  let sp := e.state.sp - 16#64
  have hsp8 : e.state.sp - 8#64 = sp + 8#64 := by dsimp only [sp]; bv_omega
  have rsp (off i : Nat) (hi : off + i < 16) :
      stack e (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
    stack_of_sp1_off e hs hr off i hi
  have fetch (u : Arm64.State) (k : Fin 19) (inst : Instr)
      (hd : decode (linkedArr e)[k.val]! = some inst)
      (hm : u.mem = saved.mem)
      (hp : u.pc = e.base + BitVec.ofNat 64 (4 * k.val)) :
      e.prog.fetchMem u.mem u.pc = some inst := by
    have cl := callerLoaded_of_pres e u.mem htext hadm.placed hprog hadm.loaded
      (fun p hp => by rw [hm]; exact h.preservedImage p hp)
    rw [hprog, hp]
    exact fetch_linked e u.mem (by simpa only [hprog] using cl) k inst hd
  have checkedPC' : checked.pc = e.base + 64#64 := by rw [h.pc, checkedPC, ite_eq_right bad]
  have hfetch16 := fetch checked 16 iOverflow (decodeOverflow e) h.mem checkedPC'
  let marked := e.prog.evalInst iOverflow checked
  have mark : marked = (checked.writeReg64 .x0 4#64).advancePC := by
    dsimp only [marked]; rw [hprog]
    rfl
  have markPC : marked.pc = e.base + 68#64 := by
    rw [mark, pc_advancePC, pc_writeReg64, checkedPC', BitVec.add_assoc]; rfl
  have markMem : marked.mem = saved.mem := h.mem
  have markSP : marked.sp = sp := by rw [mark]; exact h.sp
  have markRun : marked.status = .Running := by rw [mark]; exact h.running
  have markAligned : marked.spAligned = true := by
    have hA := sp_aligned_sub16 e.state hadm.spAligned
    unfold Arm64.State.spAligned
    apply beq_iff_eq.mpr; apply BitVec.eq_of_toNat_eq
    change (marked.sp.toNat &&& 15) = 0
    rw [markSP, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact hA
  have readStack (off : Nat) (ho : off + 8 ≤ 16) :
      marked.mem.canRead (sp + BitVec.ofNat 64 off) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    rw [markMem]
    exact canRead1_of_perm_eq _ (h.perm _) (h.lazyFree _) (hadm.stackPerm _ (rsp off j (by omega))).1
  have rd0 : marked.mem.canRead marked.sp 8 = true := by
    rw [markSP]; simpa only [BitVec.add_zero] using readStack 0 (by decide)
  have rd8 : marked.mem.canRead (marked.sp + 8#64) 8 = true := by rw [markSP]; exact readStack 8 (by decide)
  have hfetch17 := fetch marked 17 i8 (dec8 e) markMem markPC
  let restored := e.prog.evalInst i8 marked
  have restore : restored = (((marked.writeReg64 .sp e.state.sp).writeReg64 (.gpr 29#5)
      (e.state.readReg64 (.gpr 29#5))).writeReg64 (.gpr 30#5) (e.state.readReg64 (.gpr 30#5))).advancePC := by
    dsimp only [restored]; rw [hprog]
    change Arm64.execInstWithSvc Arm64.noSyscalls i8 marked = _
    have ex := exec_ldp_sp_post_x64 29#5 30#5 16#64 marked markAligned rd0 rd8
    have back : sp + 16#64 = e.state.sp := by dsimp only [sp]; bv_omega
    rw [markSP, markMem, h.x29, h.x30, back] at ex
    exact ex
  have restoredPC : restored.pc = e.base + 72#64 := by
    rw [restore, pc_advancePC, pc_writeReg64, pc_writeReg64, pc_writeReg64, markPC, BitVec.add_assoc]; rfl
  have restoredMem : restored.mem = saved.mem := by rw [restore]; exact markMem
  have restoredSP : restored.sp = e.state.sp := by rw [restore]; rfl
  have restoredRun : restored.status = .Running := by rw [restore]; exact markRun
  have hfetch18 := fetch restored 18 i9 (dec9 e) restoredMem restoredPC
  let f := e.prog.evalInst i9 restored
  have newLR : restored.readReg64 (.gpr 30#5) = e.state.readReg64 (.gpr 30#5) := by
    rw [restore, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have fin : f = restored.setPC (e.state.readReg64 (.gpr 30#5)) := by
    dsimp only [f]; rw [hprog]
    change restored.setPC (restored.readReg64 (.gpr 30#5)) = _
    rw [newLR]
  have e16 : mkEvent iOverflow checked =
      { pc := e.base + 64#64, low := sp, accesses := [], target := none } := by
    simp [mkEvent, dataAccesses, checkedPC', h.sp, sp]
  have e17 : mkEvent i8 marked =
      { pc := e.base + 68#64, low := sp,
        accesses := [⟨false, sp, 8⟩, ⟨false, e.state.sp - 8#64, 8⟩], target := none } := by
    simp [mkEvent, i8, dataAccesses, evalAddrMode, MemWidth.bytes, markPC, markSP, hsp8]
  have e18 : mkEvent i9 restored =
      { pc := e.base + 72#64, low := e.state.sp, accesses := [], target := none } := by
    simp [mkEvent, i9, dataAccesses, restoredPC, restoredSP]
  have wtail : DWalk e.prog mkEvent 0 checked f [mkEvent iOverflow checked, mkEvent i8 marked, mkEvent i9 restored] :=
    .step h.running hfetch16 (by decide)
      (.step markRun hfetch17 (by decide) (.last restoredRun hfetch18 rfl (by change f.status = _; rw [fin]; exact restoredRun)))
  rw [e16, e17, e18] at wtail
  have w : DWalk e.prog e.mkEvent 0 e.state f (overflowEvents e a) := by
    rw [hmk]; exact h.prepend wtail
  have fp : platformState f = platformState e.state := by
    rw [fin, restore, mark]
    exact h.platform
  have stat : f.readReg64 (argReg 0) = 4#64 := by
    rw [fin, readReg64_setPC, restore, readReg64_advancePC]
    dsimp only [argReg]
    rw [writeReg64_readReg64_diff _ 30#5 0#5 _ (by decide),
      writeReg64_readReg64_diff _ 29#5 0#5 _ (by decide), readReg64_writeReg64_sp,
      mark, readReg64_advancePC, writeReg64_readReg64_same _ _ (by decide)]
  have preserved (k : Nat) (lo : 18 ≤ k) (hi : k ≤ 29) :
      f.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    by_cases hk : k = 29
    · subst hk
      rw [fin, readReg64_setPC, restore, readReg64_advancePC]
      dsimp only [argReg]
      rw [writeReg64_readReg64_diff _ _ _ _ (by decide), writeReg64_readReg64_same _ _ (by decide)]
    · have n30 : BitVec.ofNat 5 k ≠ 30#5 := by intro he; have := congrArg BitVec.toNat he; simp at this; omega
      have n29 : BitVec.ofNat 5 k ≠ 29#5 := by intro he; have := congrArg BitVec.toNat he; simp at this; omega
      have n0 : BitVec.ofNat 5 k ≠ 0#5 := by intro he; have := congrArg BitVec.toNat he; simp at this; omega
      rw [fin, readReg64_setPC, restore, readReg64_advancePC]
      dsimp only [argReg]
      rw [writeReg64_readReg64_diff _ _ _ _ n30, writeReg64_readReg64_diff _ _ _ _ n29,
        readReg64_writeReg64_sp, mark, readReg64_advancePC, writeReg64_readReg64_diff _ _ _ _ n0]
      exact h.gprs k lo (by omega)
  have preservedMem (p : Reference.Address) (outside : ¬stack e p) : f.mem.read8 p = m p := by
    have nt : ¬Within (e.state.sp.toNat - 16) 16 p := fun ht =>
      outside (stack_of_sub_range e hs p (by have := ht.1; omega) (by have := ht.2; omega))
    have fm : f.mem = saved.mem := by rw [fin]; exact restoredMem
    rw [fm]
    simp only [Arm64.Memory.read8, h.cells p nt]
    exact hadm.memory p
  have fromOutput (p : Reference.Address) (hp : spec.writable m a p) : ¬stack e p :=
    fun stk => (hadm.stackApart p stk).2.2 hp
  have preservingRange (b len : Nat) (fit : Fits b len)
      (grant : ∀ p, Within b len p → spec.writable m a p) :
      SameBytes m (fun p => f.mem.read8 p) b len := by
    intro i hi
    apply preservedMem
    apply fromOutput
    apply grant
    have hb : b + i < 2 ^ 64 := by unfold Fits at fit; omega
    unfold Within addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    exact ⟨by omega, by omega⟩
  have hdrFits : Fits a.header 24 := by unfold Fits; have := hent.2.2.1; have := hent.2.2.2.1; omega
  have hdr := preservingRange a.header 24 hdrFits (fun _ hh => Or.inl hh)
  have dig := preservingRange a.out 32 hent.2.2.2.2.2.1 (fun _ hd => Or.inr hd)
  have separated (want : Bool) (p : Reference.Address) (hp : p ∈ dataBytes e want (overflowEvents e a)) :
      want = false ∧ Within a.lengthAddr 8 p := by
    unfold dataBytes at hp
    rw [overflowAccesses, List.mem_filter] at hp
    obtain ⟨aMem, hFilter⟩ := hp
    have nostack : ¬stack e p := by
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hFilter
      exact hFilter.1
    rw [List.mem_flatMap] at aMem
    obtain ⟨access, ha, hi⟩ := aMem
    rw [List.mem_filter] at ha
    obtain ⟨ha, hw⟩ := ha
    rw [DataAccess.addresses, List.mem_map] at hi
    obtain ⟨i, hi, rfl⟩ := hi
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (nostack (by simpa only [BitVec.add_zero] using rsp 0 i (by dsimp at hi; omega)))
    · exact False.elim (nostack (by rw [hsp8]; exact rsp 8 i (by dsimp at hi; omega)))
    · exact ⟨(beq_iff_eq.mp hw).symm,
        by simpa using within_add_nat_range a.lengthAddr 0 i 8 hent.2.2.2.2.2.2.2.1 (by decide) hi⟩
    · exact False.elim (nostack (by simpa only [BitVec.add_zero] using rsp 0 i (by dsimp at hi; omega)))
    · exact False.elim (nostack (by rw [hsp8]; exact rsp 8 i (by dsimp at hi; omega)))
  refine ⟨f, w, ?_, ⟨⟨?_, ?_, fun k hk hi => preserved k (by omega) hi, preserved 18 (by decide) (by decide)⟩, fp⟩⟩
  · refine {
      result := ?_
      writes := ?_
      reads := ?_
      unchanged := ?_
      rollback := ?_
      noFailedEffects := fun _ => rfl
      calls := ?_
      stack := ?_
      steps := ?_
      effects := rfl }
    · change result m a (f.readReg64 (argReg 0)).toNat _
      rw [stat, result, ite_eq_right bad]
      exact ⟨rfl, hdr, dig⟩
    · intro p hp
      cases (separated true p hp).1
    · intro p hp
      exact Or.inl (Or.inl (separated false p hp).2)
    · exact fun p _ _ out => preservedMem p out
    · intro _ p impossible; cases impossible
    · change ∀ c ∈ calls e (overflowEvents e a), _
      rw [overflowCalls]; simp
    · exact overflowStack e a
    · by_cases high : 2 ^ 61 ≤ a.length
      · change (overflowEvents e a).length ≤ stepBound m a
        have count : (overflowEvents e a).length = 11 := by rw [overflowEvents, ite_eq_left high]; rfl
        rw [count]; unfold stepBound; omega
      · change (overflowEvents e a).length ≤ stepBound m a
        have count : (overflowEvents e a).length = 14 := by rw [overflowEvents, ite_eq_right high]; rfl
        rw [count]; unfold stepBound; omega
  · rw [fin]; rfl
  · rw [fin]; exact restoredSP

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a hent ⟨hfix, hadm⟩
  by_cases good : validSize a
  · obtain ⟨evs, f, w, guar, ret, _, _⟩ := eval_fn e m a hent hfix hadm good
    refine ⟨⟨f, project e f evs, evs, w, rfl⟩, ?_⟩
    intro f' run' ⟨evs', w', proj⟩
    obtain ⟨rfl, rfl⟩ := DWalk.unique w w'
    rw [proj]
    exact ⟨guar, ret⟩
  · obtain ⟨f, w, guar, ret⟩ := eval_overflow e m a hent hfix hadm good
    refine ⟨⟨f, project e f (overflowEvents e a), overflowEvents e a, w, rfl⟩, ?_⟩
    intro f' run' ⟨evs', w', proj⟩
    obtain ⟨rfl, eq⟩ := DWalk.unique w w'
    rw [proj, ← eq]
    exact ⟨guar, ret⟩




private theorem sameShaAddress (e₁ e₂ : Contract.Env) (base : e₁.base = e₂.base)
    (text : e₁.textBytes = e₂.textBytes) : shaAddress e₁ = shaAddress e₂ :=
  congrArg₂ (fun b t => b + BitVec.ofNat 64 (t - 896)) base text

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2200000 in
/-- Repeated calls can differ in unused caller-saved registers. -/
theorem eventsAtSameAddresses (e₁ e₂ : Contract.Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (admissible₁ : machine.admissible e₁ m₁ a) (admissible₂ : machine.admissible e₂ m₂ a)
    (hbase : e₁.base = e₂.base) (htext : e₁.textBytes = e₂.textBytes)
    (hsp : e₁.state.sp = e₂.state.sp)
    {f₁ f₂ : Arm64.State} {evs₁ evs₂ : List Event}
    (walk₁ : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ evs₁)
    (walk₂ : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by
  have ⟨fix₁, adm₁⟩ := admissible₁
  have ⟨fix₂, adm₂⟩ := admissible₂
  have hsha := sameShaAddress e₁ e₂ hbase htext
  by_cases good : validSize a
  · obtain ⟨es₁, f₁', w₁, _, _, _, sha₁, obs₁, s₁, out₁, he₁, hos₁, ci₁,
        _, sp₁, x0₁, x1₁, lr₁, off₁, ro₁⟩ := eval_fn e₁ m₁ a entry₁ fix₁ adm₁ good
    obtain ⟨es₂, f₂', w₂, _, _, _, sha₂, obs₂, s₂, out₂, he₂, hos₂, ci₂,
        _, sp₂, x0₂, x1₂, lr₂, off₂, ro₂⟩ := eval_fn e₂ m₂ a entry₂ fix₂ adm₂ good
    obtain ⟨rfl, rfl⟩ := DWalk.unique w₁ walk₁
    obtain ⟨rfl, rfl⟩ := DWalk.unique w₂ walk₂
    have pubCall : Crypto.ARM64.Imported.SamePublicCall s₁ s₂ :=
      { input := by rw [x0₁, x0₂]
        output := by rw [x1₁, x1₂]
        stack := by rw [sp₁, sp₂, hsp]
        link := by rw [lr₁, lr₂, hbase]
        offset := by rw [off₁, off₂] }
    obtain ⟨obsEq, _⟩ := Crypto.ARM64.Imported.sha256_observations_equal (shaAddress e₁) s₁ s₂
      (bytesAt m₁ a.bytes a.length) (bytesAt m₂ a.bytes a.length)
      ci₁ (hsha.symm ▸ ci₂) pubCall (by simp only [bytesAt_size])
      out₁ out₂ obs₁ obs₂ ro₁ ro₂
    have shaEvents : sha₁ = sha₂ := by rw [hos₁, hos₂, obsEq]
    refine ⟨?_, ?_⟩
    · rw [he₁, he₂, shaEvents]
      simp only [preEvents, hbase, hsp, hsha]
    · have noCalls (e : Contract.Env) (obs : List Crypto.ARM64.Imported.InstructionObservation) :
          calls e (obs.map obsToEvent) = [] := by
        rw [calls, List.filterMap_eq_nil_iff]
        intro ev hv
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
        rfl
      have name₁ := fix₁.2.2.2.2.1
      have name₂ := fix₂.2.2.2.2.1
      rw [he₁, he₂]
      simp only [calls, List.filterMap_append]
      have f₁ := noCalls e₁ obs₁
      have f₂ := noCalls e₂ obs₂
      rw [hos₁, hos₂]
      dsimp only [calls] at f₁ f₂
      rw [f₁, f₂]
      simp [preEvents, name₁, name₂]
  · obtain ⟨u₁, w₁, _, _⟩ := eval_overflow e₁ m₁ a entry₁ fix₁ adm₁ good
    obtain ⟨u₂, w₂, _, _⟩ := eval_overflow e₂ m₂ a entry₂ fix₂ adm₂ good
    obtain ⟨rfl, rfl⟩ := DWalk.unique w₁ walk₁
    obtain ⟨rfl, rfl⟩ := DWalk.unique w₂ walk₂
    exact ⟨by simp only [overflowEvents, guardEvents, overflowTail, preEvents, hbase, hsp],
      (overflowCalls e₁ a).trans (overflowCalls e₂ a).symm⟩

theorem publicEvents (e₁ e₂ : Contract.Env) (m₁ m₂ : Reference.Memory) (a : Args)
    (entry₁ : spec.entry m₁ a) (entry₂ : spec.entry m₂ a)
    (admissible₁ : machine.admissible e₁ m₁ a) (admissible₂ : machine.admissible e₂ m₂ a)
    (statePub : machine.samePublic e₁ e₂)
    {f₁ f₂ : Arm64.State} {evs₁ evs₂ : List Event}
    (walk₁ : DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ evs₁)
    (walk₂ : DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ evs₂) :
    evs₁ = evs₂ ∧ calls e₁ evs₁ = calls e₂ evs₂ := by
  exact eventsAtSameAddresses e₁ e₂ m₁ m₂ a entry₁ entry₂ admissible₁ admissible₂
    statePub.1 statePub.2.1 statePub.2.2.2.2.2.1 walk₁ walk₂

theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ statePub _ exec₁ exec₂
  obtain ⟨evs₁, walk₁, proj₁⟩ := exec₁
  obtain ⟨evs₂, walk₂, proj₂⟩ := exec₂
  obtain ⟨evsEq, callsEq⟩ := publicEvents e₁ e₂ m₁ m₂ a ent₁ ent₂ adm₁ adm₂ statePub walk₁ walk₂
  rcases statePub with ⟨base, text, _, bound, _, sp, _⟩
  have hstk (p : Reference.Address) : stack e₁ p = stack e₂ p := propext (by simp only [stack, sp, bound])
  have himg (p : Reference.Address) : image e₁ p = image e₂ p := propext (by simp only [image, Within, base, text])
  have sameData (b : Bool) : dataBytes e₁ b evs₁ = dataBytes e₂ b evs₂ := by
    rw [evsEq]; unfold dataBytes
    refine congrArg (fun predicate => List.filter predicate _) (funext fun p => ?_)
    have hs : stack e₁ p ↔ stack e₂ p := Iff.of_eq (hstk p)
    have hi : image e₁ p ↔ image e₂ p := Iff.of_eq (himg p)
    by_cases sk : stack e₁ p <;> by_cases im : image e₁ p
    · simp [sk, im, hs.mp sk, hi.mp im]
    · simp [sk, im, hs.mp sk, mt hi.mpr im]
    · simp [sk, im, mt hs.mpr sk, hi.mp im]
    · simp [sk, im, mt hs.mpr sk, mt hi.mpr im]
  rw [proj₁, proj₂]
  exact ⟨sameData false, sameData true, callsEq, rfl, congrArg List.length evsEq⟩

section Witness

private def wBase : BitVec 64 := 0x100000#64
private def wShaBase : BitVec 64 := wBase + 80#64
private def wSp : BitVec 64 := 0x400000#64
private def wArgs : Args := ⟨0x200000, 0x200018, 64, 0x300000, 0x200080⟩

private def wProg : Arm64.Program :=
  Arm64.Program.ofWords wBase (Linked.relocatedWords 24#64).toList [] Arm64.noSyscalls

private def wShaProg : Arm64.Program := Crypto.ARM64.Imported.program wShaBase

private def wMem : Arm64.Memory :=
  { cells := fun p =>
      if 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76 then
        some (some Perm.rx, wProg.code[p.toNat - 0x100000]!)
      else if 0x100050 ≤ p.toNat ∧ p.toNat < 0x100050 + 896 then
        some (some Perm.rx, wShaProg.code[p.toNat - 0x100050]!)
      else some (some Perm.rw, if p = addr wArgs.lengthAddr then 64#8 else 0#8) }

private def wMemory : Reference.Memory := fun p => wMem.read8 p

private def wState : Arm64.State :=
  { pc := wBase
    sp := wSp
    regs := (((RegFile.empty.write 0#5 (addr wArgs.bytes)).write 1#5 (addr wArgs.lengthAddr)).write
        2#5 (addr wArgs.header)).write 3#5 (addr wArgs.out)
    mem := wMem
    status := .Running
    pstate := default }

private def wEnv : Contract.Env :=
  { state := wState
    prog := wProg
    base := wBase
    textBytes := 80 + 896
    calleeName := fun p => if p = wShaBase then "crypto_sha256" else ""
    mkEvent := mkEvent
    stackBytes := 432
    entryOffset := 0 }

private theorem codeLoaded_of_cells_fn (prog : Arm64.Program) (m : Arm64.Memory) (n : Nat)
    (hal : prog.base.toNat % 4 = 0) (hlen : prog.code.length = n) (hfit : prog.base.toNat + n ≤ 2 ^ 64)
    (hcells : ∀ i, i < n →
      m.cells (prog.base + BitVec.ofNat 64 i) = some (some Arm64.Perm.rx, prog.code[i]!)) :
    prog.CodeLoaded m := by
  rw [Arm64.Program.CodeLoaded]
  refine ⟨hal, by rw [hlen]; exact hfit, fun i hi => ?_⟩
  let p := prog.base + BitVec.ofNat 64 i
  have h := hcells i (by rwa [← hlen])
  rw [getElem!_pos prog.code i hi] at h
  change m.read8 p = _ ∧ m.perm p = _ ∧ m.isLazyFree p = _
  simp only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree, p, h]
  exact ⟨trivial, rfl, rfl⟩

private theorem wProg_loaded : wProg.CodeLoaded wMem := by
  have hlen : wProg.code.length = 76 := by
    change (Arm64.Program.ofWords wBase (Linked.relocatedWords 24#64).toList).code.length = 76
    rw [ofWords_code_length, Array.length_toList]
    rfl
  refine codeLoaded_of_cells_fn wProg wMem 76 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wProg.base + BitVec.ofNat 64 i).toNat = 0x100000 + i := by
    change (BitVec.ofNat 64 0x100000 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100000 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_left (by omega : 0x100000 ≤ 0x100000 + i ∧ 0x100000 + i < 0x100000 + 76)]
  simp

private theorem wShaProg_loaded : wShaProg.CodeLoaded wMem := by
  have hlen : wShaProg.code.length = 896 := Crypto.ARM64.Imported.program_code_length _
  refine codeLoaded_of_cells_fn wShaProg wMem 896 (by decide) hlen (by decide) (fun i hi => ?_)
  have hp : (wShaProg.base + BitVec.ofNat 64 i).toNat = 0x100050 + i := by
    change (BitVec.ofNat 64 0x100050 + BitVec.ofNat 64 i).toNat = _
    rw [bv_add_toNat (by change 0x100050 + i < 2 ^ 64; omega)]; rfl
  dsimp only [wMem]
  rw [hp, ite_eq_right (by omega : ¬ (0x100000 ≤ 0x100050 + i ∧ 0x100050 + i < 0x100000 + 76)),
    ite_eq_left (by omega : 0x100050 ≤ 0x100050 + i ∧ 0x100050 + i < 0x100050 + 896)]
  simp

private theorem wCanRW (p : Reference.Address) (high : 0x100050 + 896 ≤ p.toNat) :
    wMem.canRead p 1 = true ∧ wMem.canWrite p 1 = true := by
  have hcell : wMem.cells p = some (some Perm.rw, if p = addr wArgs.lengthAddr then 64#8 else 0#8) := by
    dsimp only [wMem]
    rw [ite_eq_right (by omega : ¬ (0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + 76)),
      ite_eq_right (by omega : ¬ (0x100050 ≤ p.toNat ∧ p.toNat < 0x100050 + 896))]
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree, Arm64.Memory.perm, Arm64.Memory.isLazyFree, hcell, Arm64.Perm.rw]
  decide

private theorem wReadHigh (p : Reference.Address) (h : spec.readable wMemory wArgs p) : 0x200000 ≤ p.toNat := by
  rcases h with hl | ⟨_, hd⟩
  · have lo := hl.1; change 0x200080 ≤ p.toNat at lo; omega
  · exact hd.1

private theorem wWriteHigh (p : Reference.Address) (h : spec.writable wMemory wArgs p) : 0x200000 ≤ p.toNat := by
  rcases h with h | h
  · exact h.1
  · have lo := h.1; change 0x300000 ≤ p.toNat at lo; omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem pairWitness : ∃ e m a, spec.entry m a ∧ machine.admissible e m a ∧
    a.bytes = a.header + 24 ∧ a.length = 64 ∧ Apart a.header 88 a.lengthAddr 8 := by
  refine ⟨wEnv, wMemory, wArgs, ?_, ?_, rfl, rfl, by unfold Apart wArgs; decide⟩
  · change entry wMemory wArgs
    unfold entry Fits Apart validSize byteListSize HoldsU64
    decide +kernel
  · refine ⟨⟨by decide, rfl, rfl, rfl, rfl, wShaProg_loaded, by decide +kernel⟩, ?_⟩
    refine {
      loaded := wProg_loaded
      placed := by decide
      running := rfl
      pc := rfl
      memory := fun _ => rfl
      argCount := by decide
      argRegs := ?_
      argFit := by decide
      spAligned := by decide
      stackBytes := rfl
      stackRoom := by decide
      stackApart := ?_
      dataApart := ?_
      stackPerm := ?_
      readPerm := ?_
      writePerm := ?_ }
    · intro i hi
      match i with
      | 0 | 1 | 2 | 3 => decide +revert
      | _ + 4 => change _ < 4 at hi; omega
    · intro p hs
      change 0x400000 - 432 ≤ p.toNat ∧ p.toNat < 0x400000 at hs
      refine ⟨?_, ?_, ?_⟩
      · intro hi; change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (80 + 896) at hi; omega
      · intro hp
        rcases hp with hp | ⟨_, hp⟩
        · have high := hp.2; change p.toNat < 0x200080 + 8 at high; omega
        · have high := hp.2; change p.toNat < 0x200000 + 88 at high; omega
      · intro hp
        rcases hp with hp | hp
        · have high := hp.2; change p.toNat < 0x200000 + 24 at high; omega
        · have high := hp.2; change p.toNat < 0x300000 + 32 at high; omega
    · intro p hw hi
      have low := wWriteHigh p hw
      change 0x100000 ≤ p.toNat ∧ p.toNat < 0x100000 + (80 + 896) at hi
      omega
    · intro p hp
      change 0x400000 - 432 ≤ p.toNat ∧ p.toNat < 0x400000 at hp
      exact wCanRW p (by omega)
    · intro p hp
      have low := wReadHigh p hp
      exact (wCanRW p (by omega)).1
    · intro p hp
      have low := wWriteHigh p hp
      exact wCanRW p (by omega)

end Witness


theorem nonVacuity : ∃ e m a, spec.entry m a ∧ machine.admissible e m a := by
  obtain ⟨e, m, a, he, ha, _⟩ := pairWitness
  exact ⟨e, m, a, he, ha⟩

end Lantern.Proofs.ARM64.lantern_sha256_at

namespace Lantern.ARM64.lantern_sha256_at

abbrev machine : Lantern.Contract.Machine Lantern.Reference.Sha256At.Args :=
  Lantern.Proofs.ARM64.lantern_sha256_at.machine

abbrev stepBound : Lantern.Reference.Memory → Lantern.Reference.Sha256At.Args → Nat :=
  Lantern.Proofs.ARM64.lantern_sha256_at.stepBound

theorem equal :
    Lantern.Reference.Sha256At.spec.Equal .arm64 stepBound machine :=
  Lantern.Proofs.ARM64.lantern_sha256_at.equal

theorem publicTrace :
    Lantern.Reference.Sha256At.spec.PublicTrace machine :=
  Lantern.Proofs.ARM64.lantern_sha256_at.publicTrace

theorem nonVacuity :
    ∃ e m a,
      Lantern.Reference.Sha256At.spec.entry m a ∧
      machine.admissible e m a :=
  Lantern.Proofs.ARM64.lantern_sha256_at.nonVacuity

open Lantern.Proofs.ARM64.Contract

theorem controlTrace
    (e₁ e₂ : machine.Env) (m₁ m₂ : Lantern.Reference.Memory) (a : Lantern.Reference.Sha256At.Args)
    (f₁ f₂ : machine.Final) (pcs₁ pcs₂ : List Lantern.Reference.Address)
    (entry₁ : Lantern.Reference.Sha256At.spec.entry m₁ a)
    (entry₂ : Lantern.Reference.Sha256At.spec.entry m₂ a)
    (adm₁ : machine.admissible e₁ m₁ a) (adm₂ : machine.admissible e₂ m₂ a)
    (pub : machine.samePublic e₁ e₂)
    (_ : ∀ p, Lantern.Reference.Sha256At.spec.readable m₁ a p →
       ¬Lantern.Reference.Sha256At.spec.secret m₁ a p → m₁ p = m₂ p)
    (run₁ : ∃ trace : List Event, DWalk e₁.prog e₁.mkEvent 0 e₁.state f₁ trace ∧ pcs₁ = trace.map Event.pc)
    (run₂ : ∃ trace : List Event, DWalk e₂.prog e₂.mkEvent 0 e₂.state f₂ trace ∧ pcs₂ = trace.map Event.pc) :
    pcs₁ = pcs₂ := by
  obtain ⟨tr₁, w₁, rfl⟩ := run₁
  obtain ⟨tr₂, w₂, rfl⟩ := run₂
  exact congrArg (List.map Event.pc) (Lantern.Proofs.ARM64.lantern_sha256_at.publicEvents
    e₁ e₂ m₁ m₂ a entry₁ entry₂ adm₁ adm₂ pub w₁ w₂).1

end Lantern.ARM64.lantern_sha256_at
