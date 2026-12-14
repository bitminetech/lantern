import LanternReference.CommitteeCacheSize
import LanternProofs.RISCV64.SailDataHelpers
import LanternModels.RISCV64.lantern_committee_cache_sizeImage

namespace Lantern.RISCV64.lantern_committee_cache_size

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeCacheSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem (store64Mem)

set_option maxRecDepth 1000000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def rawBytes : Preset → ByteArray
  | .mainnet => Lantern.Models.RISCV64.lantern_committee_cache_size.bytes0
  | .minimal => Lantern.Models.RISCV64.lantern_committee_cache_size.bytes1

def byteCount : Preset → Nat
  | .mainnet => 46
  | .minimal => 44

def branchOffset : Preset → Nat
  | .mainnet => 26
  | .minimal => 24

def relocations : Preset → List Relocation
  | .mainnet => Lantern.Models.RISCV64.lantern_committee_cache_size.relocations0
  | .minimal => Lantern.Models.RISCV64.lantern_committee_cache_size.relocations1

def fetchSize : Preset → Nat
  | .mainnet => 48
  | .minimal => 44

def linkedByte (p : Preset) (i : Nat) : BitVec 8 :=
  if i = branchOffset p + 1 then 0xe7#8 else (rawBytes p)[i]!.toBitVec

def halfAt (p : Preset) (i : Nat) : BitVec 16 := linkedByte p (i + 1) ++ linkedByte p i

def wordAt (p : Preset) (i : Nat) : BitVec 32 :=
  linkedByte p (i + 3) ++ linkedByte p (i + 2) ++ linkedByte p (i + 1) ++ linkedByte p i

def CodeLoaded (base : Addr) (p : Preset) (m : Lantern.Reference.Memory) : Prop :=
  ∀ i < byteCount p, m (base + BitVec.ofNat 64 i) = linkedByte p i

def CodePlaced (base : Addr) (p : Preset) : Prop :=
  RAMWindow base (fetchSize p)

theorem byteCount_le_fetchSize (p : Preset) : byteCount p ≤ fetchSize p := by cases p <;> decide

theorem variant (p : Preset) (f : Fork) :
    ∃ v ∈ Lantern.Models.RISCV64.lantern_committee_cache_size.variants,
      v.preset = p ∧ v.fork = some f ∧ v.os = none ∧
      v.imageIdx = (if p = .mainnet then 0 else 1) := by
  cases p <;> cases f <;> decide

theorem branchRelocation (p : Preset) :
    (rawBytes p).size = byteCount p ∧
    relocations p = [⟨branchOffset p, if p = .mainnet then ".local+0x28" else ".local+0x26", "R_RISCV_BRANCH"⟩] ∧
    wordAt p (branchOffset p) = 0x0053e763#32 := by cases p <;> decide

abbrev iFrame : instruction := .Make_instruction_C (.C_ADDI (0x20#6, .Regidx 2#5))
abbrev iSave : instruction := .Make_instruction_C (.C_SDSP (2#6, .Regidx 1#5))
abbrev iLoad : instruction := .Make_instruction_L (.LOAD (0#12, .Regidx 10#5, .Regidx 5#5, false, 8))
abbrev iBaseMain : instruction := .Make_instruction_U (.UTYPE (0x130#20, .Regidx 6#5, .LUI))
abbrev iBaseMinimal : instruction := .Make_instruction_C (.C_LUI (5#6, .Regidx 6#5))
abbrev iBaseLow (imm : BitVec 12) : instruction :=
  .Make_instruction_I (.ITYPE (imm, .Regidx 6#5, .Regidx 6#5, .ADDI))
abbrev iNot : instruction := .Make_instruction_I (.ITYPE (0xfff#12, .Regidx 6#5, .Regidx 7#5, .XORI))
abbrev iLimit : instruction := .Make_instruction_S (.SHIFTIOP (5#6, .Regidx 7#5, .Regidx 7#5, .SRLI))
abbrev iOverflow : instruction := .Make_instruction_C (.C_LI (4#6, .Regidx 10#5))
abbrev iBranch : instruction := .Make_instruction_B (.BTYPE (14#13, .Regidx 5#5, .Regidx 7#5, .BLTU))
abbrev iScale : instruction := .Make_instruction_C (.C_SLLI (5#6, .Regidx 5#5))
abbrev iAdd : instruction := .Make_instruction_C (.C_ADD (.Regidx 5#5, .Regidx 6#5))
abbrev iStore : instruction := .Make_instruction_S (.STORE (0#12, .Regidx 5#5, .Regidx 11#5, 8))
abbrev iSuccess : instruction := .Make_instruction_C (.C_LI (0#6, .Regidx 10#5))
abbrev iRestore : instruction := .Make_instruction_C (.C_LDSP (2#6, .Regidx 1#5))
abbrev iUnframe : instruction := .Make_instruction_C (.C_ADDI16SP 2#6)
abbrev iReturn : instruction := .Make_instruction_C (.C_JR (.Regidx 1#5))

private theorem regidx_bne (a b : BitVec 5) :
    (regidx.Regidx a != regidx.Regidx b) = (a != b) := rfl

theorem decodeCompressed (m : SailMachine) (hb : BareMachine m) :
    (ext_decode_compressed 0x1101#16).run m = .ok iFrame m ∧
    (ext_decode_compressed 0xe806#16).run m = .ok iSave m ∧
    (ext_decode_compressed 0x6315#16).run m = .ok iBaseMinimal m ∧
    (ext_decode_compressed 0x4511#16).run m = .ok iOverflow m ∧
    (ext_decode_compressed 0x0296#16).run m = .ok iScale m ∧
    (ext_decode_compressed 0x929a#16).run m = .ok iAdd m ∧
    (ext_decode_compressed 0x4501#16).run m = .ok iSuccess m ∧
    (ext_decode_compressed 0x60c2#16).run m = .ok iRestore m ∧
    (ext_decode_compressed 0x6105#16).run m = .ok iUnframe m ∧
    (ext_decode_compressed 0x8082#16).run m = .ok iReturn m := by
  have hne : (regidx.Regidx 6#5 != sp) = true := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    unfold ext_decode_compressed encdec_compressed_backwards <;>
    simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, zreg, sp,
      LeanRV64D.Functions.xlen, LeanRV64D.zero_extend, Sail.BitVec.zeroExtend,
      BitVec.zeroExtend, regidx_bne, Sail.BitVec.extractLsb, BitVec.extractLsb, run_zca_ok m hb, hne]

theorem decodeBase (m : SailMachine) (hb : BareMachine m) :
    (ext_decode 0x00053283#32).run m = .ok iLoad m ∧
    (ext_decode 0x00130337#32).run m = .ok iBaseMain m ∧
    (ext_decode 0x27830313#32).run m = .ok (iBaseLow 0x278#12) m ∧
    (ext_decode 0xe7830313#32).run m = .ok (iBaseLow 0xe78#12) m ∧
    (ext_decode 0xfff34393#32).run m = .ok iNot m ∧
    (ext_decode 0x0053d393#32).run m = .ok iLimit m ∧
    (ext_decode 0x0053e763#32).run m = .ok iBranch m ∧
    (ext_decode 0x0055b023#32).run m = .ok iStore m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    unfold ext_decode encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, run_encdec_reg_ok, run_pause_ok,
      run_zicfilp_off m hb, Sail.BitVec.extractLsb, BitVec.extractLsb, ite_false, ite_true]
    rfl)

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_ADDI16SP imm) =>
      cpuPut (cpuAdvance s 2) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)
  | .Make_instruction_C (.C_SDSP (imm, .Regidx rs2)) =>
      { s with pc := (cpuAdvance s 2).pc,
               mem := store64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) (s.reg rs2) }
  | .Make_instruction_C (.C_LDSP (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (read64Mem s.mem (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64))
  | .Make_instruction_C (.C_LI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd (imm.signExtend 64)
  | .Make_instruction_C (.C_ADDI (imm, .Regidx rsd)) =>
      cpuPut (cpuAdvance s 2) rsd (s.reg rsd + imm.signExtend 64)
  | .Make_instruction_C (.C_JR (.Regidx rs1)) =>
      { s with pc := s.reg rs1 }
  | .Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8)) =>
      cpuPut (cpuAdvance s 4) rd (read64Mem s.mem (s.reg rs1 + imm.signExtend 64))
  | .Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8)) =>
      { s with pc := (cpuAdvance s 4).pc,
               mem := store64Mem s.mem (s.reg rs1 + imm.signExtend 64) (s.reg rs2) }
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 + imm.signExtend 64)
  | .Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 >>> shamt.toNat)
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU)) =>
      if (s.reg rs1).toNat < (s.reg rs2).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)) =>
      cpuPut (cpuAdvance s 4) rd ((imm +++ 0#12).signExtend 64)
  | .Make_instruction_C (.C_LUI (imm, .Regidx rd)) =>
      cpuPut (cpuAdvance s 2) rd ((imm.signExtend 20 +++ 0#12).signExtend 64)
  | .Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .XORI)) =>
      cpuPut (cpuAdvance s 4) rd (s.reg rs1 ^^^ imm.signExtend 64)
  | .Make_instruction_C (.C_SLLI (shamt, .Regidx r)) =>
      cpuPut (cpuAdvance s 2) r (s.reg r <<< shamt.toNat)
  | .Make_instruction_C (.C_ADD (.Regidx dst, .Regidx src)) =>
      cpuPut (cpuAdvance s 2) dst (s.reg dst + s.reg src)
  | _ => s


theorem pcEven {base : Addr} {p : Preset} {off : Nat}
    (hplaced : CodePlaced base p) (hbase : base.toNat % 4 = 0)
    (hoff : off < fetchSize p) (hev : off % 2 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  have hn : base.toNat + fetchSize p ≤ 2 ^ 64 := hplaced.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + off < 2 ^ 64 by omega)]
  omega

theorem rvc_fetch_pre {base : Addr} {p : Preset} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base p) (hbase : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ byteCount p) (hev : off % 2 = 0)
    {hw : BitVec 16} (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) :
    s.pc.toNat % 2 = 0 ∧ RAMWindow s.pc 2 ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = false → canReadSpan ramWindowPred s.pc 2 = true) ∧
    (is_aligned_vaddr (.Virtaddr s.pc) 4 = true → canReadSpan ramWindowPred s.pc 4 = true) ∧
    readValue s.mem s.pc 2 = hw ∧ isRVC hw = true := by
  have hle := byteCount_le_fetchSize p
  have hwin2 : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.offset (by omega)
  have hwin4 (hal : is_aligned_vaddr (.Virtaddr (base + BitVec.ofNat 64 off)) 4 = true) :
      RAMWindow (base + BitVec.ofNat 64 off) 4 := by
    apply hplaced.offset
    cases p
    · change off + 2 ≤ 46 at hfit
      change off + 4 ≤ 48
      omega
    · change off + 2 ≤ 44 at hfit
      change off + 4 ≤ 44
      have hf : base.toNat + 44 ≤ 2 ^ 64 := hplaced.noWrap
      have hnat : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
          Nat.mod_eq_of_lt (show base.toNat + off < 2^64 by omega)]
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt, beq_iff_eq, hnat] at hal
      have hm : (Int.ofNat (base.toNat + off)).tmod (Int.ofNat 4) = Int.ofNat ((base.toNat + off) % 4) :=
        (Int.ofNat_tmod _ _).symm
      change (Int.ofNat (base.toNat + off)).tmod (Int.ofNat 4) = 0 at hal
      rw [hm] at hal
      have hsum : (base.toNat + off) % 4 = 0 := Int.ofNat.inj hal
      have hopen : off + 2 ≤ 44 := hfit
      omega
  rw [hpc]
  refine ⟨pcEven hplaced hbase (by omega) hev, hwin2, hwin4, fun _ => canReadSpan_of_ramWindow _ _ hwin2,
    fun hal => canReadSpan_of_ramWindow _ _ (hwin4 hal), ?_, hrvc⟩
  rw [← hhw]
  exact Mem.readValue_code_2 s base (byteCount p) (linkedByte p) off (by omega) hload

theorem base_fetch_pre {base : Addr} {p : Preset} {s : CPU} {off : Nat}
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    {w : BitVec 32} (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false) :
    s.pc.toNat % 2 = 0 ∧
    RAMWindow s.pc 4 ∧
    canReadSpan ramWindowPred s.pc 4 = true ∧
    canReadSpan ramWindowPred s.pc 2 = true ∧
    canReadSpan ramWindowPred (s.pc + 2#64) 2 = true ∧
    readValue s.mem s.pc 4 = w ∧
    isRVC (readValue s.mem s.pc 2) = false := by
  have hle := byteCount_le_fetchSize p
  have hw4 : RAMWindow (base + BitVec.ofNat 64 off) 4 := hplaced.offset (k := off) (size := 4) (by omega)
  have hw2a : RAMWindow (base + BitVec.ofNat 64 off) 2 := hplaced.offset (k := off) (size := 2) (by omega)
  have hw2b : RAMWindow (base + BitVec.ofNat 64 off + 2#64) 2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hplaced.offset (k := off + 2) (size := 2) (by omega)
  have hr4 : readValue s.mem (base + BitVec.ofNat 64 off) 4 = wordAt p off :=
    Mem.readValue_code_4 s base (byteCount p) (linkedByte p) off (by omega) hload
  have hr2 : readValue s.mem (base + BitVec.ofNat 64 off) 2 = halfAt p off :=
    Mem.readValue_code_2 s base (byteCount p) (linkedByte p) off (by omega) hload
  rw [hpc]
  refine ⟨pcEven hplaced hbase8 (by omega) hoff2, hw4,
    canReadSpan_of_ramWindow _ 4 hw4, canReadSpan_of_ramWindow _ 2 hw2a,
    canReadSpan_of_ramWindow _ 2 hw2b, hr4.trans hw, ?_⟩
  rw [hr2]; exact hnr

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

private theorem retire_expanded_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst expanded : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s k).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexpand, hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem step_rvc_gpr {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true)
    (inst : instruction)
    (hdec : (ext_decode_compressed hw).run m = .ok inst m)
    (expanded : instruction) (dst : Reg) (val : Addr)
    (hexpand : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs expanded) (setNextPC m (cpuAdvance s 2).pc))
    (hexec : (executeSupported expanded).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 2) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  obtain ⟨m', hret, hb', hag'⟩ :=
    retire_gpr_expanded m s agree board 2 inst expanded dst val hexpand hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret,
    hb', hstep ▸ hag', retire_expanded_system agree hexpand hexec
      (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hret
      ((SystemRegistersAgree.setNextPC m (cpuAdvance s 2).pc).trans
        (SystemRegistersAgree.writeGpr _ dst val))⟩

theorem step_base_gpr {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0)
    (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off)
    (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (inst : instruction)
    (hdec : (ext_decode w).run m = .ok inst m)
    (dst : Reg) (val : Addr)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 4).pc) dst val))
    (hstep : cpuStep s inst = cpuPut (cpuAdvance s 4) dst val) :
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag'⟩ := retire_gpr m s agree board 4 inst dst val hexec
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret,
    hb', hstep ▸ hag', retire_system agree hexec
      (by rw [lookup_writeGpr_nextPC, lookup_setNextPC]) hret
      ((SystemRegistersAgree.setNextPC m (cpuAdvance s 4).pc).trans
        (SystemRegistersAgree.writeGpr _ dst val))⟩

private theorem ze9 (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by revert x; decide
private theorem imm_sdsp_eq (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm; decide
private theorem se10_12_64 (x : BitVec 10) : (x.signExtend 12).signExtend 64 = x.signExtend 64 := by
  revert x; decide
private theorem se6_12_64 (x : BitVec 6) : (x.signExtend 12).signExtend 64 = x.signExtend 64 := by
  revert x; decide
private theorem ze10_12_64 (x : BitVec 10) : (x.zeroExtend 12).signExtend 64 = (0#2 +++ x).zeroExtend 64 := by
  revert x; decide

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

theorem step_rvc_addi16sp {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI16SP imm)) m) :
    let inst := instruction.Make_instruction_C (.C_ADDI16SP imm)
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  let imm12 : BitVec 12 := (imm +++ 0#4).signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 2#5, .Regidx 2#5, .ADDI))
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, hsp, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) 2#5 (s.reg 2#5 + (imm +++ 0#4).signExtend 64)) := by
    simpa [exp, imm12, se10_12_64] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 2#5 2#5 .ADDI
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp 2#5 _ hexp hexec rfl

theorem step_rvc_li {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LI (imm, .Regidx rd))) m) :
    let inst := instruction.Make_instruction_C (.C_LI (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx 0#5, .Regidx rd, .ADDI))
  have hz : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, hz, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rd (imm.signExtend 64)) := by
    have he := exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 0#5 rd .ADDI
    simpa [exp, imm12, se6_12_64, CPU.reg] using he
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rd _ hexp hexec rfl

theorem step_rvc_addi {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rsd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))) m) :
    let inst := instruction.Make_instruction_C (.C_ADDI (imm, .Regidx rsd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  let imm12 : BitVec 12 := imm.signExtend 12
  let exp : instruction := .Make_instruction_I (.ITYPE (imm12, .Regidx rsd, .Regidx rsd, .ADDI))
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, imm12, executeSupported, executeScalar, sign_extend, Sail.BitVec.signExtend]; rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s 2).pc) rsd (s.reg rsd + imm.signExtend 64)) := by
    simpa [exp, imm12, se6_12_64] using exec_ITYPE (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _) imm12 rsd rsd .ADDI
  exact step_rvc_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 hw hhw hrvc inst hdec exp rsd _ hexp hexec rfl

private theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s bytes) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_expanded {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (bytes : Nat) (i : instruction) (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (hexpand : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8))))
        (setNextPC m (cpuAdvance s bytes).pc)) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s bytes).pc, mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s bytes).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem step_rvc_sdsp {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rs2 : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#3 +++ (imm +++ 0#3)), .Regidx rs2, .Regidx 2#5, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  obtain ⟨m', hret, hb', hag', hsys⟩ := retire_store_8_expanded m s agree board 2 inst rs2 2#5 (0#3 +++ (imm +++ 0#3))
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_, hsys⟩
  simpa only [cpuStep, himm] using hag'

theorem step_rvc_ldsp {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true) (imm : BitVec 6) (rd : Reg)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) m)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_C (.C_LDSP (imm, .Regidx rd))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#3 +++ (imm +++ 0#3)), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#3 +++ (imm +++ 0#3)).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨m', hret, hb', hag', hsys⟩ := retire_load_8_expanded m s agree board 2 inst 2#5 rd (0#3 +++ (imm +++ 0#3))
    hwin' (by simpa only [himm] using hal) (canReadSpan_of_ramWindow _ 8 hwin') hexp
  refine ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', ?_, hsys⟩
  simpa only [cpuStep, himm] using hag'

theorem step_rvc_jr_ra {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 2 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true)
    (hdec : (ext_decode_compressed hw).run m = .ok (.Make_instruction_C (.C_JR (.Regidx 1#5))) m)
    (ht2 : (s.reg 1#5).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_C (.C_JR (.Regidx 1#5))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win2, win4, map2, map4, hread, hr⟩ :=
    rvc_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hhw hrvc
  let exp : instruction := .Make_instruction_J (.JALR (0#12, .Regidx 1#5, .Regidx 0#5))
  have hz : zreg = .Regidx 0#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs exp) (setNextPC m (cpuAdvance s 2).pc) := by
    simp only [inst, exp, executeSupported, executeScalar, hz]; rfl
  have hw0 : writeGpr (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) 0#5 (cpuAdvance s 2).pc =
      setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5) := rfl
  have hexec : (executeSupported exp).run (setNextPC m (cpuAdvance s 2).pc) =
      .ok (.Retire_Success ()) (setNextPC (setNextPC m (cpuAdvance s 2).pc) (s.reg 1#5)) := by
    have h := run_JALR_zero (setNextPC m (cpuAdvance s 2).pc) s (agree.regs.next _)
      (board.of_system (SystemRegistersAgree.setNextPC m _)) 1#5 0#5 (cpuAdvance s 2).pc
      (lookup_setNextPC m _) ht2
    simpa only [exp, hw0] using h
  obtain ⟨m', hret, hb', hag'⟩ := retire_jump_expanded m s agree board 2 inst exp (s.reg 1#5) hexp hexec
  exact ⟨m', stepScalar_rvc m m' s agree board hmod2 win2 win4 map2 map4 hw hread hr inst hdec hret, hb', hag',
    retire_expanded_system agree hexp hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))⟩

private theorem retire_load_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base dst : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0)
    (allowed : canReadSpan canRead (s.reg base + imm.signExtend 64) 8 = true) :
    let a := s.reg base + imm.signExtend 64
    let v := read64Mem s.mem a
    ∃ m', (retireScalar 4 (.Make_instruction_L (.LOAD (imm, .Regidx base, .Regidx dst, false, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧ StateAgrees canRead m' (cpuPut (cpuAdvance s 4) dst v) ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  have hexec := execute_LOAD8_RAM next s base dst imm boardNext regsNext ramNext win aligned allowed
  let written := writeGpr next dst v
  let m' := setPC written pc
  have hcpu : { cpuPut s dst v with pc := pc } = cpuPut (cpuAdvance s 4) dst v := by
    unfold cpuPut writeRegCpu cpuAdvance; split <;> rfl
  have hsys := ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)
  refine ⟨m', ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexec, run_bind, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · rw [← hcpu]; exact (RegistersAgree.put (agree.regs.next pc) dst v).setPC pc
  · rw [cpuPut_mem, cpuAdvance_mem]
    exact agree.ram.of_mem_eq (by dsimp only [m', written, next]; simp [setPC, writeGpr]; split <;> rfl)

private theorem retire_store_8_direct {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (src base : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 8)
    (aligned : (s.reg base + imm.signExtend 64).toNat % 8 = 0) :
    let a := s.reg base + imm.signExtend 64
    let v := s.reg src
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 8)))).run m = .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := store64Mem s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s src base imm boardNext regsNext ramNext win aligned
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, board.of_system hsys, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

theorem step_base_load8 {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_L (.LOAD (imm, .Regidx rs1, .Regidx rd, false, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag', hsys⟩ :=
    retire_load_8_direct m s agree board rs1 rd imm hwin hal (canReadSpan_of_ramWindow _ 8 hwin)
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', hag', hsys⟩

theorem step_base_store8 {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (imm : BitVec 12) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))) m)
    (hwin : RAMWindow (s.reg rs1 + imm.signExtend 64) 8)
    (hal : (s.reg rs1 + imm.signExtend 64).toNat % 8 = 0) :
    let inst := instruction.Make_instruction_S (.STORE (imm, .Regidx rs2, .Regidx rs1, 8))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  obtain ⟨m', hret, hb', hag', hsys⟩ := retire_store_8_direct m s agree board rs2 rs1 imm hwin hal
  exact ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', hag', hsys⟩

theorem step_base_addi {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (imm : BitVec 12) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))) m) :
    let inst := instruction.Make_instruction_I (.ITYPE (imm, .Regidx rs1, .Regidx rd, .ADDI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_ITYPE (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) imm rs1 rd .ADDI) rfl

theorem step_base_srli {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (shamt : BitVec 6) (rs1 rd : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))) m) :
    let inst := instruction.Make_instruction_S (.SHIFTIOP (shamt, .Regidx rs1, .Regidx rd, .SRLI))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' :=
  step_base_gpr board agree hplaced hbase8 hload off hpc hfit hoff2 w hw hnr _ hdec rd _
    (exec_SHIFTIOP (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _) shamt rs1 rd .SRLI) rfl

theorem step_base_bltu {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (hplaced : CodePlaced base p) (hbase8 : base.toNat % 4 = 0) (hload : CodeLoaded base p s.mem)
    (off : Nat) (hpc : s.pc = base + BitVec.ofNat 64 off) (hfit : off + 4 ≤ byteCount p) (hoff2 : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (hnr : isRVC (halfAt p off) = false)
    (imm : BitVec 13) (rs2 rs1 : Reg)
    (hdec : (ext_decode w).run m = .ok (.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))) m)
    (ht2 : (s.pc + imm.signExtend 64).toNat % 2 = 0) :
    let inst := instruction.Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BLTU))
    ∃ m', stepScalar.run m = .ok (some inst) m' ∧ ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s inst) ∧ SystemRegistersAgree m m' := by
  intro inst
  obtain ⟨hmod2, win4, map4, map2a, map2b, hread, hnr'⟩ :=
    base_fetch_pre hplaced hbase8 hload hpc hfit hoff2 hw hnr
  have hexec := exec_BLTU (setNextPC m (cpuAdvance s 4).pc) s (agree.regs.next _)
    (board.of_system (SystemRegistersAgree.setNextPC m _)).bare imm rs2 rs1 (access0_of_mod2 ht2)
  obtain ⟨m', hret, hb', hag'⟩ := retire_branch m s agree board 4 inst
    (decide ((s.reg rs1).toNat < (s.reg rs2).toNat)) (s.pc + imm.signExtend 64)
    (by by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat <;> simp [hlt] at hexec ⊢ <;> exact hexec)
  have hsys : SystemRegistersAgree m m' := by
    by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
    · simp only [hlt, ite_true] at hexec
      exact retire_system agree hexec (lookup_setNextPC _ _) hret
        ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))
    · simp only [hlt, ite_false] at hexec
      exact retire_system agree hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  refine ⟨m', stepScalar_base m m' s agree board hmod2 win4 (fun _ => map4) (fun _ => map2a) (fun _ => map2b) w hread hnr' inst hdec hret, hb', ?_, hsys⟩
  by_cases hlt : (s.reg rs1).toNat < (s.reg rs2).toNat
  · dsimp only [inst, cpuStep]
    simp [hlt] at hag' ⊢
    exact hag'
  · dsimp only [inst, cpuStep, cpuAdvance]
    simp [hlt] at hag' ⊢
    exact hag'

theorem exec_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem step_lui {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    (off : Nat) (pc : s.pc = base + addr off) (fit : off + 4 ≤ byteCount p) (even : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (nr : isRVC (halfAt p off) = false)
    (hd : (ext_decode w).run m = .ok iBaseMain m) :
    ∃ m', stepScalar.run m = .ok (some iBaseMain) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iBaseMain) ∧ SystemRegistersAgree m m' :=
  step_base_gpr board agree placed aligned loaded off pc fit even w hw nr iBaseMain hd 6#5 _
    (exec_LUI _ _ _) rfl

theorem step_xori {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    (off : Nat) (pc : s.pc = base + addr off) (fit : off + 4 ≤ byteCount p) (even : off % 2 = 0)
    (w : BitVec 32) (hw : wordAt p off = w) (nr : isRVC (halfAt p off) = false)
    (hd : (ext_decode w).run m = .ok iNot m) :
    ∃ m', stepScalar.run m = .ok (some iNot) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iNot) ∧ SystemRegistersAgree m m' :=
  step_base_gpr board agree placed aligned loaded off pc fit even w hw nr iNot hd 7#5 _
    (exec_ITYPE _ s (agree.regs.next _) 0xfff#12 6#5 7#5 .XORI) rfl

theorem step_clui {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    (off : Nat) (pc : s.pc = base + addr off) (fit : off + 2 ≤ byteCount p) (even : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true)
    (hd : (ext_decode_compressed hw).run m = .ok iBaseMinimal m) :
    ∃ m', stepScalar.run m = .ok (some iBaseMinimal) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iBaseMinimal) ∧ SystemRegistersAgree m m' :=
  step_rvc_gpr board agree placed aligned loaded off pc fit even hw hhw hrvc iBaseMinimal hd
    (.Make_instruction_U (.UTYPE ((5#6).signExtend 20, .Regidx 6#5, .LUI))) 6#5 _
    rfl (exec_LUI _ _ _) rfl

theorem step_cslli {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    (off : Nat) (pc : s.pc = base + addr off) (fit : off + 2 ≤ byteCount p) (even : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true)
    (hd : (ext_decode_compressed hw).run m = .ok iScale m) :
    ∃ m', stepScalar.run m = .ok (some iScale) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iScale) ∧ SystemRegistersAgree m m' :=
  step_rvc_gpr board agree placed aligned loaded off pc fit even hw hhw hrvc iScale hd
    (.Make_instruction_S (.SHIFTIOP (5#6, .Regidx 5#5, .Regidx 5#5, .SLLI))) 5#5 _
    rfl (exec_SHIFTIOP _ s (agree.regs.next _) 5#6 5#5 5#5 .SLLI) rfl

theorem step_cadd {base : Addr} {p : Preset} {m : SailMachine} {s : CPU}
    (board : ScalarBoard m) (agree : StateAgrees ramWindowPred m s)
    (placed : CodePlaced base p) (aligned : base.toNat % 4 = 0) (loaded : CodeLoaded base p s.mem)
    (off : Nat) (pc : s.pc = base + addr off) (fit : off + 2 ≤ byteCount p) (even : off % 2 = 0)
    (hw : BitVec 16) (hhw : halfAt p off = hw) (hrvc : isRVC hw = true)
    (hd : (ext_decode_compressed hw).run m = .ok iAdd m) :
    ∃ m', stepScalar.run m = .ok (some iAdd) m' ∧
      ScalarBoard m' ∧ StateAgrees ramWindowPred m' (cpuStep s iAdd) ∧ SystemRegistersAgree m m' :=
  step_rvc_gpr board agree placed aligned loaded off pc fit even hw hhw hrvc iAdd hd
    (.Make_instruction_R (.RTYPE (.Regidx 6#5, .Regidx 5#5, .Regidx 5#5, .ADD))) 5#5 _
    rfl (exec_RTYPE _ s (agree.regs.next _) 6#5 5#5 5#5 .ADD) rfl

end Lantern.RISCV64.lantern_committee_cache_size
