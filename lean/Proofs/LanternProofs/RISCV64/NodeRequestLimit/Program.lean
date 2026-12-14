import LanternModels.RISCV64.lantern_node_max_columnsImage
import LanternModels.RISCV64.lantern_node_max_payloadsImage
import LanternReference.NodeRequestLimit
import LanternProofs.RISCV64.lantern_store_size.Retire
import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Retire

noncomputable section
namespace Lantern.Proofs.RISCV64.NodeRequestLimit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeRequestLimit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_initialize_beacon_state_from_eth1_size (cMove)

abbrev publish : instruction := .Make_instruction_C (.C_SD (0, ⟨3⟩, ⟨2⟩))
abbrev capIns : Kind → instruction
  | .columns => .Make_instruction_U (.UTYPE (4, .Regidx 10, .LUI))
  | .payloads => addi 10 0 128

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_B (.BTYPE (imm, .Regidx rs2, .Regidx rs1, .BGEU)) =>
      if (s.reg rs2).toNat ≤ (s.reg rs1).toNat then { s with pc := s.pc + imm.signExtend 64 }
      else cpuAdvance s 4
  | .Make_instruction_C (.C_MV _) | .Make_instruction_U (.UTYPE (_, _, .LUI)) =>
      lantern_initialize_beacon_state_from_eth1_size.cpuStep s i
  | .Make_instruction_C (.C_SD (off, base, src)) =>
    { cpuAdvance s 2 with mem := store64Mem s.mem (s.reg (creg2reg_idx base).1 + (off +++ 0#3).zeroExtend 64) (s.reg (creg2reg_idx src).1) }
  | _ => lantern_store_size.cpuStep s i

def accesses (s : CPU) (i : instruction) : List DataAccess :=
  match i with
  | .Make_instruction_C (.C_SD (off, base, _)) =>
    [⟨true, s.reg (creg2reg_idx base).1 + (off +++ 0#3).zeroExtend 64, 8⟩]
  | _ => lantern_store_size.accesses s i

abbrev SailWalk := GenericSailWalk isRetIns accesses cpuStep

def rawImage : Kind → ByteArray
  | .columns => lantern_node_max_columns.bytes0
  | .payloads => lantern_node_max_payloads.bytes0

def relocs : Kind → List Relocation
  | .columns => lantern_node_max_columns.relocations0
  | .payloads => lantern_node_max_payloads.relocations0

theorem bodySize (k : Kind) : (rawImage k).size = 28 := by cases k <;> decide

theorem relocationTargets (k : Kind) :
    relocs k = [⟨16, ".local+0x16", "R_RISCV_BRANCH"⟩] := by cases k <;> decide

/-- BGEU skips one compressed move. The six-byte delta sets bits 9 and 8. -/
def linkedByte (k : Kind) (i : Nat) : BitVec 8 :=
  let raw := if h : i < (rawImage k).size then (rawImage k)[i].toBitVec else 0
  if i = 17 then raw ||| 3 else raw

abbrev half (k : Kind) (offset : Nat) := halfAt (linkedByte k) offset
abbrev word (k : Kind) (offset : Nat) := wordAt (linkedByte k) offset

abbrev Dec16 (k : Kind) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode_compressed (half k o)).run m = .ok i m

abbrev Dec32 (k : Kind) (m : SailMachine) (o : Nat) (i : instruction) :=
  (ext_decode (word k o)).run m = .ok i m

def BytesLoaded (k : Kind) (b : Addr) (m : Lantern.Reference.Memory) : Prop :=
  ∀ j < 28, m (b + addr j) = linkedByte k j

structure Placed (k : Kind) (canRead : Addr → Nat → Bool) (b : Addr) (m : Lantern.Reference.Memory) : Prop where
  window : RAMWindow b 28
  aligned : b.toNat % 4 = 0
  loaded : BytesLoaded k b m
  mapped : ∀ q, Within b.toNat 28 q → canRead q 1 = true

structure Image (k : Kind) (e : Env) : Prop where
  size : e.textBytes = 28
  entryOffset : e.entryOffset = 0
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  board : e.board = ScalarBoard e.sail
  placed : e.placed = Placed k e.canRead e.base e.cpu.mem
  imageRead : e.imageRead = (∀ q, Within e.base.toNat 28 q → e.canRead q 1 = true)
  readableRAM : ∀ q, e.canRead q 1 = true → RAMWindow q 1
  execRun : e.execRun = SailWalk e.canRead

def admitted (k : Kind) (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Prop :=
  Image k e ∧ Admissible (argsList a) 0 ((spec k).readable m a) ((spec k).writable m a) e m ∧
  RAMWindow (addr a.view) 8 ∧ RAMWindow (addr a.out) 8

def machine (k : Kind) : Lantern.Contract.Machine Args where
  Env := Env
  Final := Final
  admissible := admitted k
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ SystemRegistersAgree e.sail f.sail
  samePublic := SamePublic

abbrev stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 9

theorem loaded_read2 {k : Kind} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 2 ≤ 28) :
    readValue m (base + addr off) 2 = half k off := by
  simp only [readValue, halfAt]
  rw [BitVec.add_assoc, ← show addr 1 = 1#64 by rfl, ← BitVec.ofNat_add, h _ (by omega), h _ (by omega)]

theorem loaded_read4 {k : Kind} {m : Lantern.Reference.Memory} {base : Addr}
    (h : BytesLoaded k base m) {off : Nat} (ho : off + 4 ≤ 28) :
    readValue m (base + addr off) 4 = word k off := by
  simp only [readValue_four, read32Mem, wordAt]
  have eq (j : Nat) : base + addr off + addr j = base + addr (off + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [eq 1, eq 2, eq 3, h _ (by omega), h _ (by omega), h _ (by omega), h _ (by omega)]

variable {canRead : Addr → Nat → Bool}

theorem pcNat {k : Kind} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off : Nat} (ho : off < 28) :
    (base + addr off).toNat = base.toNat + off := by
  have hno := h.window.noWrap
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]

theorem fetchSpan {k : Kind} {base : Addr} {m : Lantern.Reference.Memory}
    (h : Placed k canRead base m) {off n : Nat} (hn : off + n ≤ 28) :
    canReadSpan canRead (base + addr off) n = true := by
  apply bytePermissions
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.mapped _ (by unfold Within; rw [pcNat h (by omega)]; omega)

theorem step16 {k : Kind} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 2 ≤ 28)
    (hpc : s.pc = base + addr off)
    (hroom : off + 4 ≤ 28 ∨ off % 4 = 2)
    (i : instruction) (wide : isRVC (half k off) = true) (decode : Dec16 k m off i)
    (retire : (retireScalar 2 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hb := hpl.aligned
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset hr
  have win4 : is_aligned_vaddr (.Virtaddr s.pc) 4 = true → RAMWindow s.pc 4 := by
    intro ha
    apply (hpc ▸ hpl.window.offset ?_)
    rcases hroom with h | h
    · exact h
    · have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
      simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at ha
      rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod,
        beq_iff_eq] at ha
      exact (hn (by exact_mod_cast ha)).elim
  exact stepScalar_rvc m m' s agree b hpc2 win2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun align => hpc ▸ fetchSpan hpl (by
      rcases hroom with h | h
      · exact h
      · have hw := win4 align
        have hn : s.pc.toNat % 4 ≠ 0 := by rw [hpcNat]; omega
        simp only [is_aligned_vaddr, Sail.BitVec.toNatInt] at align
        rw [Int.ofNat_eq_natCast, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_emod, beq_iff_eq] at align
        exact (hn (by exact_mod_cast align)).elim))
    _ (hpc ▸ loaded_read2 hpl.loaded hr) wide i decode retire

theorem step32 {k : Kind} {base : Addr} {s : CPU} {m m' : SailMachine}
    (agree : StateAgrees canRead m s) (b : ScalarBoard m)
    (hpl : Placed k canRead base s.mem) (off : Nat) (he : off % 2 = 0) (hr : off + 4 ≤ 28)
    (hpc : s.pc = base + addr off)
    (i : instruction) (wide : isRVC (half k off) = false) (decode : Dec32 k m off i)
    (retire : (retireScalar 4 i).run m = .ok true m') :
    stepScalar.run m = .ok (some i) m' := by
  have hb := hpl.aligned
  have hpcNat : s.pc.toNat = base.toNat + off := hpc ▸ pcNat hpl (by omega)
  have hpc2 : s.pc.toNat % 2 = 0 := by rw [hpcNat]; omega
  have win4 : RAMWindow s.pc 4 := hpc ▸ hpl.window.offset hr
  have win2 : RAMWindow s.pc 2 := hpc ▸ hpl.window.offset (by omega)
  have winHi : RAMWindow (s.pc + 2#64) 2 := by
    rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]
    exact hpl.window.offset (k := off + 2) (by omega)
  have hwide : isRVC (readValue s.mem s.pc 2) = false := by
    rw [hpc, loaded_read2 hpl.loaded (by omega), wide]
  exact stepScalar_base m m' s agree b hpc2 win4
    (fun _ => hpc ▸ fetchSpan hpl hr) (fun _ => hpc ▸ fetchSpan hpl (by omega))
    (fun _ => by rw [hpc, BitVec.add_assoc, ← show addr 2 = 2#64 by rfl, ← BitVec.ofNat_add]; exact fetchSpan hpl (by omega))
    _ (hpc ▸ loaded_read4 hpl.loaded hr) hwide i decode retire

theorem decode0 (k : Kind) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 0 (loadRoom 0) := by
  have h : word k 0 = 0x53283#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode4 (k : Kind) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 4 (capIns k) := by
  cases k
  · have h : word .payloads 4 = 0x8000513#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

  · have h : word .columns 4 = 0x4537#32 := by decide
    rw [Dec32, h]
    change (encdec_backwards _).run m = _
    unfold encdec_backwards
    simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
      run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
      Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
      encdec_iop_backwards] <;> rfl

theorem decode8 (k : Kind) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 8 (addi 5 5 0xfa8) := by
  have h : word k 8 = 0xfa828293#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode12 (k : Kind) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 12 (shift 5 5 3 .SRLI) := by
  have h : word k 12 = 0x32d293#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode16 (k : Kind) (m : SailMachine) (b : ScalarBoard m) :
    Dec32 k m 16 (br 5 10 6 .BGEU) := by
  have h : word k 16 = 0xa2f363#32 := by cases k <;> decide
  rw [Dec32, h]
  change (encdec_backwards _).run m = _
  unfold encdec_backwards
  simp (config := {decide := true}) [run_map, run_andM, run_orM, run_encdec_reg_ok,
    run_pause_ok, run_zicfilp_off m b.bare, bne_regidx, zreg,
    Functions.xlen, Sail.BitVec.extractLsb, BitVec.extractLsb, encdec_bop_backwards,
    encdec_iop_backwards] <;> rfl

theorem decode20 (k : Kind) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 20 (cMove 10 5) := by
  have h : half k 20 = 0x8516#16 := by cases k <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decode22 (k : Kind) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 22 publish := by
  have h : half k 22 = 0xe188#16 := by cases k <;> decide
  rw [Dec16, h]
  unfold ext_decode_compressed encdec_compressed_backwards
  simp (config := {decide := true}) [run_andM, run_encdec_reg_ok, bne_regidx, zreg,
    zero_extend, Sail.BitVec.zeroExtend, Functions.xlen, Sail.BitVec.extractLsb,
    BitVec.extractLsb, encdec_creg_backwards, run_zca_ok m b.bare] <;> rfl

theorem decodeStatus (k : Kind) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 24 (cStatus 0) := by
  have eq : half k 24 = lantern_store_size.half .mainnet 64 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode64 .mainnet m b

theorem decodeRet (k : Kind) (m : SailMachine) (b : ScalarBoard m) : Dec16 k m 26 returnInst := by
  have eq : half k 26 = lantern_store_size.half .mainnet 66 := by cases k <;> decide
  rw [Dec16, eq]
  exact lantern_store_size.decode66 .mainnet m b

abbrev Agrees := StateAgrees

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

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧ Agrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, cpuAdvance, cond, hc]

theorem expandPublish (m : SailMachine) :
    (executeSupported publish).run m =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE (0, .Regidx 10, .Regidx 11, 8)))) m := rfl

theorem retirePublish {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (win : RAMWindow (s.reg 11) 8) (aligned : (s.reg 11).toNat % 8 = 0) :
    Retired canRead m s 2 publish := by
  have hx : s.reg 11 + (0#12).signExtend 64 = s.reg 11 := BitVec.add_zero _
  let pc := (cpuAdvance s 2).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨written, hexec, hregs, hram'⟩ :=
    execute_STORE8_RAM next s 10 11 0 boardNext regsNext ramNext (hx.symm ▸ win) (hx.symm ▸ aligned)
  have hsys : SystemRegistersAgree m (setPC written pc) := by
    apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    exact (SystemRegistersAgree.setPC written pc r hr).trans (congrArg (fun regs => regs.get? r) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [expandPublish, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s 2).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl


theorem retireCap (k : Kind) (m : SailMachine) (s : CPU)
    (h : Agrees canRead m s) (b : ScalarBoard m) : Retired canRead m s 4 (capIns k) := by
  cases k
  · exact lantern_store_size.retireAddi m s h b 10 0 128
  · exact lantern_initialize_beacon_state_from_eth1_size.retireLui m s h b 4 10

theorem capStep (k : Kind) (s : CPU) :
    cpuStep s (capIns k) = cpuPut (cpuAdvance s 4) 10 (addr (limit k)) := by
  cases k <;> rfl

end Lantern.Proofs.RISCV64.NodeRequestLimit
