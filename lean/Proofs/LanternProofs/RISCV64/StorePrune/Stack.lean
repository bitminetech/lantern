import LanternProofs.RISCV64.StorePrune.Frame
import LanternProofs.RISCV64.lantern_can_builder_cover_bid.System
import LanternProofs.GetCommitteeCountPerSlot.Draft
import LanternProofs.GetCommitteeCountPerSlot.Space

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}

open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)

theorem stackFit (ha : Admitted e m a) (_lo : frame e ≤ p) (hi : p+n ≤ frame e+96) : Fits p n := by
  have := frameFit ha
  unfold Fits at *;omega

theorem stacked (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → stack e.env z := by
  intro z hz
  apply inFrame ha
  unfold Within at *;omega

theorem frameSafe (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → ¬image e.env z :=
  fun z hz => (ha.entry.stackApart z (stacked ha lo hi z hz)).1

theorem framePerm (ha : Admitted e m a) (lo : frame e ≤ p) (hi : p+n ≤ frame e+96) :
    ∀ z, Within p n z → ramWindowPred z 1 = true :=
  fun z hz => (ha.entry.stackPerm _ (stacked ha lo hi z hz)).1

theorem subByte {base : Addr} (ft : Fits base.toNat n)
    (inc : ∀ p, Within base.toNat n p → image e.env p) (lt : i < n) :
    image e.env (base+addr i) := by
  apply inc
  unfold Within
  unfold Fits at ft
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem storeCode {b : Lantern.Reference.Memory} {k : Nat} (_ha : Admitted e m a)
    (h : Ready e i u s) (w : Stored s.mem b p n k)
    (safe : ∀ q, Within p n q → ¬image e.env q) :
    Placed e.pr ramWindowPred (start e) b := by
  refine {h.code with loaded := fun j hj => ?_}
  have im : image e.env (start e + addr j) :=
    subByte (e := e) (base := start e) (n := 452) h.code.window.noWrap (fun _ hp => hp) hj
  exact (w.away _ (fun hw => safe _ hw im)).trans (h.code.loaded j hj)

abbrev slot (e : Setup) (j : Nat) := frame e+0+8*j

def savedWord (e : Setup) : Nat → BitVec 64
  | 0 => e.cpu.reg 1
  | 1 => e.cpu.reg 9
  | 2 => e.cpu.reg 18
  | 3 => e.cpu.reg 19
  | 4 => e.cpu.reg 20
  | 5 => e.cpu.reg 21
  | 6 => e.cpu.reg 22
  | 7 => e.cpu.reg 23
  | 8 => e.cpu.reg 24
  | 9 => e.cpu.reg 25
  | 10 => e.cpu.reg 26
  | _ => 0

structure Snapshot (e : Setup) (m b : Lantern.Reference.Memory) (lo hi : Nat) : Prop where
  before : Before (stack e.env) m b
  word : ∀ j, lo ≤ j → j < hi → u64At b (slot e j) = (savedWord e j).toNat

variable {b₀ b₁ : Lantern.Reference.Memory} {lo hi : Nat}

theorem slotFit (ha : Admitted e m a) (lt : j < 11) : Fits (slot e j) 8 :=
  stackFit ha (by unfold slot;omega) (by unfold slot;omega)

theorem Snapshot.keep (ha : Admitted e m a) (snap : Snapshot e m b₀ lo hi)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (_lt : i < 11)
    (hj : lo ≤ j) (hj' : j < hi) (ne : i ≠ j) (bound : hi ≤ 11) :
    u64At b₁ (slot e j) = (savedWord e j).toNat := by
  have keep := w.kept (slotFit ha (j := j) (by omega)) (by unfold Apart slot;omega)
  exact (sameRead keep).trans (snap.word j hj hj')

theorem Snapshot.add (ha : Admitted e m a) (snap : Snapshot e m b₀ 0 i)
    (w : Stored b₀ b₁ (slot e i) 8 (savedWord e i).toNat) (lt : i < 11) :
    Snapshot e m b₁ 0 (i+1) := by
  refine ⟨w.before snap.before (stacked ha (by unfold slot;omega) (by unfold slot;omega)),?_⟩
  intro j hj hj'
  by_cases same : i = j
  · subst j;exact w.value
  exact snap.keep ha w lt (by omega) (by omega) same (by omega)

def Secured (e : Setup) (s : CPU) :=
  ∀ j, j < 11 → u64At s.mem (slot e j) = (savedWord e j).toNat

theorem returnTop (ha : Admitted e m a) :
    e.cpu.reg 2 = addr (frame e+96) := by
  have sz := limits ha
  rw [show frame e+96 = (e.cpu.reg 2).toNat by unfold frame top at *;omega,addr,BitVec.ofNat_toNat];rfl


abbrev i0 : instruction := .Make_instruction_C (.C_ADDI16SP 58)
abbrev releaseSP : instruction := .Make_instruction_C (.C_ADDI16SP 6)

theorem retire_load_8_expanded {canRead : Addr → Nat → Bool}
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
  refine ⟨m', ?_, ?_, ⟨?_, ?_⟩, ((SystemRegistersAgree.setNextPC m pc).trans
    (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc)⟩
  · simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    dsimp only [next, pc] at hexec
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [m', written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [lookup_writeGpr_nextPC, lookup_setNextPC])]
  · exact board.of_system (((SystemRegistersAgree.setNextPC m pc).trans
      (SystemRegistersAgree.writeGpr next dst v)).trans (SystemRegistersAgree.setPC written pc))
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
    intro g hg
    exact (SystemRegistersAgree.setPC written pc g hg).trans (congrArg (fun regs => regs.get? g) hregs)
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩,hsys⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexpand, run_bind, hexec, run_pure]
    dsimp only [pc]
    rw [run_tick_pc _ (cpuAdvance s bytes).pc (by rw [hregs]; exact lookup_setNextPC m _)]
  · exact (boardNext.of_regs_eq hregs).of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).pc,
      ((RegistersAgree.of_regs_eq regsNext hregs).setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

private theorem imm_sdsp_eq (imm : BitVec 6) :
    ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := by
  revert imm; decide

private theorem ze9 (x : BitVec 9) : (zero_extend x : BitVec 12) = 0#3 +++ x := by revert x; decide

theorem retire_sdsp (h : Ready e i u s) (imm : BitVec 6) (rs2 : Reg)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    Retired u s 2 (.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))) := by
  let inst := instruction.Make_instruction_C (.C_SDSP (imm, .Regidx rs2))
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC u (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_S (.STORE ((0#3 +++ (imm +++ 0#3)), .Regidx rs2, .Regidx 2#5, 8))))
        (setNextPC u (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  obtain ⟨u', hret, hb', hag', hs⟩ := retire_store_8_expanded u s h.agree h.board 2 inst rs2 2#5 (0#3 +++ (imm +++ 0#3))
    (by simpa only [himm] using hwin) (by simpa only [himm] using hal) hexp
  refine ⟨u',hret,hb',?_,hs⟩
  rw [himm] at hag'
  exact hag'


theorem retire_ldsp (h : Ready e i u s) (imm : BitVec 6) (rd : Reg)
    (perm : canReadSpan ramWindowPred (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8 = true)
    (hwin : RAMWindow (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64) 8)
    (hal : (s.reg 2#5 + (imm +++ 0#3).zeroExtend 64).toNat % 8 = 0) :
    Retired u s 2 (.Make_instruction_C (.C_LDSP (imm, .Regidx rd))) := by
  let inst := instruction.Make_instruction_C (.C_LDSP (imm, .Regidx rd))
  have himm : ((0#3 : BitVec 3) +++ (imm +++ 0#3)).signExtend 64 = (imm +++ 0#3).zeroExtend 64 := imm_sdsp_eq imm
  have hsp : sp = .Regidx 2#5 := congrArg regidx.Regidx (by decide)
  have hexp : (executeSupported inst).run (setNextPC u (cpuAdvance s 2).pc) =
      .ok (.ExecuteAs (.Make_instruction_L (.LOAD ((0#3 +++ (imm +++ 0#3)), .Regidx 2#5, .Regidx rd, false, 8))))
        (setNextPC u (cpuAdvance s 2).pc) := by
    simp only [inst, executeSupported, executeScalar, hsp, ze9]; rfl
  have hwin' : RAMWindow (s.reg 2#5 + (0#3 +++ (imm +++ 0#3)).signExtend 64) 8 := by
    simpa only [himm] using hwin
  obtain ⟨u', hret, hb', hag', hs⟩ := retire_load_8_expanded u s h.agree h.board 2 inst 2#5 rd (0#3 +++ (imm +++ 0#3))
    hwin' (by simpa only [himm] using hal) (by rw [himm];exact perm) hexp
  refine ⟨u',hret,hb',?_,hs⟩
  rw [himm] at hag'
  exact hag'


theorem retire0 (h : Ready e i u s) : Retired u s 2 i0 := by
  refine lantern_can_builder_cover_bid.retireExpandedGpr u s h.agree h.board 2 i0
    (addi 2 2 4000) 2 (s.reg 2 + (4000#12).signExtend 64) ?_ ?_
  · dsimp [i0,executeSupported,executeScalar,sp];rfl
  · exact exec_ITYPE _ s (h.agree.regs.next _) 4000 2 2 .ADDI

theorem retireRelease (h : Ready e i u s) : Retired u s 2 releaseSP := by
  refine lantern_can_builder_cover_bid.retireExpandedGpr u s h.agree h.board 2 releaseSP
    (addi 2 2 96) 2 (s.reg 2 + (96#12).signExtend 64) ?_ ?_
  · dsimp [releaseSP,executeSupported,executeScalar,sp];rfl
  · exact exec_ITYPE _ s (h.agree.regs.next _) 96 2 2 .ADDI

end Lantern.Proofs.RISCV64.StorePrune
