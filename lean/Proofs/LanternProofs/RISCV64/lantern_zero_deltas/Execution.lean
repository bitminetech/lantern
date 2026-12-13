import LanternProofs.RISCV64.lantern_zero_deltas.Decode
import LanternProofs.RISCV64.lantern_committee_cache_size.Execution
import LanternReference.ZeroDeltas

namespace Lantern.Proofs.RISCV64.lantern_zero_deltas

open LeanRV64D LeanRV64D.Functions
open Lantern.Reference Lantern.Reference.ZeroDeltas Lantern.Models.RISCV64
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

abbrev stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  if expectedStatus m a = Status.OK then 40 * count m a + 30 else 16

abbrev compressedReg (r : BitVec 3) : BitVec 5 := 1#2 ++ r

def cpuStep (s : CPU) : instruction → CPU
  | .Make_instruction_C (.C_LDSP (i, .Regidx dst)) =>
      cpuPut (cpuAdvance s 2) dst (read64Mem s.mem (s.reg 2#5 + (i.append (0#3)).zeroExtend 64))
  | .Make_instruction_C (.C_SDSP (i, .Regidx src)) =>
      { s with
        pc := (cpuAdvance s 2).pc
        mem := store64Mem s.mem (s.reg 2#5 + (i.append (0#3)).zeroExtend 64) (s.reg src) }
  | .Make_instruction_C (.C_LD (i, .Cregidx src, .Cregidx dst)) =>
      cpuPut (cpuAdvance s 2) (compressedReg dst)
        (read64Mem s.mem (s.reg (compressedReg src) + (i.append (0#3)).zeroExtend 64))
  | .Make_instruction_C (.C_SD (i, .Cregidx base, .Cregidx src)) =>
      let mem := store64Mem s.mem (s.reg (compressedReg base) + (i.append (0#3)).zeroExtend 64)
        (s.reg (compressedReg src))
      { s with pc := (cpuAdvance s 2).pc, mem := mem }
  | .Make_instruction_C (.C_MV (.Regidx dst, .Regidx src)) =>
      cpuPut (cpuAdvance s 2) dst (s.reg src)
  | .Make_instruction_C (.C_J d) =>
      { s with pc := s.pc + (d.append (0#1)).signExtend 64 }
  | .Make_instruction_U (.UTYPE (hi, .Regidx dst, .AUIPC)) =>
      cpuPut (cpuAdvance s 4) dst (s.pc + (hi.append (0#12)).signExtend 64)
  | .Make_instruction_J (.JALR (lo, .Regidx src, .Regidx dst)) =>
      { cpuPut (cpuAdvance s 4) dst (s.pc + 4#64) with
        pc := Sail.BitVec.update (s.reg src + lo.signExtend 64) 0 0#1 }
  | .Make_instruction_S (.SHIFTIOP (imm, .Regidx src, .Regidx dst, .SLLI)) =>
      cpuPut (cpuAdvance s 4) dst (s.reg src <<< imm.toNat)
  | i => Lantern.RISCV64.lantern_committee_cache_size.cpuStep s i

def accesses (s : CPU) : instruction → List DataAccess
  | .Make_instruction_C (.C_LD (i, .Cregidx src, _)) =>
      [⟨false, s.reg (compressedReg src) + (i.append (0#3)).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SD (i, .Cregidx base, _)) =>
      [⟨true, s.reg (compressedReg base) + (i.append (0#3)).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_LDSP (i, _)) =>
      [⟨false, s.reg 2#5 + (i.append (0#3)).zeroExtend 64, 8⟩]
  | .Make_instruction_C (.C_SDSP (i, _)) =>
      [⟨true, s.reg 2#5 + (i.append (0#3)).zeroExtend 64, 8⟩]
  | _ => []

def instCall : instruction → Bool
  | .Make_instruction_J (.JALR (_, _, .Regidx 1#5)) => true
  | _ => false

abbrev instRet := Lantern.RISCV64.lantern_zero.instRet

def stepDepth (nested : Bool) (i : instruction) : Bool :=
  if nested then !instRet i else instCall i

def stepCPU (nested : Bool) (s : CPU) (i : instruction) : CPU :=
  if nested then Lantern.RISCV64.lantern_zero.cpuStep s i else cpuStep s i

def stepEvent (nested : Bool) (s : CPU) (i : instruction) : Event :=
  if nested then ⟨s.pc, s.reg 2#5, Lantern.RISCV64.lantern_zero.dataAccessesAt s i, none⟩
  else ⟨s.pc, s.reg 2#5, accesses s i, if instCall i then some (cpuStep s i).pc else none⟩

/-- A two-frame run records the single nested JALR and returns to the caller
before restoring the caller's saved return address. -/
inductive Walk (canRead : Lantern.Models.RISCV64.Addr → Nat → Bool) :
    Bool → SailMachine → CPU → SailMachine → CPU → List Event → Prop
  | last {m m' : SailMachine} {s s' : CPU} {i : instruction} :
      instRet i = true →
      stepScalar.run m = .ok (some i) m' →
      s' = stepCPU false s i →
      StateAgrees canRead m' s' →
      Walk canRead false m s m' s' [stepEvent false s i]
  | step {m m₁ m' : SailMachine} {s s₁ s' : CPU} {i : instruction} {nested : Bool} {evs : List Event} :
      (nested = true ∨ instRet i = false) →
      stepScalar.run m = .ok (some i) m₁ →
      s₁ = stepCPU nested s i →
      StateAgrees canRead m₁ s₁ →
      Walk canRead (stepDepth nested i) m₁ s₁ m' s' evs →
      Walk canRead nested m s m' s' (stepEvent nested s i :: evs)

theorem Walk.unique {canRead : Lantern.Models.RISCV64.Addr → Nat → Bool} {nested : Bool}
    {m m₁' m₂' : SailMachine} {s s₁' s₂' : CPU} {evs₁ evs₂ : List Event}
    (w₁ : Walk canRead nested m s m₁' s₁' evs₁)
    (w₂ : Walk canRead nested m s m₂' s₂' evs₂) :
    m₁' = m₂' ∧ s₁' = s₂' ∧ evs₁ = evs₂ := by
  induction w₁ generalizing m₂' s₂' evs₂ with
  | last hret hstep hs _ =>
    cases w₂ with
    | last _ hstep' hs' _ =>
      rw [hstep] at hstep'
      cases hstep'
      exact ⟨rfl, hs.trans hs'.symm, rfl⟩
    | step hn hstep' _ _ _ =>
      rw [hstep] at hstep'
      cases hstep'
      simp [hret] at hn
  | step hn hstep hs _ _ ih =>
    cases w₂ with
    | last hr hstep' _ _ =>
      rw [hstep] at hstep'
      cases hstep'
      simp [hr] at hn
    | step _ hstep' hs' _ hw' =>
      rw [hstep] at hstep'
      cases hstep'
      have hcpu := hs.trans hs'.symm
      subst hcpu
      obtain ⟨h₁,h₂,h₃⟩ := ih hw'
      exact ⟨h₁,h₂,congrArg (List.cons _) h₃⟩

theorem leafWalk {canRead : Lantern.Models.RISCV64.Addr → Nat → Bool} {m m' : SailMachine} {s s' : CPU} {observed : List Event}
    (h : Lantern.RISCV64.lantern_zero.SailWalk canRead m s m' s' observed)
    {m'' : SailMachine} {s'' : CPU} {rest : List Event}
    (after : Walk canRead false m' s' m'' s'' rest) :
    Walk canRead true m s m'' s'' (List.append observed rest) := by
  induction h with
  | last hr hs he ha =>
    apply Walk.step (Or.inl rfl) hs he ha
    simpa only [stepDepth, hr, ite_true, Bool.not_true, List.append] using after
  | step hn hs he ha _ ih =>
    apply Walk.step (Or.inl rfl) hs he ha
    simpa only [stepDepth, hn, ite_true, Bool.not_false] using ih after

def Loaded (e : Env) (hi : BitVec 20) (lo : BitVec 12) : Prop :=
  ∀ i < 64, e.cpu.mem (e.base + addr i) = (linkedByte hi lo i).toBitVec

structure Match (e : Env) (c : Lantern.Models.RISCV64.Addr) (hi : BitVec 20) (lo : BitVec 12) : Prop where
  elfSize : e.textBytes = 64
  entry : e.entryOffset = 0
  placement : Placed e.base c hi lo
  loaded : e.placed = Loaded e hi lo
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees e.canRead e.sail e.cpu
  imageRead : e.imageRead = (∀ p, Within e.base.toNat 64 p → e.canRead p 1 = true)
  canReadRAM : ∀ p, e.canRead p 1 = true → RAMWindow p 1
  calleeName : e.calleeName c = "lantern_zero"
  calleeLoaded : Lantern.RISCV64.lantern_zero.Loaded c e.cpu
  calleePerm : ∀ p, Within c.toNat 32 p → e.canRead p 1 = true ∧ e.canWrite p 1 = false
  actualExec : e.execRun = Walk e.canRead false

def machine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList (fun e => ∃ c hi lo, Match e c hi lo) with
    returned := fun e f => Returned e f ∧ SystemRegistersAgree e.sail f.sail
    samePublic := fun e e' => SamePublic e e' ∧
      ∀ c hi lo c' hi' lo', Match e c hi lo → Match e' c' hi' lo' → c = c' }

end

end Lantern.Proofs.RISCV64.lantern_zero_deltas
