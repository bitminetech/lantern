import LanternProofs.ARM64.lantern_pubkey_cache_init.Setup
import LanternProofs.ARM64.lantern_pubkey_cache_init.Return

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def trace (e : Env) (a : Args) (n : Nat) : List Event :=
  prefixEvents e a ++ if maxValidators a.preset < n then Exit.events e .overflow else
    extentEvents e a ++ if a.extent < exactSize a.preset n then Exit.events e .short else
      fixedEvents e a ++ cursorEvents e ++ loopTrace e a 0 n ++ Exit.events e .fitted

structure Replay (e : Env) (m : Reference.Memory) (a : Args) where
  final : State
  walked : DWalk e.prog e.mkEvent 0 e.state final (trace e a (u64At m a.validators))
  abi : Returned e final ∧ floatingState final = floatingState e.state
  status : (final.readReg64 (argReg 0)).toNat = statusFor a.preset (u64At m a.validators) a.extent
  memory : final.mem.read8 = outputs m a

theorem allExecution {e : Env} {m : Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  let n := u64At m a.validators
  obtain ⟨p⟩ := replayPrefix ha he
  have mem : e.state.mem.read8 = m := funext ha.2.memory
  by_cases over : maxValidators a.preset < n
  · have pl := p.localState
    have h : Local e p.state e.state.mem Exit.overflow.start := by
      rw [ite_eq_left over] at pl
      exact pl
    obtain ⟨r⟩ := replayReturn ha .overflow h
    refine ⟨⟨r.final, ?_, r.abi, ?_, ?_⟩⟩
    · rw [trace, ite_eq_left over]
      exact p.steps.extend r.steps
    · rw [statusFor, ite_eq_left over]
      exact r.status
    · rw [r.memory, mem, outputs, statusFor, ite_eq_left over]
      rfl
  · obtain ⟨q⟩ := replayExtent ha he p (Nat.le_of_not_gt over)
    by_cases short : a.extent < exactSize a.preset n
    · have ql := q.localState
      have h : Local e q.state e.state.mem Exit.short.start := by
        rw [ite_eq_left short] at ql
        exact ql
      obtain ⟨r⟩ := replayReturn ha .short h
      refine ⟨⟨r.final, ?_, r.abi, ?_, ?_⟩⟩
      · rw [trace, ite_eq_right over, ite_eq_left short]
        exact p.steps.extend (q.steps.extend r.steps)
      · rw [statusFor, ite_eq_right over, ite_eq_left short]
        exact r.status
      · rw [r.memory, mem, outputs, statusFor, ite_eq_right over, ite_eq_left short]
        rfl
    · have hsize : exactSize a.preset n ≤ a.extent := Nat.le_of_not_gt short
      obtain ⟨s⟩ := replaySetup ha he p q hsize
      obtain ⟨done, hd, steps⟩ := evalLoop ha he hsize (by simp) s.ready
      have hpc := hd.pc
      rw [ite_eq_left (show (0 : Nat) = 0 from rfl)] at hpc
      have h : Local e done done.mem Exit.fitted.start := ⟨hpc, hd.frame, rfl, hd.loaded⟩
      obtain ⟨r⟩ := replayReturn ha .fitted h
      have tail : DWalk e.prog e.mkEvent 0 s.state r.final
          (loopTrace e a 0 n ++ Exit.events e .fitted) := steps r.steps
      have hwalk : DWalk e.prog e.mkEvent 0 e.state r.final
          (prefixEvents e a ++ (extentEvents e a ++ ((fixedEvents e a ++ cursorEvents e) ++
            (loopTrace e a 0 n ++ Exit.events e .fitted)))) :=
        p.steps.extend (q.steps.extend (s.steps.extend tail))
      have hm : r.final.mem.read8 =
          applyWrites m a.cache (fixedWrites a.preset n ++ entryWrites a.preset n) :=
        (congrArg Arm64.Memory.read8 r.memory).trans (by
          simpa only [Nat.zero_add] using hd.memory)
      refine ⟨⟨r.final, ?_, r.abi, ?_, ?_⟩⟩
      · rw [trace, ite_eq_right over, ite_eq_right short]
        simpa only [List.append_assoc] using hwalk
      · rw [statusFor, ite_eq_right over, ite_eq_right short]
        exact r.status
      · rw [outputs, statusFor, ite_eq_right over, ite_eq_right short, ite_eq_left rfl]
        exact hm

theorem agreeTrace {e : Env} {m : Reference.Memory} {a : Args} (r : Replay e m a) {f : State}
    {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final (trace e a (u64At m a.validators)) := by
  obtain ⟨evs, hw, hp⟩ := h
  obtain ⟨rfl, rfl⟩ := hw.unique r.walked
  exact ⟨rfl, hp⟩

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
