import LanternProofs.RISCV64.lantern_pubkey_cache_init.Setup
import LanternProofs.RISCV64.lantern_pubkey_cache_init.Return

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_pubkey_cache_init

open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Reference.PubkeyCacheSize (exactSize maxValidators)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def trace (e : Env) (a : Args) (n : Nat) : List Event :=
  prefixEvents e a ++ if maxValidators a.preset < n then Exit.events e .overflow else
    extentEvents e a ++ if a.extent < exactSize a.preset n then Exit.events e .short else
      fixedEvents e a ++ cursorEvents e ++ loopTrace e a 0 n ++ Exit.events e .fitted

structure Replay (e : Env) (m : Reference.Memory) (a : Args) where
  final : Final
  walked : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (trace e a (u64At m a.validators))
  abi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  status : (final.cpu.reg 10).toNat = statusFor a.preset (u64At m a.validators) a.extent
  memory : final.cpu.mem = outputs m a

private theorem replayExit {e : Env} {m mem : Reference.Memory} {a : Args} {off : Nat}
    (ha : admitted e m a) (x : Exit) (c : Cursor e.canRead a.preset e.base off)
    (pc : off = x.start) (h : Unchanged e mem c.s) :
    ∃ f : Final, SailWalk e.canRead c.m c.s f.sail f.cpu (x.events e) ∧
      Returned e f ∧ SystemRegistersAgree c.m f.sail ∧ (f.cpu.reg 10).toNat = x.status ∧ f.cpu.mem = mem := by
  subst off
  obtain ⟨r⟩ := replayReturn ha x c h
  exact ⟨r.final, r.walk, r.ret, r.system, r.status, r.memory.trans h.memory⟩

theorem allExecution {e : Env} {m : Reference.Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  let n := u64At m a.validators
  obtain ⟨p⟩ := replayPrefix ha he
  by_cases over : maxValidators a.preset < n
  · have pc : overflowPC a.preset n = Exit.start .overflow := ite_eq_left over
    obtain ⟨f, walk, ret, sys, stat, mem⟩ := replayExit ha .overflow p.cur pc p.unchanged
    refine ⟨⟨f, ?_, ⟨ret, p.system.trans sys⟩, ?_, ?_⟩⟩
    · rw [trace, ite_eq_left over]
      exact p.extend walk
    · rw [statusFor, ite_eq_left over]
      exact stat
    · rw [outputs, statusFor, ite_eq_left over]
      exact mem
  · obtain ⟨q⟩ := replayExtent ha he p (Nat.le_of_not_gt over)
    by_cases short : a.extent < exactSize a.preset n
    · have pc : shortPC a.preset n a.extent = Exit.start .short := ite_eq_left short
      obtain ⟨f, walk, ret, sys, stat, mem⟩ := replayExit ha .short q.cur pc q.unchanged
      refine ⟨⟨f, ?_, ⟨ret, p.system.trans (q.steps.system.trans sys)⟩, ?_, ?_⟩⟩
      · rw [trace, ite_eq_right over, ite_eq_left short]
        exact p.extend (q.steps.extend walk)
      · rw [statusFor, ite_eq_right over, ite_eq_left short]
        exact stat
      · rw [outputs, statusFor, ite_eq_right over, ite_eq_left short]
        exact mem
    · have sz : exactSize a.preset n ≤ a.extent := Nat.le_of_not_gt short
      obtain ⟨s⟩ := replaySetup ha he p q sz
      obtain ⟨d, l⟩ := evalLoop ha he sz (by simp) s.ready
      have un : Unchanged e (outputs m a) d.cur.s := by
        refine ⟨?_, fun r h => d.saved r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2⟩
        rw [outputs, statusFor, ite_eq_right over, ite_eq_right short, ite_eq_left rfl]
        simpa only [Nat.zero_add] using d.mem
      obtain ⟨f, walk, ret, sys, stat, mem⟩ := replayExit ha .fitted d.cur rfl un
      refine ⟨⟨f, ?_, ⟨ret, p.system.trans (q.steps.system.trans (s.steps.system.trans (l.system.trans sys)))⟩, ?_, mem⟩⟩
      · rw [trace, ite_eq_right over, ite_eq_right short]
        have trans := p.extend (q.steps.extend (s.steps.extend (l.extend walk)))
        simpa only [List.append_assoc] using trans
      · rw [statusFor, ite_eq_right over, ite_eq_right short]
        exact stat

theorem agreeTrace {e : Env} {m : Reference.Memory} {a : Args} (ha : admitted e m a) (r : Replay e m a)
    {f : Final} {run : Lantern.Contract.Run} (h : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (trace e a (u64At m a.validators)) := by
  obtain ⟨es, hw, rfl⟩ := h
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, he⟩ := GenericSailWalk.unique hw r.walked
  have hh : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hh, by rw [hh, he]⟩

end Lantern.Proofs.RISCV64.lantern_pubkey_cache_init
