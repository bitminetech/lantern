import LanternProofs.X86_64.lantern_metrics_observe.Select
import LanternProofs.X86_64.lantern_metrics_observe.Finish
import LanternProofs.X86_64.lantern_metrics_observe.Properties

namespace Lantern.Proofs.X86_64.lantern_metrics_observe

open X86 Lantern.Models.X86_64 Lantern.Reference Lantern.Reference.MetricsObserve
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers

set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  walk : Walk e e.cpu final (path e m a) (footprint e m a)
  result : MetricsObserve.result m a (final.regs.get .rax).toNat final.mem.read
  abi : Returned e final ∧ floatingState final = floatingState e.cpu
  frame : ∀ p, ¬MetricsObserve.writable m a p → final.mem.read p = m p

private theorem scanPreserved {s t : Cpu} (h : ScanFrame s t) : Preserved s t := by
  refine ⟨?_, h.floating, h.direction⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact h.reg r hr.1 hr.2.2.2.2

private theorem oldBucket {e : Env} {m : Memory} {a : Args} (s : Started e m a)
    (p : Lantern.Reference.Address) (hp : Within (bucketAddress a (chosen m a)) 8 p) :
    s.cpu.mem.read p = m p := by
  have hr : a.histogram + 8 + 8 ≤ bucketAddress a (chosen m a) := by
    unfold bucketAddress bucketOffset
    omega
  have hc : ¬Within a.histogram 8 p :=
    fun h => disjoint (Or.inl (by omega)) h hp
  have hs : ¬Within (a.histogram + 8) 8 p :=
    fun h => disjoint (Or.inl hr) h hp
  exact (s.sumWrite.outside p hs).trans (s.countWrite.outside p hc)

private theorem scanAccess (m : Memory) (a : Args) :
    ((List.range' 0 (chosen m a)).map fun j => readAccess (addr (limit a j))) ++
      (if chosen m a = a.boundSet.count then []
       else [readAccess (addr (limit a (chosen m a)))]) = scanFootprint m a := by
  unfold scanFootprint
  rw [← List.range_eq_range']
  by_cases h : chosen m a = a.boundSet.count
  · simp [h]
  · simp [h, List.range_add, List.map_append]

theorem replay (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨s⟩ := start e m a he ha
  obtain ⟨t⟩ := select e m a he ha.1 s
  obtain ⟨u, hwu, hu, fu⟩ := scanMany e m a ha.1 t.head (Nat.zero_add _)
  obtain ⟨v, hwv, pcv, regv, memv, hv, dirv, floatv⟩ := scanStop e m a ha.1 hu
  have mem : v.mem = s.cpu.mem := memv.trans (fu.mem.trans t.mem)
  have fpres : Preserved e.cpu v := by
    have hv' : Preserved u v :=
      ⟨fun r _ => congrArg (fun f => f.get r) regv, floatv, dirv⟩
    exact ((s.preserved.trans t.preserved).trans (scanPreserved fu)).trans hv'
  have vat : AtBucket e m a v := by
    refine ⟨pcv, hv, mem.symm ▸ s.code, ?_, fpres, ?_, ?_⟩
    · rw [regv, hu.index]
    · intro p hp
      rw [mem]
      exact s.frame p hp
    · intro p hp
      rw [mem]
      exact oldBucket s p hp
  obtain ⟨f⟩ := finish e m a he ha vat
  have hbucket := f.bucketWrite
  rw [mem] at hbucket
  have hresult := histogram_result he s.countWrite s.sumWrite hbucket
  rw [← f.status] at hresult
  refine ⟨⟨f.cpu, ?_, hresult, f.abi, f.frame⟩⟩
  have wpre : Walk e e.cpu t.cpu (preTrace e.base a) (preFootprint a) := s.walk.append t.walk
  have wscan := hwu.append hwv
  rw [scanAccess] at wscan
  exact (wpre.append wscan).append f.walk

end Lantern.Proofs.X86_64.lantern_metrics_observe
