import LanternProofs.ARM64.lantern_committee_cache_init.Header

namespace Lantern.Proofs.ARM64.lantern_committee_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open lantern_committee_cache_size (r BytesRelation spFrame)

set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def markersEvents (e : Env) (a : Args) (count i n : Nat) : List Event :=
  ((List.range n).map fun k => markerEvents e a count (i + k)).flatten

def markersMem (mem : Arm64.Memory) (a : Args) (count i n : Nat) : Arm64.Memory :=
  ((List.range n).map (i + ·)).foldl (fun mem k => mem.write64 (addr (cursor a count k)) 0) mem

private theorem markerEvent_step (e : Env) (a : Args) (count i n : Nat) :
    markersEvents e a count i (n + 1) = markerEvents e a count i ++ markersEvents e a count (i + 1) n := by
  rw [markersEvents, List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
  simp [markersEvents, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem markerMem_step (mem : Arm64.Memory) (a : Args) (count i n : Nat) :
    markersMem mem a count i (n + 1) =
      markersMem (mem.write64 (addr (cursor a count i)) 0) a count (i + 1) n := by
  unfold markersMem
  rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
  congr 2
  funext k
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

structure Markers (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State) (i n : Nat) where
  out : State
  kept : Preserved s out
  mem : out.mem = markersMem s.mem a (count m a) i n
  relation : BytesRelation s.mem out.mem (writable m a)
  code : e.prog.CodeLoaded out.mem
  position : out.readReg64 (r 12) = addr (cursor a (count m a) (i + n))
  distance : out.readReg64 (r 10) = addr (stride (count m a))
  remaining : out.readReg64 (r 11) = addr (4 - (i + n))
  pc : out.pc = e.base + addr (if i + n < 4 then 84 else 100)
  walk : ∀ {final : State} {evs : List Event}, DWalk e.prog e.mkEvent 0 out final evs →
    DWalk e.prog e.mkEvent 0 s final (markersEvents e a (count m a) i n ++ evs)

theorem replayMarkers (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : entry m a) (ha : admitted e m a) (hcap : required m a ≤ a.extent)
    (n i : Nat) (hbound : i + n ≤ 4) (s : State)
    (hl : e.prog.CodeLoaded s.mem)
    (hrel : BytesRelation e.state.mem s.mem (fun p => stack e p ∨ writable m a p))
    (hr : s.status = .Running) (hsp : s.sp = spFrame e.state)
    (hp : s.pc = e.base + addr (if i < 4 then 84 else 100))
    (hc : s.readReg64 (r 12) = addr (cursor a (count m a) i))
    (hd : s.readReg64 (r 10) = addr (stride (count m a)))
    (hn : s.readReg64 (r 11) = addr (4 - i)) :
    Nonempty (Markers e m a s i n) := by
  induction n generalizing s i with
  | zero =>
    exact ⟨⟨s, ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩, rfl,
      ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩, hl, hc, hd, hn, hp, fun hw => hw⟩⟩
  | succ n ih =>
    have hi : i < 4 := by omega
    rw [ite_eq_left hi] at hp
    obtain ⟨step⟩ := replayMarker e m a s i he ha hcap hi hl hrel hr hsp hp hc hd hn
    obtain ⟨tail⟩ := ih (i + 1) (by omega) step.out step.code (hrel.trans (step.relation.mono (fun _ hp => Or.inr hp)))
      (step.kept.running.trans hr) (step.kept.sp.trans hsp) step.pc step.position step.distance step.remaining
    have heq : i + 1 + n = i + (n + 1) := by omega
    refine ⟨⟨tail.out, step.kept.trans tail.kept, ?_, step.relation.trans tail.relation,
      tail.code, ?_, tail.distance, ?_, ?_, ?_⟩⟩
    · rw [tail.mem, step.mem, markerMem_step]
    · rw [← heq]
      exact tail.position
    · rw [← heq]
      exact tail.remaining
    · rw [← heq]
      exact tail.pc
    · intro final evs hw
      rw [markerEvent_step, List.append_assoc]
      exact step.walk (tail.walk hw)

end Lantern.Proofs.ARM64.lantern_committee_cache_init
