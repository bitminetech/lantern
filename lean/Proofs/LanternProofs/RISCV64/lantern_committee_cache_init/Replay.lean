import LanternProofs.RISCV64.lantern_committee_cache_init.Exit
import LanternProofs.CommitteeCacheInitWrites

namespace Lantern.RISCV64.lantern_committee_cache_init

open LeanRV64D LeanRV64D.Functions
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64 Lantern.Reference Lantern.Reference.CommitteeCacheInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers Lantern.Proofs.RISCV64.SailData
open lantern_committee_cache_size (iSuccess)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 14000000
set_option linter.unusedSimpArgs false

def events (e : Env) (m : Memory) (a : Args) : List Event :=
  prefixEvents e a ++
    ((if ok m a then capacityEvents e a ++
      (if required m a ≤ a.extent then headerEvents e a ++
        (marksEvents e a (count m a) 0 4 ++ successEvent e a) else []) else []) ++ exitEvents e a)

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Final
  walked : SailWalk e.sail e.cpu final.sail final.cpu (events e m a)
  returned : scalarMachine.returned e final
  status : final.cpu.reg 10#5 = addr (evaluate a.preset (count m a) a.extent)
  mem : final.cpu.mem = if evaluate a.preset (count m a) a.extent = Status.OK then
    applyWrites (frameMem e) a (count m a) else frameMem e

theorem writesOutside (m : Memory) (a : Args) (hcap : required m a ≤ a.extent)
    (mem : Memory) (q : Address) (hq : ¬writable m a q) :
    applyWrites mem a (count m a) q = mem q := by
  unfold applyWrites
  have h : ∀ w ∈ writes a (count m a), ¬Within w.1 8 q := by
    intro w hw hwithin
    have hr := writeRange m a hcap w hw
    exact hq ⟨by unfold Within at hwithin; omega, by unfold Within at hwithin; omega⟩
  generalize writes a (count m a) = ws at h ⊢
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun v hv => h v (.tail _ hv)), writeWord_outside _ _ _ _ (h w (.head _))]

theorem markerMemory (mem : Memory) (a : Args) (n : Nat) :
    marksMem (headerMem mem a n) a n 0 4 = applyWrites mem a n := by
  rw [applyWrites_expanded]
  simp only [marksMem, headerMem, cursor]

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a) :
    Nonempty (Replay e m a) := by
  obtain ⟨pref⟩ := replayPrefix e m a ha he
  let d := overflowOffset a.preset
  let n := count m a
  have placed := ha.2.2.2.1
  have align := ha.2.2.2.2.2.1
  have frLoad := frameLoaded ha.1 ha.2.2.2.2.2.2.1 placed ha.2.2.2.2.1
  by_cases hf : ok m a
  · obtain ⟨cap⟩ := replayCapacity e m a ha he pref hf
    have eq := evaluate_fits a.preset n a.extent hf
    change evaluate a.preset n a.extent =
      (if required m a ≤ a.extent then Status.OK else Status.BUFFER_TOO_SMALL) at eq
    by_cases hc : required m a ≤ a.extent
    · obtain ⟨head⟩ := replayHeader e m a ha he hc pref cap
      let start : MarkerState e m a (d+42) 0 4 :=
        ⟨head.point, head.sys, head.sp, head.cursor, head.stride, head.counter, head.kept⟩
      obtain ⟨marks⟩ := replayMarkers e m a ha he hc start
      let pp := marks.out.p
      obtain ⟨t⟩ := stepHalf pp.board pp.agree placed align pp.code pp.pc 24 0x4501#16 iSuccess
        (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
        (by cases a.preset <;> rfl) (by cases hp : a.preset <;> simp [hp, d, overflowOffset] <;> decide)
        (retireCLi pp.agree pp.board 10#5 0#6)
      let z : RegStep pp iSuccess 2 10#5 0 := ⟨t, t.viewEq⟩
      let q := z.point
      have qsp : q.s.reg 2#5 = frameSP e := (z.other _ (by decide)).trans marks.out.sp
      have qmem : q.s.mem = applyWrites (frameMem e) a n := by
        rw [z.mem]
        change marks.out.p.s.mem = _
        rw [marks.mem]
        change marksMem head.point.s.mem _ _ _ _ = _
        rw [head.mem]
        exact markerMemory _ _ _
      have qkeep : PreservesKept e q.s := fun r h2 h5 h6 h7 h10 h28 =>
        (z.other r h10).trans (marks.out.kept r h2 h5 h6 h7 h10 h28)
      obtain ⟨exit⟩ := replayExit e m a ha q (marks.out.sys.trans t.system) qsp
        (fun p hp => by rw [qmem]; exact writesOutside m a hc _ p hp) qkeep
      have ev : [event pp.s iSuccess] = successEvent e a := by
        have hp := pp.pc
        have hs : pp.s.reg 2#5 = frameSP e := marks.out.sp
        simp only [event, accesses, lantern_committee_cache_size.accesses, successEvent, hp, hs]
      have hv : evaluate a.preset (count m a) a.extent = Status.OK :=
        eq.trans (ite_eq_left hc)
      refine ⟨⟨exit.final, ?_, exit.abi, ?_, ?_⟩⟩
      · have tail := t.chain rfl exit.walk
        have hw : SailWalk pp.sail pp.s exit.final.sail exit.final.cpu (successEvent e a ++ exitEvents e a) := by
          rw [← ev]; exact tail
        simpa only [events, hf, hc, ite_true, List.append_assoc] using pref.walk (cap.walk (head.walk (marks.walk hw)))
      · rw [exit.status, hv]
        exact z.reg (by decide)
      · rw [exit.mem, hv, ite_eq_left rfl]
        exact qmem
    · let q : Point e a (d+56) := ⟨cap.sail, cap.s, cap.board, cap.agree,
        cap.mem.symm ▸ frLoad, by simpa only [hc, ite_false] using cap.pc⟩
      obtain ⟨exit⟩ := replayExit e m a ha q cap.system cap.sp (fun p _ => congrFun cap.mem p) cap.kept
      have hv : evaluate a.preset (count m a) a.extent = Status.BUFFER_TOO_SMALL :=
        eq.trans (ite_eq_right hc)
      refine ⟨⟨exit.final, ?_, exit.abi, ?_, ?_⟩⟩
      · simpa only [events, hf, hc, ite_true, ite_false, List.append_nil] using pref.walk (cap.walk exit.walk)
      · rw [exit.status, hv]; exact cap.status
      · rw [exit.mem, hv, ite_eq_right (by decide)]; exact cap.mem
  · let q : Point e a (d+56) := ⟨pref.sail, pref.s, pref.board, pref.agrees,
      pref.mem.symm ▸ frLoad, by simpa only [hf, ite_false] using pref.pc⟩
    have qkeep : PreservesKept e q.s := by
      intro r h2 h5 h6 h7 h10 _
      have hr : BitVec.ofNat 5 r.toNat = r := by simp
      have hp := pref.preserved r.toNat
      rw [hr] at hp
      exact hp h2 h5 h6 h7 h10
    obtain ⟨exit⟩ := replayExit e m a ha q pref.system pref.sp (fun p _ => congrFun pref.mem p) qkeep
    have hv : evaluate a.preset (count m a) a.extent = Status.INVALID_OVERFLOW :=
      evaluate_overflow _ _ _ (Nat.lt_of_not_ge hf)
    refine ⟨⟨exit.final, ?_, exit.abi, ?_, ?_⟩⟩
    · simpa only [events, hf, ite_false, List.nil_append] using pref.walk exit.walk
    · rw [exit.status, hv]; exact pref.failed
    · rw [exit.mem, hv, ite_eq_right (by decide)]; exact pref.mem

end Lantern.RISCV64.lantern_committee_cache_init
