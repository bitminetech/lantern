import LanternProofs.X86_64.lantern_pubkey_cache_init.Prefix
import LanternProofs.X86_64.lantern_pubkey_cache_init.Setup
import LanternProofs.X86_64.lantern_pubkey_cache_init.Return

namespace Lantern.Proofs.X86_64.lantern_pubkey_cache_init

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Reference.PubkeyCacheSize (fixedBytes entryBytes exactSize maxValidators)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def trace (e : Env) (a : Args) (n : Nat) : List (Val × Instr) :=
  firstTrace e a.preset ++
    if maxValidators a.preset < n then Exit.trace e .overflow else
      extentTrace e a.preset ++
        if a.extent < exactSize a.preset n then Exit.trace e .short else
          fixedTrace e a.preset ++ (cursorTrace e a.preset ++
            (loopTrace e n ++ Exit.trace e .fitted))

def cacheWrites (a : Args) (n : Nat) : List DataAccess :=
  (fixedWrites a.preset n).map (fun w => writeBytes (a.cache + w.1)) ++ loopWrites a 0 n

def dataSchedule (e : Env) (a : Args) (n : Nat) : List DataAccess :=
  [readAccess a.validators] ++
    (if maxValidators a.preset < n then [] else
      [readAccess a.cache] ++
        if a.extent < exactSize a.preset n then [] else cacheWrites a n) ++
    [⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Segment (e : Env) (start finish : Cpu) (code : List (Val × Instr))
    (access : List DataAccess) : Prop where
  walked : Run e.fetch start code finish
  accesses : accessList (observe start (code.map Prod.snd)) = access
  rsp : ∀ y ∈ observe start (code.map Prod.snd), y.1.regs.get .rsp = e.cpu.regs.get .rsp

theorem Segment.append {e : Env} {s t f : Cpu} {a b : List (Val × Instr)} {x y : List DataAccess}
    (h : Segment e s t a x) (k : Segment e t f b y) : Segment e s f (a ++ b) (x ++ y) := by
  refine ⟨joinsRun h.walked k.walked, ?_, ?_⟩
  · rw [List.map_append, observe_append, run_foldl_eq h.walked, accessList, List.flatMap_append]
    change accessList (observe s (a.map Prod.snd)) ++ accessList (observe t (b.map Prod.snd)) = _
    rw [h.accesses, k.accesses]
  · intro q hq
    rw [List.map_append, observe_append, run_foldl_eq h.walked] at hq
    exact (List.mem_append.mp hq).elim (h.rsp q) (k.rsp q)

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  run : Segment e e.cpu final (trace e a (u64At m a.validators))
    (dataSchedule e a (u64At m a.validators))
  result : result m a (final.regs.get .rax).toNat final.mem.read
  after : final.mem.read = outputs m a
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu

theorem allExecution {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  let n := u64At m a.validators
  obtain ⟨s1, r1, frame1, pc1, acc1, sp1⟩ := firstPrefix ha he
  have left : Segment e e.cpu s1 (firstTrace e a.preset) [readAccess a.validators] :=
    ⟨r1, acc1, sp1⟩
  have code := ha.2.loaded
  rw [ha.1.loaded] at code
  by_cases hov : maxValidators a.preset < n
  · have hl : bytesLoaded (presetBytes a.preset) e.base s1.mem := by rwa [frame1.mem]
    have hp : s1.rip = e.base + addr (Exit.start .overflow) := by
      change s1.rip = e.base + (if maxValidators a.preset < n then 121 else 18) at pc1
      rw [pc1, ite_eq_left hov]
      rfl
    obtain ⟨f, rt, hm, st, ret, fp, acc, sp⟩ := evalExit .overflow ha hl frame1.frame hp
      (fun p _ => by rw [frame1.mem]; exact ha.2.memory p)
    have final : Segment e s1 f (Exit.trace e .overflow) [⟨false, e.cpu.regs.get .rsp, 8⟩] :=
      ⟨rt, acc, sp⟩
    have observed : Segment e e.cpu f (trace e a n) (dataSchedule e a n) := by
      simpa only [trace, dataSchedule, ite_eq_left hov, List.append_nil] using left.append final
    have hf : f.mem.read = m := by
      funext p
      rw [hm, frame1.mem]
      exact ha.2.memory p
    have hout : f.mem.read = outputs m a := by
      rw [hf]
      simp [outputs, statusFor, show maxValidators a.preset < u64At m a.validators from hov,
        Status.INVALID_OVERFLOW, Status.OK]
    refine ⟨⟨f, observed, (result_iff _ _ _ _).2 ⟨?_, hout⟩, hout, ret, fp⟩⟩
    rw [st]
    simp [statusFor, show maxValidators a.preset < u64At m a.validators from hov,
      Exit.status, Status.INVALID_OVERFLOW]
  · have hpc : s1.rip = e.base + addr 18 := by
      change s1.rip = e.base + (if maxValidators a.preset < n then 121 else 18) at pc1
      rw [pc1, ite_eq_right hov]
      rfl
    obtain ⟨s2, r2, frame2, pc2, acc2, sp2⟩ := extentPrefix ha he frame1 (Nat.le_of_not_gt hov) hpc
    have mid : Segment e s1 s2 (extentTrace e a.preset) [readAccess a.cache] := ⟨r2, acc2, sp2⟩
    by_cases hshort : a.extent < exactSize a.preset n
    · have hl : bytesLoaded (presetBytes a.preset) e.base s2.mem := by rwa [frame2.mem]
      have hp : s2.rip = e.base + addr (Exit.start .short) := by
        change s2.rip = e.base + (if a.extent < exactSize a.preset n then 127 else 39) at pc2
        rw [pc2, ite_eq_left hshort]
        rfl
      obtain ⟨f, rt, hm, st, ret, fp, acc, sp⟩ := evalExit .short ha hl frame2.frame hp
        (fun p _ => by rw [frame2.mem]; exact ha.2.memory p)
      have final : Segment e s2 f (Exit.trace e .short) [⟨false, e.cpu.regs.get .rsp, 8⟩] :=
        ⟨rt, acc, sp⟩
      have observed : Segment e e.cpu f (trace e a n) (dataSchedule e a n) := by
        simpa only [trace, dataSchedule, ite_eq_right hov, ite_eq_left hshort, List.append_nil,
          List.append_assoc] using left.append (mid.append final)
      have hf : f.mem.read = m := by
        funext p
        rw [hm, frame2.mem]
        exact ha.2.memory p
      have hout : f.mem.read = outputs m a := by
        rw [hf]
        simp [outputs, statusFor, show ¬ maxValidators a.preset < u64At m a.validators from hov,
          show a.extent < exactSize a.preset (u64At m a.validators) from hshort,
          Status.BUFFER_TOO_SMALL, Status.OK]
      refine ⟨⟨f, observed, (result_iff _ _ _ _).2 ⟨?_, hout⟩, hout, ret, fp⟩⟩
      rw [st]
      simp [statusFor, show ¬ maxValidators a.preset < u64At m a.validators from hov,
        show a.extent < exactSize a.preset (u64At m a.validators) from hshort,
        Exit.status, Status.BUFFER_TOO_SMALL]
    · have hp : s2.rip = e.base + addr 39 := by
        change s2.rip = e.base + (if a.extent < exactSize a.preset n then 127 else 39) at pc2
        rw [pc2, ite_eq_right hshort]
        rfl
      have hs : StoreState e m a s2 39 [] := by
        refine ⟨?_, frame2.frame, hp, frame2.cache, frame2.validators, ?_⟩
        · rwa [frame2.mem]
        · rw [frame2.mem]
          exact funext ha.2.memory
      have hsize : exactSize a.preset n ≤ a.extent := Nat.le_of_not_gt hshort
      obtain ⟨s3, r3, store, acc3, sp3⟩ := writeMetadata ha he hs hsize
      obtain ⟨s4, r4, started, acc4, sp4⟩ := prepareLoop ha store
      obtain ⟨s5, r5, finished, acc5, sp5⟩ := evalLoop ha he hsize (by change 0 + n ≤ n; omega) started
      have pc5 : s5.rip = e.base + addr (Exit.start .fitted) := by
        have hpc5 := finished.pc
        rw [ite_eq_left (show (0 : Nat) = 0 from rfl)] at hpc5
        exact hpc5
      have hfixed : s5.mem.read = outputs m a := by
        rw [finished.memory]
        simp [outputs, statusFor, show ¬ maxValidators a.preset < u64At m a.validators from hov,
          show ¬ a.extent < exactSize a.preset (u64At m a.validators) from hshort]
      have hpreserved (p : Reference.Address) (hw : ¬writable m a p) : s5.mem.read p = m p := by
        rw [hfixed]
        exact outputUnchanged m a p hw
      obtain ⟨f, rt, hm, st, ret, fp, acc, sp⟩ :=
        evalExit (e := e) (m := m) (a := a) (s := s5) .fitted ha finished.loaded finished.frame pc5 hpreserved
      have w3 : Segment e s2 s3 (fixedTrace e a.preset)
          ((fixedWrites a.preset n).map (fun w => writeBytes (a.cache + w.1))) := ⟨r3, acc3, sp3⟩
      have w4 : Segment e s3 s4 (cursorTrace e a.preset) [] := ⟨r4, acc4, sp4⟩
      have w5 : Segment e s4 s5 (loopTrace e n) (loopWrites a 0 n) := ⟨r5, acc5, sp5⟩
      have final : Segment e s5 f (Exit.trace e .fitted) [⟨false, e.cpu.regs.get .rsp, 8⟩] := ⟨rt, acc, sp⟩
      have observed : Segment e e.cpu f (trace e a n) (dataSchedule e a n) := by
        simpa only [trace, dataSchedule, cacheWrites, ite_eq_right hov, ite_eq_right hshort,
          List.nil_append, List.append_assoc] using left.append (mid.append (w3.append (w4.append (w5.append final))))
      have hout : f.mem.read = outputs m a := by rw [hm, hfixed]
      refine ⟨⟨f, observed, (result_iff _ _ _ _).2 ⟨?_, hout⟩, hout, ret, fp⟩⟩
      rw [st]
      simp [statusFor, show ¬ maxValidators a.preset < u64At m a.validators from hov,
        show ¬ a.extent < exactSize a.preset (u64At m a.validators) from hshort,
        Exit.status, Status.OK]

end Lantern.Proofs.X86_64.lantern_pubkey_cache_init
