import LanternProofs.RISCV64.ShuffledPermutation.Realize

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open EthLib.Consensus.Shuffle
variable {seed : Seed} {x : Nat} {l l' : List Event}


theorem BucketLog.same {e' : Env} (pub : SamePublic e e')
    (h : BucketLog e a k l) (h' : BucketLog e' a k l') : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.2.1
  induction h generalizing l' with
  | nil => cases h';rfl
  | step prev run ih =>
    cases h' with
    | step prev' run' =>
      rw [ih prev',run.same run' pub]
      simp only [bucketEvents,packEvents,prepareEvents,setupEvents,linkEvent,quiet,rwEvent,row,
        ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]

theorem History.same {e' : Env} (pub : SamePublic e e')
    (h : History e a seed n j l) (h' : History e' a seed n j l') : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.2.1
  have sw (j k : Nat) : swapLog e a seed n j k = swapLog e' a seed n j k := by
    unfold swapLog
    congr 1
    funext i
    simp only [stepLog,chooseLog,firstLoad,flipEvents,largerEvents,byteEvents,pickEvents,writeLog,
      quiet,rwEvent,row,ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  induction h generalizing l' with
  | start => cases h';rfl
  | step prev first second ih =>
    cases h' with
    | step prev' first' second' =>
      rw [← lo] at first'
      have eq := ih prev'
      have eq1 := first.same first' pub
      have eq2 := second.same pub second'
      simp only [pass,pivotEvents,prepareEvents,setupEvents,reduceEvents,sw,linkEvent,quiet,rwEvent,row,
        ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo,eq,eq1,eq2]

theorem sameTrace {e' : Env} (pub : SamePublic e e') (h : trace e a n seed l)
    (h' : trace e' a n seed l') : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2.2.2.2.2.1
  have init : identityLog e a n = identityLog e' a n := by
    unfold identityLog
    congr 1
    funext i
    simp only [initEvents,quiet,rwEvent,row,ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  unfold trace at h h'
  by_cases bad : 2^40 < n
  · simp only [ite_eq_left bad] at h h'
    rw [h,h']
    simp only [prefixEvents,opening,rejectBadEvents,popBad,quiet,rwEvent,row,ShuffledPermutation.start,
      atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  simp only [ite_eq_right bad] at h h'
  by_cases short : a.workBytes < 8+32*buckets n
  · simp only [ite_eq_left short] at h h'
    rw [h,h']
    simp only [guard1,prefixEvents,opening,checkWorkLog,rejectShortEvents,popShort,quiet,rwEvent,row,
      ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  simp only [ite_eq_right short] at h h'
  by_cases size : a.outBytes < 24+8*n
  · simp only [ite_eq_left size] at h h'
    rw [h,h']
    simp only [guard2,guard1,prefixEvents,opening,checkWorkLog,checkOutLog,rejectShortEvents,popShort,
      quiet,rwEvent,row,ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  simp only [ite_eq_right size] at h h'
  by_cases zero : n = 0
  · simp only [ite_eq_left zero] at h h'
    rw [h,h']
    simp only [startLog,guard2,guard1,prefixEvents,opening,checkWorkLog,checkOutLog,metadata,doneEvents,popOK,
      quiet,rwEvent,row,ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]
  simp only [ite_eq_right zero] at h h'
  obtain ⟨tail,hist,rfl⟩ := h
  obtain ⟨tail',hist',rfl⟩ := h'
  rw [hist.same pub hist']
  simp only [lead,startLog,guard2,guard1,prefixEvents,opening,checkWorkLog,checkOutLog,metadata,init,seedEvents,
    ending,doneEvents,popOK,quiet,rwEvent,row,ShuffledPermutation.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo]

theorem publicEvents {e e' : Env} {m m' : Reference.Memory} {f f' : Final} {log log' : List Event}
    (entry : Entry m a) (entry' : Entry m' a)
    (adm : admitted e m a) (adm' : admitted e' m' a) (pub : SamePublic e e')
    (inputs : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : e.execRun e.sail e.cpu f.sail f.cpu log)
    (w' : e'.execRun e'.sail e'.cpu f'.sail f'.cpu log') : log = log' := by
  rw [adm.1.exec] at w
  rw [adm'.1.exec] at w'
  obtain ⟨_,_,w1,_,hist⟩ := runAll entry adm
  obtain ⟨_,_,w2,_,hist'⟩ := runAll entry' adm'
  obtain ⟨_,_,eq1⟩ := Walk.unique w w1
  obtain ⟨_,_,eq2⟩ := Walk.unique w' w2
  have same {b n : Nat} (work : Apart a.work a.workBytes b n) (out : Apart a.out a.outBytes b n)
      (rd : ∀ q, Within b n q → Readable a q) (q) (h : Within b n q) : m q = m' q := by
    apply inputs q (rd q h)
    change ¬((Within a.work a.workBytes q ∧ _) ∨ (Within a.out a.outBytes q ∧ _))
    unfold Within Apart at *
    omega
  have cnt := wordEq entry.countFit (same entry.workCount entry.outCount (fun _ h => .inl h))
  have seed : seedAt m a.seed = seedAt m' a.seed := by
    apply rootExt
    intro k hk
    exact congrArg UInt8.ofBitVec (same entry.workSeed entry.outSeed (fun _ h => .inr (.inl h)) _ (inside entry.seedFit hk))
  unfold total at hist hist'
  rw [cnt,seed] at hist
  rw [eq1,eq2]
  exact sameTrace pub hist hist'

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' r r' entry entry' adm adm' pub inputs run run'
  change Env at e e'
  obtain ⟨trace, walk, rfl⟩ := run
  obtain ⟨trace', walk', rfl⟩ := run'
  change admitted e m a at adm
  change admitted e' m' a at adm'
  have eq := publicEvents (f := f) (f' := f') entry entry' adm adm' pub inputs walk walk'
  have stackEq (p : Reference.Address) : stack e p ↔ stack e' p := by
    unfold stack
    rw [pub.2.2.2.1, pub.2.2.2.2.2.2.1]
  have imageEq (p : Reference.Address) : image e p ↔ image e' p := by
    unfold image
    rw [pub.1, pub.2.1]
  have sameData (wr : Bool) : dataBytes e wr trace = dataBytes e' wr trace' := by
    unfold dataBytes
    rw [eq]
    congr 1
    funext p
    have hs : decide (stack e p) = decide (stack e' p) := by
      by_cases hs : stack e p
      · simp [hs, (stackEq p).mp hs]
      · simp [hs, mt (stackEq p).mpr hs]
    have hi : decide (image e p) = decide (image e' p) := by
      by_cases hi : image e p
      · simp [hi, (imageEq p).mp hi]
      · simp [hi, mt (imageEq p).mpr hi]
    rw [hs, hi]
  have sameCalls : calls e trace = calls e' trace' := by
    unfold calls
    rw [eq, adm.1.names, adm'.1.names]
    have sha : shaAddress e = shaAddress e' := by unfold shaAddress; rw [pub.1, pub.2.1]
    rw [sha,pub.1]
  exact ⟨sameData false, sameData true, sameCalls, rfl, congrArg List.length eq⟩

theorem controlTrace
    (e e' : machine.Env) (m m' : Reference.Memory) (a : Args) (f f' : machine.Final)
    (pcs pcs' : List Reference.Address) (entry : spec.entry m a) (entry' : spec.entry m' a)
    (adm : machine.admissible e m a) (adm' : machine.admissible e' m' a)
    (pub : machine.samePublic e e')
    (inputs : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : ∃ trace, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc)
    (w' : ∃ trace, e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace ∧ pcs' = trace.map Event.pc) :
    pcs = pcs' := by
  obtain ⟨trace, moved, rfl⟩ := w
  obtain ⟨trace', moved', rfl⟩ := w'
  exact congrArg (List.map Event.pc)
    (publicEvents (f := f) (f' := f') entry entry' adm adm' pub inputs moved moved')


end Lantern.Proofs.RISCV64.ShuffledPermutation
