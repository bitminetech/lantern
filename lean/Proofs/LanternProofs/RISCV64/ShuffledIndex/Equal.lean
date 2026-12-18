import LanternProofs.RISCV64.ShuffledIndex.Realize

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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

theorem History.same {e' : Env} (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.cpu.reg 2 = e'.cpu.reg 2)
    (h : History e a seed n x j l) (h' : History e' a seed n x j l') :
    l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2
  induction h generalizing l' with
  | start => cases h';rfl
  | step prev first second ih =>
    cases h' with
    | step prev' first' second' =>
      have eq := ih prev'
      have eq1 := first.same first' pub
      have eq2 := second.same second' pub
      simp only [pass,pivotEvents,bucketEvents,prepareEvents,setupEvents,middle,reduceEvents,flipEvents,
        largerEvents,finishRound,byteEvents,pickEvents,linkEvent,quiet,rwEvent,row,ShuffledIndex.start,atSP,
        pub.1,pub.2.2,lo,eq,eq1,eq2]

theorem sameTrace {e' : Env} (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.cpu.reg 2 = e'.cpu.reg 2) (h : trace e a x n seed l)
    (h' : trace e' a x n seed l') : l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2
  unfold trace at h h'
  split at h <;> rename_i lt
  · rw [ite_eq_left lt] at h'
    split at h <;> rename_i le
    · rw [ite_eq_left le] at h'
      obtain ⟨tail,hist,rfl⟩ := h
      obtain ⟨tail',hist',rfl⟩ := h'
      rw [hist.same pub hist']
      simp only [longGuard,prefixEvents,opening,limitEvents,seedEvents,ending,outputEvents,errorEvents, popOK,popBad,quiet,rwEvent,row,ShuffledIndex.start,atSP,pub.1,pub.2.2,lo]
    · rw [ite_eq_right le] at h'
      rw [h,h']
      simp only [longGuard,prefixEvents,opening,limitEvents,seedEvents,ending,outputEvents,errorEvents, popOK,popBad,quiet,rwEvent,row,ShuffledIndex.start,atSP,pub.1,pub.2.2,lo]
  · rw [ite_eq_right lt] at h'
    rw [h,h']
    simp only [longGuard,prefixEvents,opening,limitEvents,seedEvents,ending,outputEvents,errorEvents, popOK,popBad,quiet,rwEvent,row,ShuffledIndex.start,atSP,pub.1,pub.2.2,lo]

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
  have same {b n : Nat} (apart : Apart a.work a.capacity b n)
      (rd : ∀ q, Within b n q → Readable a q) (q) (h : Within b n q) : m q = m' q := by
    apply inputs q (rd q h)
    intro sec
    have := sec.1
    unfold Within Apart at *
    omega
  have idx := wordEq entry.indexFit (same entry.workIndex (fun _ h => .inl h))
  have cnt := wordEq entry.countFit (same entry.workCount (fun _ h => .inr (.inl h)))
  have seed : seedAt m a.seed = seedAt m' a.seed := by
    apply Vector.ext
    intro k hk
    simp only [seedAt,Vector.getElem_ofFn]
    exact congrArg UInt8.ofBitVec (same entry.workSeed (fun _ h => .inr (.inr (.inl h))) _ (inside entry.seedFit hk))
  unfold ix total at hist
  rw [idx,cnt,seed] at hist
  rw [eq1,eq2]
  exact sameTrace ⟨pub.1,pub.2.1,pub.2.2.2.2.2.2.1⟩ hist hist'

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


end Lantern.Proofs.RISCV64.ShuffledIndex
