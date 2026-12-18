import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Same

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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


variable {l l' : List Event} {e' : Env} {m' : Reference.Memory}

theorem trimLog (he : Entry m a) (no : ¬Layout m a) :
    expected e m a l = expected e m a [] := by
  unfold expected
  split
  · rfl
  rename_i nz
  unfold afterCount
  split
  · rename_i ix
    unfold afterIndex
    split
    · rename_i mul
      have g : Good m a := ⟨nz,ix,mul⟩
      have size (v : Valid m a) : afterSize e m a l = afterSize e m a [] := by
        have small : ¬24+8*width m a ≤ a.outBytes := fun cap => no ⟨he,v,cap⟩
        simp only [afterSize,ite_eq_right small]
      unfold afterDivide
      split
      · rename_i eq;rw [size (validRange g (.inl eq))]
      · unfold afterRange
        split
        · rfl
        · rename_i ok;rw [size (validRange g (.inr (Nat.le_of_not_lt ok)))]
    · rfl
  · rfl

theorem expectedSame (pub : SamePublic e e') (d : Public a m m') (eq : l = l')
     :
    expected e m a l = expected e' m' a l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 128) pub.2.2.2.2.2.2.1
  have same : expected e m a l = expected e' m' a l' := by
    simp only [expected,afterCount,afterIndex,afterDivide,afterRange,afterSize,d.count,d.nextEq,d.mulEq,d.size,
      d.first,d.last,d.span,opening,sizeLog,metadata,testEvents,exit0,exit1,exit4,exit5,recover,
      prefixEvents,quiet,rwEvent,row,Lantern.Proofs.RISCV64.ComputeCommittee.start,atSP,pub.1,pub.2.2.2.2.2.2.1,lo,eq]
  exact same

theorem sameTrace (he : Entry m a) (he' : Entry m' a)
     (pub : SamePublic e e') (d : Public a m m')
    (h : Layout m a → History e m a (width m a) l)
    (h' : Layout m' a → History e' m' a (width m' a) l') :
    expected e m a l = expected e' m' a l' := by
  by_cases ok : Layout m a
  · have tr := h' (d.layout he' ok)
    rw [← d.span] at tr
    have eq := History.same pub d (h ok) tr
    exact expectedSame pub d eq
  · have rev : Public a m' m := ⟨d.size.symm,d.seed.symm,d.ix.symm,d.count.symm⟩
    have no : ¬Layout m' a := fun h => ok (rev.layout he h)
    rw [trimLog he ok,trimLog he' no]
    exact expectedSame pub d rfl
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

  rw [eq1,eq2]
  exact sameTrace entry entry' pub (publicData entry inputs) hist hist'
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
    rw [sha,ShuffledIndex.start,ShuffledIndex.start,pub.1]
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



end Lantern.Proofs.RISCV64.ComputeCommittee
