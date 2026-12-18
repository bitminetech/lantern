import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.RunRange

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


theorem runAll (he : Entry m a) (ha : admitted e m a) :
    ∃ f : Final, ∃ log, Walk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu (expected e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_, _,b,w,n,ix,ct⟩ := before he ha
  obtain ⟨_, _,p,w1,r1⟩ := checkCount b ct
  have pre := w.join w1
  unfold expected
  by_cases bad : u64At m a.count = 0
  · rw [ite_eq_left bad] at p
    simp only [ite_eq_left bad]
    obtain ⟨_,tail,done⟩ := close5 he ha p (noCount bad)
    exact ⟨_,[],pre.1 tail,done,fun l => (l.valid.1 bad).elim⟩
  rw [ite_eq_right bad] at p
  simp only [ite_eq_right bad,afterCount]
  obtain ⟨_, _,q,w2,nx,r2⟩ := checkIndex p ((r1 _).trans ix)
  by_cases fail : ¬next m a < 2^64
  · rw [ite_eq_left fail] at q
    simp only [ite_eq_right fail]
    obtain ⟨_,tail,done⟩ := close4 he ha q (overflow bad (fun ok => fail ok.1))
    exact ⟨_,[],pre.1 (w2.1 tail),done,fun l => (fail l.valid.2.1.1).elim⟩

  have fit := not_not.mp fail
  rw [ite_eq_right fail] at q
  simp only [ite_eq_left fit,afterIndex]
  obtain ⟨_, _,r,w3,r3⟩ := checkProduct q
    ((r2 _ (by decide)).trans ((r1 _).trans n)) nx fit
  by_cases over : ¬product m a < 2^64
  · rw [ite_eq_left over] at r
    simp only [ite_eq_right over]
    obtain ⟨_,tail,done⟩ := close4 he ha r (overflow bad (fun ok => over ok.2))
    exact ⟨_,[],pre.1 (w2.1 (w3.1 tail)),done,fun l => (over l.valid.2.1.2).elim⟩
  have fits := not_not.mp over
  rw [ite_eq_right over] at r
  simp only [ite_eq_left fits]
  obtain ⟨_,log,tail,done,hist⟩ := runRange he ha r ⟨bad,fit,fits⟩
    ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans ((r1 _).trans n)))
    ((r3 _ (by decide)).trans nx)
    ((r3 _ (by decide)).trans ((r2 _ (by decide)).trans ((r1 _).trans ct)))
  exact ⟨_,log,pre.1 (w2.1 (w3.1 tail)),done,hist⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
