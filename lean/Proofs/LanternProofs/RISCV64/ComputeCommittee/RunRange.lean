import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.RunSize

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


theorem runRange (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 96) (g : Good m a)
    (n : s.reg 5 = addr (len m a)) (ix : s.reg 6 = addr (next m a)) (ct : s.reg 7 = addr (u64At m a.count)) :
    ∃ f : Final, ∃ log, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (afterDivide e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_, _,b,d,n1,first,last⟩ := divide h g n ix ct

  obtain ⟨_,_,r0,w0,m0,r1⟩ := jump112 b.toReady (Lantern.Reference.ComputeCommittee.start m a = stop m a) (by
    rw [first,last,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (bound g).1,Nat.mod_eq_of_lt (bound g).2])
  have r := b.carry r0 m0 (fun d _ => r1 d)
  have pre := d.join w0
  unfold afterDivide
  by_cases same : Lantern.Reference.ComputeCommittee.start m a = stop m a
  · rw [ite_eq_left same] at r
    simp only [ite_eq_left same]
    obtain ⟨_,log,tail,done,hist⟩ := runSize he ha r (validRange g (.inl same))
      ((r1 _).trans first) ((r1 _).trans last)
    exact ⟨_,log,pre.1 tail,done,hist⟩
  rw [ite_eq_right same] at r
  simp only [ite_eq_right same,afterRange]

  obtain ⟨_,_,s0,w1,m1,r2⟩ := jump116 r.toReady (len m a < stop m a) (by
    rw [r1,r1,n1,last,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show len m a < 2^64 from GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (bound g).2])
  have s := r.carry s0 m1 (fun d _ => r2 d)
  by_cases bad : len m a < stop m a
  · rw [ite_eq_left bad] at s
    simp only [ite_eq_left bad]
    have err := outOfRange g same bad
    obtain ⟨_,tail,done⟩ := close5 he ha s err
    exact ⟨_,[],pre.1 (w1.1 tail),done,fun l => (l.valid.2.2 ⟨lt_of_le_of_ne (order m a) same,bad⟩).elim⟩
  · rw [ite_eq_right bad] at s
    simp only [ite_eq_right bad]
    obtain ⟨_,log,tail,done,hist⟩ := runSize he ha s (validRange g (.inr (Nat.le_of_not_lt bad)))
      ((r2 _).trans ((r1 _).trans first)) ((r2 _).trans ((r1 _).trans last))
    exact ⟨_,log,pre.1 (w1.1 tail),done,hist⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
