import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Exit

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


def afterSize (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  (sizeLog e a) ++ (if 24+8*width m a ≤ a.outBytes then metadata e a ++ ((log ++ testEvents e) ++ exit0 e) else exit1 e)
def afterRange (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([quiet e 116]) ++ (if len m a < stop m a then exit5 e else afterSize e m a log)
def afterDivide (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  (([quiet e 96,quiet e 100,quiet e 104,quiet e 108]) ++ ([quiet e 112])) ++ (if Lantern.Reference.ComputeCommittee.start m a = stop m a then afterSize e m a log else afterRange e m a log)
def afterIndex (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([quiet e 88,quiet e 92]) ++ (if product m a < 2^64 then afterDivide e m a log else exit4 e)
def afterCount (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ([quiet e 80,quiet e 84]) ++ (if next m a < 2^64 then afterIndex e m a log else exit4 e)
def expected (e : Env) (m : Reference.Memory) (a : Args) (log : List Event) :=
  ((prefixEvents e a) ++ ([quiet e 76])) ++ (if u64At m a.count = 0 then exit5 e else afterCount e m a log)

def trace (e : Env) (m : Reference.Memory) (a : Args) (es : List Event) :=
  ∃ log, (Layout m a → History e m a (width m a) log) ∧ es = expected e m a log

theorem runSize (he : Entry m a) (ha : admitted e m a) (h : Base e m a u s 120) (valid : Valid m a)
    (st : s.reg 19 = addr (Lantern.Reference.ComputeCommittee.start m a)) (en : s.reg 20 = addr (stop m a)) :
    ∃ f : Final, ∃ log, Walk e.base (shaAddress e) e.textBytes u s f.sail f.cpu (afterSize e m a log) ∧ Completed e m a f ∧
      (Layout m a → History e m a (width m a) log) := by
  obtain ⟨_, _,b,w,first,last,sz⟩ := space he ha h valid st en
  unfold afterSize
  by_cases cap : 24+8*width m a ≤ a.outBytes
  · rw [ite_eq_right (Nat.not_lt_of_ge cap)] at b
    simp only [ite_eq_left cap]
    have l : Layout m a := ⟨he,valid,cap⟩
    obtain ⟨_, _,p,head⟩ := writeHeaders l ha b first last sz
    obtain ⟨_, _,log,r,loop,hist⟩ := members l ha p
    obtain ⟨_,tail,done⟩ := close0 l ha r
    exact ⟨_,log,w.1 (head.1 (loop.1 tail)),done,fun _ => hist⟩
  · rw [ite_eq_left (Nat.lt_of_not_ge cap)] at b
    simp only [ite_eq_right cap]
    obtain ⟨_,tail,done⟩ := close1 he ha b (.inr ⟨valid,cap,rfl⟩)
    exact ⟨_,[],w.1 tail,done,fun l => (cap l.enough).elim⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
