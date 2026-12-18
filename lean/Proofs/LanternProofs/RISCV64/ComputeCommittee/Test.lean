import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Stage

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


theorem Loop.carry (h : Loop e m a u s i j) (ht : Ready e a.preset k v t) (mem : t.mem = s.mem)
    (reg : ∀ d, t.reg d = s.reg d) : Loop e m a v t k j := by
  refine ⟨ht,by rw [mem];exact h.savedData,by rw [mem];exact h.frame,fun d hd => (reg d).trans (h.held d hd),
    by rw [mem];exact h.count,by rw [mem];exact h.list,(reg _).trans h.input,(reg _).trans h.seed,
    (reg _).trans h.work,(reg _).trans h.cursor,(reg _).trans h.last,(reg _).trans h.dest⟩

theorem checkLoop (l : Layout m a) (hi : j ≤ width m a) (h : Loop e m a u s 156 j) :
    ∃ v t, Loop e m a v t (if j = width m a then 228 else 160) j ∧ Segment e u s v t [quiet e 156] := by
  have g : Good m a := ⟨l.valid.1,l.valid.2.1⟩
  obtain ⟨v,t,ht,w,mm,r⟩ := jump156 h.toReady (j = width m a) (by
    rw [h.last,h.cursor,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound g).2,
      Nat.mod_eq_of_lt (curLt g hi)]
    exact curDone hi)
  exact ⟨_,_,h.carry ht mm r,w⟩

theorem checked (h : Loop e m a u s 192 j) (ok : s.reg 10 = 0#64)
    (value : u64At s.mem (low e+16) = selected m a j) :
    ∃ v t, Loop e m a v t 196 j ∧ u64At t.mem (low e+16) = selected m a j ∧ Segment e u s v t [quiet e 192] := by
  obtain ⟨v,t,ht,w,mm,r⟩ := jump192 h.toReady False (by rw [ok];simp [CPU.reg])
  exact ⟨_,_,h.carry ht mm r,by rw [mm];exact value,w⟩

end Lantern.Proofs.RISCV64.ComputeCommittee
