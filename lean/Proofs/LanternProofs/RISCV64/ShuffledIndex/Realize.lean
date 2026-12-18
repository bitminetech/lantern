import LanternProofs.RISCV64.ShuffledIndex.History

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

theorem pack {l : List Event} {f : CPU}
    (res : result m a (f.reg 10).toNat f.mem)
    (frame : ∀ q, ¬Writable a q → ¬stack e q → f.mem q = m q)
    (acc : ∀ w q, q ∈ dataBytes e w l → allowed a w q)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees)
    (peak : stackUse e l ≤ 800)
    (count : l.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (acc true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,names,peak,count,rfl⟩
  exact fun q hq => (show Readable a q ∨ Writable a q from acc false q hq).imp id Or.inl


open EthLib.Consensus.Shuffle
theorem traceBounds {l : List Event} {seed : Seed} {x : Nat}
    (he : Entry m a) (ha : admitted e m a) (tr : trace e a x n seed l) :
    Safe e a l ∧ l.length ≤ stepBound m a := by
  have pre := prefixSafe he ha
  have long : Safe e a (longGuard e a) :=
    pre.join (((quietSafe ha 64).join (quietSafe ha 68)).join (quietSafe ha 72))
  unfold trace at tr
  split at tr
  · split at tr
    · obtain ⟨tail,hist,rfl⟩ := tr
      refine ⟨((long.join (seedSafe he ha)).join (hist.safe he ha)).join (endingSafe he ha),?_⟩
      have := hist.length
      simp only [List.length_append,stepBound,show (longGuard e a).length = 19 by rfl,
        show (seedEvents e a).length = 10 by rfl,show (ending e a).length = 17 by rfl]
      omega
    · subst l
      exact ⟨long.join (errorSafe he ha),Nat.le_trans (by decide : 33 ≤ 90) (Nat.le_add_right _ _)⟩
  · subst l
    exact ⟨pre.join (errorSafe he ha),Nat.le_trans (by decide : 30 ≤ 90) (Nat.le_add_right _ _)⟩

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨f,l,w,⟨ret,ra,res,frame⟩,tr⟩ := runAll he ha
  obtain ⟨safe,total⟩ := traceBounds he ha tr
  exact ⟨f,_,w,pack res frame safe.access safe.names (stackUse_le_of_all e _ 800 safe.low) total,
    ret,ra,w.platform⟩

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change admitted e m a at ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,ha.1.exec.symm ▸ w,rfl⟩,?_⟩
  rintro ⟨u',s'⟩ run ⟨l',w',rfl⟩
  have eq := Walk.unique w (ha.1.exec ▸ w')
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨g,r⟩


end Lantern.Proofs.RISCV64.ShuffledIndex
