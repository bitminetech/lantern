import LanternProofs.RISCV64.ShuffledPermutation.History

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

theorem traceBounds {l : List Event} {seed : Seed}
    (he : Entry m a) (ha : admitted e m a) (tr : trace e a (total m a) seed l) :
    Safe e a l ∧ l.length ≤ stepBound m a := by
  have q := quietSafe ha
  have pre := prefixSafe he ha
  have first : Safe e a (guard1 e a) :=
    (pre.join ((q 76).join (q 80))).join (workSafe he ha)
  have second : Safe e a (guard2 e a) := first.join (outSafe he ha)
  have base : 120 ≤ stepBound m a := by unfold stepBound;omega
  unfold trace at tr
  split at tr
  · subst l;exact ⟨pre.join (badSafe he ha),Nat.le_trans (by decide : 33 ≤ 120) base⟩
  split at tr
  · subst l;exact ⟨first.join (shortSafe he ha),Nat.le_trans (by decide : 39 ≤ 120) base⟩
  split at tr
  · subst l;exact ⟨second.join (shortSafe he ha),Nat.le_trans (by decide : 43 ≤ 120) base⟩
  have layout : Layout m a (total m a) := ⟨he,rfl,by omega,by unfold Enough;omega⟩
  have start := second.join (headSafe he ha layout)
  split at tr
  · subst l;exact ⟨start.join (doneSafe he ha),Nat.le_trans (by decide : 47 ≤ 120) base⟩
  obtain ⟨tail,hist,rfl⟩ := tr
  obtain ⟨init,len⟩ := initBounds layout ha (Nat.le_refl _)
  obtain ⟨safe,bound⟩ := hist.bounds layout ha
  have ready := ((start.join (((q 132).join (q 136)).join (q 140))).join init).join (seedSafe he ha)
  refine ⟨(ready.join safe).join (((q 204).join (q 208)).join (doneSafe he ha)),?_⟩
  change _ ≤ 120 + 8*total m a + iterationBound (total m a)*rounds a.preset
  simp only [lead,List.length_append,show (startLog e a).length = 33 by rfl,
    show (seedEvents e a).length = 11 by rfl,show (ending e).length = 16 by rfl,List.length_cons,List.length_nil]
  omega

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


end Lantern.Proofs.RISCV64.ShuffledPermutation
