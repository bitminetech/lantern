import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Lift


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

theorem named (e : Setup) (p : Lantern.Reference.Address)
    (known : p = e.layout.seed ∨ p = e.layout.key ∨ p = e.layout.find ∨
      p = e.layout.mix ∨ p = e.layout.short ∨ p = e.layout.crypto .riscv64) :
    e.env.calleeName p ∈ spec.callees := by
  change e.layout.names .riscv64 p ∈ _
  unfold Layout.names
  split_ifs <;> first | decide | tauto

theorem seedNames (e : Setup) (u : SailMachine) (s : CPU) (l : List Event)
    (h : ∀ c ∈ calls (seedEnv e.layout e.pr u s).toEnv l, c ∈ GetSeed.spec.callees) :
    ∀ c ∈ calls e.env l, c ∈ spec.callees := by
  intro c hc
  obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp hc
  cases hp : x.target with
  | none => simp [hp] at eq
  | some p =>
    rw [hp,Option.map_some,Option.some.injEq] at eq
    rw [← eq]
    apply named
    have seen := h ((seedEnv e.layout e.pr u s).calleeName p)
      (List.mem_filterMap.mpr ⟨x,hx,by rw [hp];rfl⟩)
    change (if p == e.layout.mix then "lantern_get_randao_mix" else if p == e.layout.short then
      "lantern_sha256_short" else if p == e.layout.crypto .riscv64 then "crypto_sha256" else "") ∈
      GetSeed.spec.callees at seen
    by_contra no
    simp only [not_or] at no
    simp [no.2.2.2.1,no.2.2.2.2.1,no.2.2.2.2.2,GetSeed.spec] at seen

theorem SeedReceipt.safe (ha : Admitted e m a)
    {l : List Event} (h : SeedReceipt e a u s v t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (seedEnv e.layout e.pr u s).toEnv _ h.child.sp
    (by change 736 ≤ 736;decide) ?_ (seedAccess a (area e) s.mem) ?_ ?_ ?_ ?_
  · exact fun _ hp => hp
  · exact g.reads
  · exact g.writes
  · exact g.stack
  · exact seedNames _ u s l g.calls

theorem KeyReceipt.safe (ha : Admitted e m a) (he : Entry m a)
    {l : List Event} (h : KeyReceipt e m a u s v t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (keyEnv e.layout e.pr u s) _ h.child.sp
    (by change 0 ≤ 736;decide) ?_ (keyAccess he (area e)) ?_ ?_ ?_ ?_
  · exact (keyExtent ha).2
  · exact g.reads
  · exact g.writes
  · exact Nat.le_trans g.stack (by change 0 ≤ 736;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

theorem FindReceipt.safe (ha : Admitted e m a) (hc : Cache m a)
    {l : List Event} (h : FindReceipt e a u s v t l) : Safe e a l := by
  have g := h.guarantees
  refine liftSafety ha (findEnv e.layout u s) _ h.child.sp
    (by change 0 ≤ 736;decide) ?_ (findAccess hc (area e)) ?_ ?_ ?_ ?_
  · exact (findExtent ha).2
  · exact g.reads
  · exact g.writes
  · exact Nat.le_trans g.stack (by change 0 ≤ 736;decide)
  · intro c hc'
    have hmem : c ∈ ([] : List String) := g.calls c hc'
    exact (List.not_mem_nil hmem).elim

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
