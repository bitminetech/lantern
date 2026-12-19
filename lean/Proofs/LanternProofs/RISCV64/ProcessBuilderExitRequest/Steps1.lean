import LanternProofs.ProcessBuilderExitRequest.Stored
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Logs
noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


variable {path : Tape} {pos acc : Nat}

theorem stepSearch (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.search idx)) (hs : Here e m a u s (.search idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.search idx)) ∧
      Segment e u s v t (blockLog e a (.search idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16⟩ := runSearch ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16⟩

theorem stepAdvance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.advance idx)) (hs : Here e m a u s (.advance idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.advance idx)) ∧
      Segment e u s v t (blockLog e a (.advance idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16⟩ := runAdvance ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16⟩

theorem stepAddressNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressNext idx k)) (hs : Here e m a u s (.addressNext idx k)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressNext idx k)) ∧
      Segment e u s v t (blockLog e a (.addressNext idx k)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16,r17⟩ := runAddressNext ha he hp orig h keep g10 g11 g12 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+1 ≠ 20) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r12,r14,r15,r16⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16,r17⟩

theorem stepBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump false idx pos acc)) (hs : Here e m a u s (.bump false idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump false idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.bump false idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runBump ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepBalance (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.balance idx acc)) (hs : Here e m a u s (.balance idx acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.balance idx acc)) ∧
      Segment e u s v t (blockLog e a (.balance idx acc)) := by
  obtain ⟨h,orig,keep,g10,g12,g14,g15,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r12,r14,r15⟩ := runBalance ha he hp orig h keep g10 g12 g14 g15 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(acc ≠ 0) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r12,r14,r15⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
