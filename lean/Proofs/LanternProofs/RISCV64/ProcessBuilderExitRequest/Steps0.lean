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

theorem stepInit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.init)) (hs : Here e m a u s (.init)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.init)) ∧
      Segment e u s v t (blockLog e a (.init)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16⟩ := runInit ha he hp orig h keep g10 g11 g12 g14
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16⟩

theorem stepHit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.hit idx)) (hs : Here e m a u s (.hit idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.hit idx)) ∧
      Segment e u s v t (blockLog e a (.hit idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16⟩ := runHit ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16⟩

theorem stepAddressAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.addressAt idx k)) (hs : Here e m a u s (.addressAt idx k)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.addressAt idx k)) ∧
      Segment e u s v t (blockLog e a (.addressAt idx k)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16,r17⟩ := runAddressAt ha he hp orig h keep g10 g11 g12 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(byte a idx k ≠ source a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16,r17⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩

theorem stepCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit false idx pos acc)) (hs : Here e m a u s (.credit false idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit false idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.credit false idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runCredit ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩

theorem stepPayBump (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.bump true idx pos acc)) (hs : Here e m a u s (.bump true idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.bump true idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.bump true idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runPayBump ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(pos+1 ≠ length a) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r12,r14,r15,r17⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepInvalid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.invalid)) (hs : Here e m a u s (.invalid)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.invalid)) ∧
      Segment e u s v t (blockLog e a (.invalid)) := by
  obtain ⟨h,orig,keep,g14⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10⟩ := runInvalid ha he hp orig h keep g14
  rw [orig] at mem
  obtain ⟨fr,data⟩ := overflow he mem
  exact ⟨v,t,⟨ht,held,fr,r10,data⟩,p⟩


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
