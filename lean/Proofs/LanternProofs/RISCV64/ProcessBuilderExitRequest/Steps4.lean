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

theorem stepKeyNext (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyNext idx k)) (hs : Here e m a u s (.keyNext idx k)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyNext idx k)) ∧
      Segment e u s v t (blockLog e a (.keyNext idx k)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runKeyNext ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(k+4 ≠ 48) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepBeginAddress (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginAddress idx)) (hs : Here e m a u s (.beginAddress idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginAddress idx)) ∧
      Segment e u s v t (blockLog e a (.beginAddress idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16,r17⟩ := runBeginAddress ha he hp orig h keep g10 g11 g12 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16,r17⟩

theorem stepOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc)) (hs : Here e m a u s (.owner false idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner false idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.owner false idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runOwner ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a false pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepPayCredit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.credit true idx pos acc)) (hs : Here e m a u s (.credit true idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.credit true idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.credit true idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runPayCredit ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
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

theorem stepValid (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.valid)) (hs : Here e m a u s (.valid)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.valid)) ∧
      Segment e u s v t (blockLog e a (.valid)) := by
  obtain ⟨h,orig,keep,g14⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10⟩ := runValid ha he hp h keep g14
  rw [orig] at mem
  obtain ⟨fr,data⟩ := unchanged he mem
  exact ⟨v,t,⟨ht,held,fr,r10,data⟩,p⟩


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
