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

theorem stepBeginKey (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginKey idx)) (hs : Here e m a u s (.beginKey idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginKey idx)) ∧
      Segment e u s v t (blockLog e a (.beginKey idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runBeginKey ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepCheckDeposit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkDeposit idx)) (hs : Here e m a u s (.checkDeposit idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkDeposit idx)) ∧
      Segment e u s v t (blockLog e a (.checkDeposit idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16⟩ := runCheckDeposit ha he hp orig h keep g10 g11 g12 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬active a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩

theorem stepBeginQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginQueue idx)) (hs : Here e m a u s (.beginQueue idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginQueue idx)) ∧
      Segment e u s v t (blockLog e a (.beginQueue idx)) := by
  obtain ⟨h,orig,keep,g10,g12,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runBeginQueue ha he hp orig h keep g10 g12 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepBeginPay (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.beginPay idx acc)) (hs : Here e m a u s (.beginPay idx acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.beginPay idx acc)) ∧
      Segment e u s v t (blockLog e a (.beginPay idx acc)) := by
  obtain ⟨h,orig,keep,g10,g12,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runBeginPay ha he hp orig h keep g10 g12 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepEpochAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.epochAt idx)) (hs : Here e m a u s (.epochAt idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.epochAt idx)) ∧
      Segment e u s v t (blockLog e a (.epochAt idx)) := by
  obtain ⟨h,orig,keep,g10,g12,g14,g15⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r14,r15,r5⟩ := runEpochAt ha he hp orig h keep g10 g12 g14 g15
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    unfold cap at test
    rw [ite_eq_right (Nat.not_le_of_gt test)] at ht
    exact ⟨ht,mem.trans orig,held,r14,r15,r5⟩
  · rename_i test
    unfold cap at test
    rw [ite_eq_left (Nat.le_of_not_lt test)] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
