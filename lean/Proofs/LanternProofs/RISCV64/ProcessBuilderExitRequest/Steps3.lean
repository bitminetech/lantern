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

theorem stepKeyAt (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.keyAt idx k)) (hs : Here e m a u s (.keyAt idx k)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.keyAt idx k)) ∧
      Segment e u s v t (blockLog e a (.keyAt idx k)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runKeyAt ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(key a idx k ≠ want a k) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16⟩

theorem stepCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx)) (hs : Here e m a u s (.checkExit idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.checkExit idx)) ∧
      Segment e u s v t (blockLog e a (.checkExit idx)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g14,g15,g16⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r14,r15,r16⟩ := runCheckExit ha he hp orig h keep g10 g11 g12 g14 g15 g16
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(¬far a idx) from fun h => h test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r14,r15,r16⟩
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r14⟩

theorem stepQueue (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc)) (hs : Here e m a u s (.queue idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.queue idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.queue idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runQueue ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_left test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r12,r14,r15,r16,r17⟩
  · rename_i test
    rw [ite_eq_right test] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc)) (hs : Here e m a u s (.owner true idx pos acc)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.owner true idx pos acc)) ∧
      Segment e u s v t (blockLog e a (.owner true idx pos acc)) := by
  obtain ⟨h,orig,keep,g10,g11,g12,g13,g14,g15,g16,g17⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r10,r11,r12,r13,r14,r15,r16,r17⟩ := runPayOwner ha he hp orig h keep g10 g11 g12 g13 g14 g15 g16 g17
  refine ⟨v,t,?_,p⟩
  simp only [Lantern.Proofs.ProcessBuilderExitRequest.next,ite_true,Bool.false_eq_true,ite_false]
  split
  · rename_i test
    rw [ite_eq_right (show ¬(idx ≠ (item a true pos).builderIndex.toNat) from fun h => h test.symm)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩
  · rename_i test
    rw [ite_eq_left (Ne.symm test)] at ht
    exact ⟨ht,mem.trans orig,held,r10,r11,r12,r13,r14,r15,r16,r17⟩

theorem stepWrite (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.write idx)) (hs : Here e m a u s (.write idx)) :
    ∃ v t, Here e m a v t (Lantern.Proofs.ProcessBuilderExitRequest.next a (.write idx)) ∧
      Segment e u s v t (blockLog e a (.write idx)) := by
  obtain ⟨h,orig,keep,g14,g15,g5⟩ := hs
  obtain ⟨v,t,ht,p,mem,held,r14⟩ := runWrite ha he hp orig h keep g14 g15 g5
  rw [orig] at mem
  obtain ⟨w,b,hb,pb,wb,kb,ret⟩ := runValid ha he True.intro ht held r14
  obtain ⟨fr,data⟩ := updateState he hp mem wb
  exact ⟨w,b,⟨hb,kb,fr,ret,data⟩,p.join pb⟩


end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
