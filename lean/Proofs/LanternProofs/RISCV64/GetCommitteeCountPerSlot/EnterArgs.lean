import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Enter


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

def beginLog (e : Setup) (a : Args) : List Event :=
  saveLog e ++ [quiet e 24,
    quiet e 26,
    quiet e 28,
    quiet e 30,
    quiet e 32] ++ capacityLog e a

theorem beginCount (ha : Admitted e m a) (he : Entry m a) :
    ∃ v t, Ready e (if a.room < required m a then shortPC e else (beforeCopy e 34)) v t ∧
      Segment e e.sail e.cpu v t (beginLog e a) ∧
      Before (stack e.env) m t.mem ∧ Secured e t ∧ Anchor e a t := by
  obtain ⟨u0,s0,h0,l0,b0,sp0,keep⟩ := saveFrame ha
  obtain ⟨u1,s1,h1,l1,r1⟩ := exec24 ha h0 sp0
  have sp1 := (r1.other 2 (by decide)).trans sp0
  obtain ⟨u2,s2,h2,l2,r2⟩ := exec26 ha h1 sp1
  have sp2 := (r2.other 2 (by decide)).trans sp1
  obtain ⟨u3,s3,h3,l3,r3⟩ := exec28 ha h2 sp2
  have sp3 := (r3.other 2 (by decide)).trans sp2
  obtain ⟨u4,s4,h4,l4,r4⟩ := exec30 ha h3 sp3
  have sp4 := (r4.other 2 (by decide)).trans sp3
  obtain ⟨u5,s5,h5,l5,r5⟩ := exec32 ha h4 sp4
  have sp5 := (r5.other 2 (by decide)).trans sp4
  have arg0 : e.cpu.reg 10 = addr a.state :=
    ha.entry.argRegs 0 (by change 0 < 5;decide)
  have arg1 : e.cpu.reg 11 = addr a.epoch :=
    ha.entry.argRegs 1 (by change 1 < 5;decide)
  have arg2 : e.cpu.reg 12 = addr a.cache :=
    ha.entry.argRegs 2 (by change 2 < 5;decide)
  have arg3 : e.cpu.reg 13 = addr a.scratch :=
    ha.entry.argRegs 3 (by change 3 < 5;decide)
  have arg4 : e.cpu.reg 14 = addr a.out :=
    ha.entry.argRegs 4 (by change 4 < 5;decide)
  have anchor : Anchor e a s5 := by
    refine ⟨sp5,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [r5.other 9 (by decide),r4.other 9 (by decide),r3.other 9 (by decide),r2.other 9 (by decide),r1.value,keep 10 (by decide),arg0]
    · rw [r5.other 18 (by decide),r4.other 18 (by decide),r3.other 18 (by decide),r2.value,r1.other 11 (by decide),keep 11 (by decide),arg1]
    · rw [r5.other 22 (by decide),r4.other 22 (by decide),r3.value,r2.other 12 (by decide),r1.other 12 (by decide),keep 12 (by decide),arg2]
    · rw [r5.value,r4.other 14 (by decide),r3.other 14 (by decide),r2.other 14 (by decide),r1.other 14 (by decide),keep 14 (by decide),arg4]
    · rw [r5.other 3 (by decide),r4.other 3 (by decide),r3.other 3 (by decide),r2.other 3 (by decide),r1.other 3 (by decide),keep 3 (by decide)]
    · rw [r5.other 4 (by decide),r4.other 4 (by decide),r3.other 4 (by decide),r2.other 4 (by decide),r1.other 4 (by decide),keep 4 (by decide)]
    · rw [r5.other 8 (by decide),r4.other 8 (by decide),r3.other 8 (by decide),r2.other 8 (by decide),r1.other 8 (by decide),keep 8 (by decide)]
    · rw [r5.other 27 (by decide),r4.other 27 (by decide),r3.other 27 (by decide),r2.other 27 (by decide),r1.other 27 (by decide),keep 27 (by decide)]
  have scratch : s5.reg 19 = addr a.scratch := by
    rw [r5.other 19 (by decide),r4.value,r3.other 13 (by decide),r2.other 13 (by decide),r1.other 13 (by decide),keep 13 (by decide),arg3]
  have mem : s5.mem = s0.mem := by rw [r5.mem,r4.mem,r3.mem,r2.mem,r1.mem]
  have before : Before (stack e.env) m s5.mem := by rw [mem];exact b0.before
  obtain ⟨v,t,ht,l6,mt,at'⟩ := capacity ha he h5 anchor before scratch
  refine ⟨_, _,ht,(l0.join ((((l1.join l2).join l3).join l4).join l5)).join l6,?_,?_,at'⟩
  · rw [mt];exact before
  · unfold Secured;rw [mt,mem];exact fun j hj => b0.word j (Nat.zero_le _) hj

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
