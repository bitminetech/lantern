import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def finalLog (e : Env) (a : Args) := [rwEvent e 128 false (loc a 8) 8, rwEvent e 132 false (loc a 18) 8, quiet e 136]

theorem runFinal (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 128 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store) :
    ∃ v t, Ready e a.preset (if w 18 ≤ w 8 then 176 else 140) v t ∧
      Segment e u s v t (finalLog e a) ∧
      Bank m a t.mem (w) ∧
      Held e t ∧
      t.reg 10 = addr a.store ∧
      t.reg 14 = addr (w 18) := by
  let s128 := s
  have h128 : Ready e a.preset 128 u s128 := h
  have k128 : Held e s128 := keep
  have b128 : Bank m a s128.mem (w) := bank
  obtain ⟨u132,s132,h132,p128,z128⟩ := load8 h128 (by decide) (by decide)
    13 (by decide) 10 64 (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (loc a 8) (fit he (by decide)) (aligned he 8)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [g10];exact (BitVec.ofNat_add _ 64).symm)
  have x128 : s132.reg 13 = addr (w 8) :=
    z128.value.trans (congrArg addr (show u64At s128.mem (loc a 8) = w 8 from b128.value _ (by decide)))
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : Bank m a s132.mem (w) := by rw [m128]; exact b128
  obtain ⟨u136,s136,h136,p132,z132⟩ := load8 h132 (by decide) (by decide)
    14 (by decide) 10 144 (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (loc a 18) (fit he (by decide)) (aligned he 18)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [z128.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 144).symm)
  have x132 : s136.reg 14 = addr (w 18) :=
    z132.value.trans (congrArg addr (show u64At s132.mem (loc a 18) = w 18 from b132.value _ (by decide)))
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : Bank m a s136.mem (w) := by rw [m132]; exact b132
  obtain ⟨u140,s140,h140,p136,m136,r136⟩ := jump136 h136 (w 18 ≤ w 8)
    (by rw [z132.other 13 (by decide),x128,x132,val (bound (i:=8) bank (by decide)),val (bound (i:=18) bank (by decide))])
  have k140 : Held e s140 := fun d hd ne => (r136 _).trans (k136 d hd ne)
  have b140 : Bank m a s140.mem (w) := by rw [m136]; exact b136
  exact ⟨_,
    _,
    h140,
    ((p128.join p132).join p136),
    b140,
    k140,
    (by rw [r136 10, z132.other 10 (by decide), z128.other 10 (by decide), g10]),
    (by rw [r136 14, x132])⟩

end Lantern.Proofs.RISCV64.OnTick
