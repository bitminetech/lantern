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
def justLog (e : Env) (a : Args) := [rwEvent e 80 false (loc a 3) 8, rwEvent e 84 false (loc a 13) 8, quiet e 88]

theorem runJust (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 80 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store) :
    ∃ v t, Ready e a.preset (if w 13 ≤ w 3 then 128 else 92) v t ∧
      Segment e u s v t (justLog e a) ∧
      Bank m a t.mem (w) ∧
      Held e t ∧
      t.reg 10 = addr a.store ∧
      t.reg 14 = addr (w 13) := by
  let s80 := s
  have h80 : Ready e a.preset 80 u s80 := h
  have k80 : Held e s80 := keep
  have b80 : Bank m a s80.mem (w) := bank
  obtain ⟨u84,s84,h84,p80,z80⟩ := load8 h80 (by decide) (by decide)
    13 (by decide) 10 24 (by generalize a.preset = pr; cases pr <;> decide) (decode80 a.preset _ h80.board) (loc a 3) (fit he (by decide)) (aligned he 3)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [g10];exact (BitVec.ofNat_add _ 24).symm)
  have x80 : s84.reg 13 = addr (w 3) :=
    z80.value.trans (congrArg addr (show u64At s80.mem (loc a 3) = w 3 from b80.value _ (by decide)))
  have m80 := z80.mem
  have k84 := k80.put z80 (by unfold Guard;decide)
  have b84 : Bank m a s84.mem (w) := by rw [m80]; exact b80
  obtain ⟨u88,s88,h88,p84,z84⟩ := load8 h84 (by decide) (by decide)
    14 (by decide) 10 104 (by generalize a.preset = pr; cases pr <;> decide) (decode84 a.preset _ h84.board) (loc a 13) (fit he (by decide)) (aligned he 13)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [z80.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 104).symm)
  have x84 : s88.reg 14 = addr (w 13) :=
    z84.value.trans (congrArg addr (show u64At s84.mem (loc a 13) = w 13 from b84.value _ (by decide)))
  have m84 := z84.mem
  have k88 := k84.put z84 (by unfold Guard;decide)
  have b88 : Bank m a s88.mem (w) := by rw [m84]; exact b84
  obtain ⟨u92,s92,h92,p88,m88,r88⟩ := jump88 h88 (w 13 ≤ w 3)
    (by rw [z84.other 13 (by decide),x80,x84,val (bound (i:=3) bank (by decide)),val (bound (i:=13) bank (by decide))])
  have k92 : Held e s92 := fun d hd ne => (r88 _).trans (k88 d hd ne)
  have b92 : Bank m a s92.mem (w) := by rw [m88]; exact b88
  exact ⟨_,
    _,
    h92,
    ((p80.join p84).join p88),
    b92,
    k92,
    (by rw [r88 10, z84.other 10 (by decide), z80.other 10 (by decide), g10]),
    (by rw [r88 14, x84])⟩

end Lantern.Proofs.RISCV64.OnTick
