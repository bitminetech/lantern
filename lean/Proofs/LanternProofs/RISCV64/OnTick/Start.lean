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
def startLog (e : Env) (a : Args) := [rwEvent e 0 false (loc a 53) 8, rwEvent e 4 false (loc a 2) 8, rwEvent e 8 false (loc a 1) 8, rwEvent e 12 false (loc a 52) 8, quiet e 16]

theorem runStart (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 0 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g10 : s.reg 10 = addr a.store)
    (g11 : s.reg 11 = addr a.time)
    (g12 : s.reg 12 = addr a.verdict) :
    ∃ v t, Ready e a.preset (if w 53 < w 2 then 184 else 20) v t ∧
      Segment e u s v t (startLog e a) ∧
      Bank m a t.mem (w) ∧
      Held e t ∧
      t.mem = s.mem ∧
      t.reg 10 = addr a.store ∧
      t.reg 12 = addr a.verdict ∧
      t.reg 13 = addr (w 53) ∧
      t.reg 14 = addr (w 2) ∧
      t.reg 15 = addr (w 1) ∧
      t.reg 16 = addr (w 52) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : Bank m a s0.mem (w) := bank
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    13 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (loc a 53) (fit he (by decide)) (aligned he 53)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x0 : s4.reg 13 = addr (w 53) :=
    z0.value.trans (congrArg addr (show u64At s0.mem (loc a 53) = w 53 from b0.value _ (by decide)))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : Bank m a s4.mem (w) := by rw [m0]; exact b0
  obtain ⟨u8,s8,h8,p4,z4⟩ := load8 h4 (by decide) (by decide)
    14 (by decide) 10 16 (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (loc a 2) (fit he (by decide)) (aligned he 2)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [z0.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 16).symm)
  have x4 : s8.reg 14 = addr (w 2) :=
    z4.value.trans (congrArg addr (show u64At s4.mem (loc a 2) = w 2 from b4.value _ (by decide)))
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : Bank m a s8.mem (w) := by rw [m4]; exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := load8 h8 (by decide) (by decide)
    15 (by decide) 10 8 (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (loc a 1) (fit he (by decide)) (aligned he 1)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [z4.other 10 (by decide),z0.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 8).symm)
  have x8 : s12.reg 15 = addr (w 1) :=
    z8.value.trans (congrArg addr (show u64At s8.mem (loc a 1) = w 1 from b8.value _ (by decide)))
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : Bank m a s12.mem (w) := by rw [m8]; exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := load8 h12 (by decide) (by decide)
    16 (by decide) 10 416 (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (loc a 52) (fit he (by decide)) (aligned he 52)
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q (Lantern.Proofs.OnTick.read he (by decide) hq))
    (by rw [z8.other 10 (by decide),z4.other 10 (by decide),z0.other 10 (by decide),g10];exact (BitVec.ofNat_add _ 416).symm)
  have x12 : s16.reg 16 = addr (w 52) :=
    z12.value.trans (congrArg addr (show u64At s12.mem (loc a 52) = w 52 from b12.value _ (by decide)))
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : Bank m a s16.mem (w) := by rw [m12]; exact b12
  obtain ⟨u20,s20,h20,p16,m16,r16⟩ := jump16 h16 (w 53 < w 2)
    (by rw [z12.other 13 (by decide),z8.other 13 (by decide),z4.other 13 (by decide),x0,z12.other 14 (by decide),z8.other 14 (by decide),x4,val (bound (i:=53) bank (by decide)),val (bound (i:=2) bank (by decide))])
  have k20 : Held e s20 := fun d hd ne => (r16 _).trans (k16 d hd ne)
  have b20 : Bank m a s20.mem (w) := by rw [m16]; exact b16
  exact ⟨_,
    _,
    h20,
    ((((p0.join p4).join p8).join p12).join p16),
    b20,
    k20,
    by rw [m16,m12,m8,m4,m0],
    (by rw [r16 10, z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r16 12, z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), z0.other 12 (by decide), g12]),
    (by rw [r16 13, z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), x0]),
    (by rw [r16 14, z12.other 14 (by decide), z8.other 14 (by decide), x4]),
    (by rw [r16 15, z12.other 15 (by decide), x8]),
    (by rw [r16 16, x12])⟩

end Lantern.Proofs.RISCV64.OnTick
