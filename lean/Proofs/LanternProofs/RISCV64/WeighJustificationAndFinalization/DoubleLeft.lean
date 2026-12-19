import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def doubleleftLog (e : Env) (a : Args) : List Event := [
    rwEvent e 0 false (a.prevPtr) 8,
    quiet e 4,
    quiet e 8,
    quiet e 12,
    quiet e 16]


theorem runDoubleLeft (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g12 : s.reg 12 = addr (a.prevPtr))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.left.toNat+a.left.toNat) then 600 else 20) v t ∧
      Segment e u s v t (doubleleftLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.totalPtr) ∧
      t.reg 12 = addr (a.left.toNat) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 5 = addr ((a.left.toNat+a.left.toNat)) := by
  let s0 := s
  have h0 : Ready e a.preset 0 u s0 := h
  have k0 : Held e s0 := keep
  have b0 : s0.mem = s.mem := rfl
  obtain ⟨u4,s4,h4,p0,z0⟩ := load8 h0 (by decide) (by decide)
    12 (by decide) 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode0 a.preset _ h0.board) (a.prevPtr) (prevSpan he).fit (prevSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((prevSpan he).rd q hq))
    (by rw [g12];apply plusAddr (y:=0);omega)
  have x0 : s4.reg 12 = addr (a.left.toNat) :=
    z0.value.trans (congrArg addr (show readLE s0.mem (a.prevPtr) 8 = a.left.toNat from by rw [b0,orig];exact he.left))
  have m0 := z0.mem
  have k4 := k0.put z0 (by unfold Guard;decide)
  have b4 : s4.mem = s.mem := by rw [m0]
  obtain ⟨u8,s8,h8,p4,z4⟩ := writeReg h4 (by decide) (by decide) (addi 5 12 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode4 a.preset _ h4.board) (lantern_store_size.retireAddi _ _ h4.agree h4.board 5 12 0) rfl 5 (by decide)
    (s4.reg 12 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h4.pc,h4.sp,rfl,rfl⟩)
  have x4 : s8.reg 5 = addr (a.left.toNat) := by rw [z4.value,x0];exact BitVec.add_zero _
  have m4 := z4.mem
  have k8 := k4.put z4 (by unfold Guard;decide)
  have b8 : s8.mem = s.mem := by rw [m4];exact b4
  obtain ⟨u12,s12,h12,p8,z8⟩ := writeReg h8 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode8 a.preset _ h8.board) (lantern_store_size.retireAddi _ _ h8.agree h8.board 7 5 0) rfl 7 (by decide)
    (s8.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h8.pc,h8.sp,rfl,rfl⟩)
  have x8 : s12.reg 7 = addr (a.left.toNat) := by rw [z8.value,x4];exact BitVec.add_zero _
  have m8 := z8.mem
  have k12 := k8.put z8 (by unfold Guard;decide)
  have b12 : s12.mem = s.mem := by rw [m8];exact b8
  obtain ⟨u16,s16,h16,p12,z12⟩ := writeReg h12 (by decide) (by decide) (alu 5 5 12 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode12 a.preset _ h12.board) (lantern_store_size.retireAdd _ _ h12.agree h12.board 5 5 12) rfl 5 (by decide)
    (s12.reg 5 + s12.reg 12) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h12.pc,h12.sp,rfl,rfl⟩)
  have x12 : s16.reg 5 = addr ((a.left.toNat+a.left.toNat)) := by rw [z12.value,z8.other 5 (by decide),x4,z8.other 12 (by decide),z4.other 12 (by decide),x0];exact plusAddr (a.left.toNat) (a.left.toNat) ((a.left.toNat+a.left.toNat)) (by rfl)
  have m12 := z12.mem
  have k16 := k12.put z12 (by unfold Guard;decide)
  have b16 : s16.mem = s.mem := by rw [m12];exact b12
  obtain ⟨u20,s20,h20,p16,m16,r16⟩ := jump16 h16 (2^64 ≤ (a.left.toNat+a.left.toNat)) (by rw [x12,z12.other 7 (by decide),x8];exact carry _ _ a.left.toNat_lt a.left.toNat_lt)
  have k20 : Held e s20 := fun d hd ne => (r16 _).trans (k16 d hd ne)
  have b20 : s20.mem = s.mem := by rw [m16];exact b16
  exact ⟨_,
    _,
    h20,
    ((((p0.join p4).join p8).join p12).join p16),
    b20,
    k20,
    (by rw [r16 10, z12.other 10 (by decide), z8.other 10 (by decide), z4.other 10 (by decide), z0.other 10 (by decide), g10]),
    (by rw [r16 11, z12.other 11 (by decide), z8.other 11 (by decide), z4.other 11 (by decide), z0.other 11 (by decide), g11]),
    (by rw [r16 12, z12.other 12 (by decide), z8.other 12 (by decide), z4.other 12 (by decide), x0]),
    (by rw [r16 13, z12.other 13 (by decide), z8.other 13 (by decide), z4.other 13 (by decide), z0.other 13 (by decide), g13]),
    (by rw [r16 14, z12.other 14 (by decide), z8.other 14 (by decide), z4.other 14 (by decide), z0.other 14 (by decide), g14]),
    (by rw [r16 5, x12])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
