import LanternProofs.ParticipationMatching
import LanternProofs.GetUnslashedParticipatingIndices
import LanternProofs.RISCV64.GetUnslashedParticipatingIndices.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetUnslashedParticipatingIndices
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetUnslashedParticipatingIndices

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero)
open Lantern.Reference.ForkDataRoot (Wrote)

def initLog (e : Env) (a : Args) : List Event := [
    quiet e 104,
    rwEvent e 108 false (field a) 8,
    quiet e 112,
    quiet e 116,
    rwEvent e 120 true (a.out+8) 8]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (room : extent a ≤ a.room)
    (h : Ready e a.preset 104 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g6 : s.reg 6 = addr (field a))
    (_g7 : s.reg 7 = addr (flagsField a))
    (g11 : s.reg 11 = addr (selected a)) :
    ∃ v t, Ready e a.preset 124 v t ∧
      Segment e u s v t (initLog e a) ∧
      Wrote s.mem t.mem (a.out+8) 8 (24) ∧
      Held e t ∧
      t.reg 10 = addr (source a 0) ∧
      t.reg 11 = addr (atFlag a 0) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) := by
  let s104 := s
  have h104 : Ready e a.preset 104 u s104 := h
  have k104 : Held e s104 := keep
  have b104 : s104.mem = s.mem := rfl
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (alu 11 10 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode104 a.preset _ h104.board) (lantern_store_size.retireAdd _ _ h104.agree h104.board 11 10 11) rfl 11 (by decide)
    (s104.reg 10 + s104.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 11 = addr (atFlag a 0) := by rw [z104.value,g10,g11];exact (BitVec.ofNat_add (a.state) (selected a)).symm
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104]
  obtain ⟨u112,s112,h112,p108,z108⟩ := load8 h108 (by decide) (by decide)
    5 (by decide) 6 0 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (field a) (fieldSpan he (off:=0) (by decide) (by decide)).fit (fieldSpan he (off:=0) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide) (by decide)).rd q hq))
    (by rw [z104.other 6 (by decide),g6];exact BitVec.add_zero _)
  have x108 : s112.reg 5 = addr (a.offset) :=
    z108.value.trans (congrArg addr (show readLE s108.mem (field a) 8 = a.offset from by rw [b108];exact (read.read he (fieldSpan he (off:=0) (by decide) (by decide)).toInput).trans he.off))
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  obtain ⟨u116,s116,h116,p112,z112⟩ := writeReg h112 (by decide) (by decide) (alu 10 10 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (lantern_store_size.retireAdd _ _ h112.agree h112.board 10 10 5) rfl 10 (by decide)
    (s112.reg 10 + s112.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  have x112 : s116.reg 10 = addr (source a 0) := by rw [z112.value,z108.other 10 (by decide),z104.other 10 (by decide),g10,x108];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112];exact b112
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 5 0 24)
    (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 5 0 24) rfl 5 (by decide)
    (s116.reg 0 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 5 = addr (24) := by rw [z116.value,show s116.reg 0 = 0 from rfl];rfl
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,r120,wr120⟩ := storeOutput ha h120 (by decide) (by decide)
    5 14 8 (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board)
    (outSpan he room (off:=8) (by decide)).fit ((outSpan he room (off:=8) (by decide)).aligned rfl) (by rw [z116.other 14 (by decide),z112.other 14 (by decide),z108.other 14 (by decide),z104.other 14 (by decide),g14];exact (BitVec.ofNat_add (a.out) 8).symm)
    (outSpan he room (off:=8) (by decide)).wr (x:=24) x116 (by decide)
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  rw [b120] at wr120
  have b124 := wr120
  exact ⟨_,
    _,
    h124,
    ((((p104.join p108).join p112).join p116).join p120),
    b124,
    k124,
    (by rw [r120 10, z116.other 10 (by decide), x112]),
    (by rw [r120 11, z116.other 11 (by decide), z112.other 11 (by decide), z108.other 11 (by decide), x104]),
    (by rw [r120 12, z116.other 12 (by decide), z112.other 12 (by decide), z108.other 12 (by decide), z104.other 12 (by decide), g12]),
    (by rw [r120 13, z116.other 13 (by decide), z112.other 13 (by decide), z108.other 13 (by decide), z104.other 13 (by decide), g13]),
    (by rw [r120 14, z116.other 14 (by decide), z112.other 14 (by decide), z108.other 14 (by decide), z104.other 14 (by decide), g14]),
    (by rw [r120 15, z116.other 15 (by decide), z112.other 15 (by decide), z108.other 15 (by decide), z104.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
