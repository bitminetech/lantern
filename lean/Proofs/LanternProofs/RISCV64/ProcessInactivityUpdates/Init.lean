import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def initLog (e : Env) (a : Args) : List Event := [
    rwEvent e 108 false (flagsField a) 8,
    quiet e 112,
    rwEvent e 116 false (flagsField a+160) 8,
    quiet e 120,
    rwEvent e 124 false (field a) 8,
    quiet e 128]


theorem runInit (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem 0)
    (h : Ready e a.preset 108 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g13 : s.reg 13 = addr (a.out))
    (g17 : s.reg 17 = addr (a.validators))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (current a))
    (g12 : s.reg 12 = addr (recovery a))
    (g28 : s.reg 28 = addr (flagsField a)) :
    ∃ v t, Ready e a.preset 132 v t ∧
      Segment e u s v t (initLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a 0) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a 0) ∧
      t.reg 16 = addr (dest a 0) ∧
      t.reg 17 = addr (a.validators) := by
  let s108 := s
  have h108 : Ready e a.preset 108 u s108 := h
  have k108 : Held e s108 := keep
  have b108 : s108.mem = s.mem := rfl
  obtain ⟨u112,s112,h112,p108,z108⟩ := load8 h108 (by decide) (by decide)
    15 (by decide) 28 0 (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (flagsField a) (flagsSpan he (off:=0) (by decide)).fit (flagsSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagsSpan he (off:=0) (by decide)).rd q hq))
    (by rw [g28];exact BitVec.add_zero _)
  have x108 : s112.reg 15 = addr (a.prev) :=
    z108.value.trans (congrArg addr (show readLE s108.mem (flagsField a) 8 = a.prev from by rw [b108];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=0) (by decide)).toInput).trans he.prevRef))
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : s112.mem = s.mem := by rw [m108]
  obtain ⟨u116,s116,h116,p112,z112⟩ := writeReg h112 (by decide) (by decide) (alu 15 10 15 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (lantern_store_size.retireAdd _ _ h112.agree h112.board 15 10 15) rfl 15 (by decide)
    (s112.reg 10 + s112.reg 15) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h112.pc,h112.sp,rfl,rfl⟩)
  have x112 : s116.reg 15 = addr (atFlag a 0) := by rw [z112.value,z108.other 10 (by decide),g10,x108];exact (BitVec.ofNat_add (a.state) (a.prev)).symm
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112];exact b112
  obtain ⟨u120,s120,h120,p116,z116⟩ := load8 h116 (by decide) (by decide)
    16 (by decide) 28 160 (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (flagsField a+160) (flagsSpan he (off:=160) (by decide)).fit (flagsSpan he (off:=160) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagsSpan he (off:=160) (by decide)).rd q hq))
    (by rw [z112.other 28 (by decide),z108.other 28 (by decide),g28];exact (BitVec.ofNat_add (flagsField a) 160).symm)
  have x116 : s120.reg 16 = addr (a.start) :=
    z116.value.trans (congrArg addr (show readLE s116.mem (flagsField a+160) 8 = a.start from by rw [b116];exact (read.read (Nat.zero_le _) (flagsSpan he (off:=160) (by decide)).toInput).trans he.scoresRef))
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,z120⟩ := writeReg h120 (by decide) (by decide) (alu 16 10 16 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode120 a.preset _ h120.board) (lantern_store_size.retireAdd _ _ h120.agree h120.board 16 10 16) rfl 16 (by decide)
    (s120.reg 10 + s120.reg 16) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h120.pc,h120.sp,rfl,rfl⟩)
  have x120 : s124.reg 16 = addr (dest a 0) := by rw [z120.value,z116.other 10 (by decide),z112.other 10 (by decide),z108.other 10 (by decide),g10,x116];exact (BitVec.ofNat_add (a.state) (a.start)).symm
  have m120 := z120.mem
  have k124 := k120.put z120 (by unfold Guard;decide)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  obtain ⟨u128,s128,h128,p124,z124⟩ := load8 h124 (by decide) (by decide)
    5 (by decide) 7 0 (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (field a) (fieldSpan he (off:=0) (by decide)).fit (fieldSpan he (off:=0) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((fieldSpan he (off:=0) (by decide)).rd q hq))
    (by rw [z120.other 7 (by decide),z116.other 7 (by decide),z112.other 7 (by decide),z108.other 7 (by decide),g7];exact BitVec.add_zero _)
  have x124 : s128.reg 5 = addr (a.offset) :=
    z124.value.trans (congrArg addr (show readLE s124.mem (field a) 8 = a.offset from by rw [b124];exact (read.read (Nat.zero_le _) (fieldSpan he (off:=0) (by decide)).toInput).trans he.validators.offsetEq))
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124];exact b124
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (alu 10 10 5 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAdd _ _ h128.agree h128.board 10 10 5) rfl 10 (by decide)
    (s128.reg 10 + s128.reg 5) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 10 = addr (source a 0) := by rw [z128.value,z124.other 10 (by decide),z120.other 10 (by decide),z116.other 10 (by decide),z112.other 10 (by decide),z108.other 10 (by decide),g10,x124];exact (BitVec.ofNat_add (a.state) (a.offset)).symm
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128];exact b128
  exact ⟨_,
    _,
    h132,
    (((((p108.join p112).join p116).join p120).join p124).join p128),
    b132,
    k132,
    x128,
    (by rw [z128.other 11 (by decide), z124.other 11 (by decide), z120.other 11 (by decide), z116.other 11 (by decide), z112.other 11 (by decide), z108.other 11 (by decide), g11]),
    (by rw [z128.other 12 (by decide), z124.other 12 (by decide), z120.other 12 (by decide), z116.other 12 (by decide), z112.other 12 (by decide), z108.other 12 (by decide), g12]),
    (by rw [z128.other 13 (by decide), z124.other 13 (by decide), z120.other 13 (by decide), z116.other 13 (by decide), z112.other 13 (by decide), z108.other 13 (by decide), g13]),
    (by rw [z128.other 14 (by decide), z124.other 14 (by decide), z120.other 14 (by decide), z116.other 14 (by decide), z112.other 14 (by decide), z108.other 14 (by decide), g14]),
    (by rw [z128.other 15 (by decide), z124.other 15 (by decide), z120.other 15 (by decide), z116.other 15 (by decide), x112]),
    (by rw [z128.other 16 (by decide), z124.other 16 (by decide), x120]),
    (by rw [z128.other 17 (by decide), z124.other 17 (by decide), z120.other 17 (by decide), z116.other 17 (by decide), z112.other 17 (by decide), z108.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
