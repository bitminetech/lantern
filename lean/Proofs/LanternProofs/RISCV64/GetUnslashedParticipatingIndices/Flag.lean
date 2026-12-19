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

def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 160 false (atFlag a idx) 1,
    quiet e 164,
    quiet e 168,
    quiet e 172]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Lantern.Proofs.GetUnslashedParticipatingIndices.Frame m a s.mem)
    (hi : idx < a.validators)
    (h : Ready e a.preset 160 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (atFlag a idx))
    (g12 : s.reg 12 = addr (a.epoch))
    (g13 : s.reg 13 = addr (a.bit))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (a.validators))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (j)) :
    ∃ v t, Ready e a.preset (if ¬ ((flags m a idx >>> a.bit) &&& 1) = 1 then 192 else 176) v t ∧
      Segment e u s v t (flagLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (atFlag a idx) ∧
      t.reg 12 = addr (a.epoch) ∧
      t.reg 13 = addr (a.bit) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (a.validators) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (j) := by
  let s160 := s
  have h160 : Ready e a.preset 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  obtain ⟨u164,s164,h164,p160,z160⟩ := load1 h160 (by decide) (by decide)
    5 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (atFlag a idx) (flagSpan he hi).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagSpan he hi).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x160 : s164.reg 5 = addr (flags m a idx) :=
    z160.value.trans (congrArg addr (show readLE s160.mem (atFlag a idx) 1 = flags m a idx from by rw [b160];exact (read.read he (flagSpan he hi)).trans (byteEq _ _)))
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160]
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (alu 5 5 13 .SRL)
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (retireShift _ _ h164.agree h164.board) rfl 5 (by decide)
    (s164.reg 5 >>> ((s164.reg 13).setWidth 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 5 = addr (flags m a idx >>> a.bit) := by rw [z164.value,x160,z160.other 13 (by decide),g13,bitShift (by exact (byteAt m (atFlag a idx)).toBitVec.isLt) he.bitLt]
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (.Make_instruction_I (.ITYPE (1, .Regidx 5, .Regidx 5, .ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (retireMask _ _ h168.agree h168.board) rfl 5 (by decide)
    (s168.reg 5 &&& 1) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 5 = addr ((flags m a idx >>> a.bit) &&& 1) := by rw [z168.value,x164,maskEq]
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,m172,r172⟩ := jump172 h172 (¬ ((flags m a idx >>> a.bit) &&& 1) = 1) (by rw [x168,show s172.reg 0 = 0 from rfl];exact maskZero)
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  exact ⟨_,
    _,
    h176,
    (((p160.join p164).join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), z164.other 10 (by decide), z160.other 10 (by decide), g10]),
    (by rw [r172 11, z168.other 11 (by decide), z164.other 11 (by decide), z160.other 11 (by decide), g11]),
    (by rw [r172 12, z168.other 12 (by decide), z164.other 12 (by decide), z160.other 12 (by decide), g12]),
    (by rw [r172 13, z168.other 13 (by decide), z164.other 13 (by decide), z160.other 13 (by decide), g13]),
    (by rw [r172 14, z168.other 14 (by decide), z164.other 14 (by decide), z160.other 14 (by decide), g14]),
    (by rw [r172 15, z168.other 15 (by decide), z164.other 15 (by decide), z160.other 15 (by decide), g15]),
    (by rw [r172 16, z168.other 16 (by decide), z164.other 16 (by decide), z160.other 16 (by decide), g16]),
    (by rw [r172 17, z168.other 17 (by decide), z164.other 17 (by decide), z160.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.GetUnslashedParticipatingIndices
