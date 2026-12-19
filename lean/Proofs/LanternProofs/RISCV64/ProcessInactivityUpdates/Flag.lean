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
def flagLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 160 false (atFlag a idx) 1,
    quiet e 164,
    quiet e 168]


theorem runFlag (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (h : Ready e a.preset 160 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if hasFlag (a.flags idx) 1 = false then 204 else 172) v t ∧
      Segment e u s v t (flagLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) := by
  let s160 := s
  have h160 : Ready e a.preset 160 u s160 := h
  have k160 : Held e s160 := keep
  have b160 : s160.mem = s.mem := rfl
  obtain ⟨u164,s164,h164,p160,z160⟩ := load1 h160 (by decide) (by decide)
    5 (by decide) 15 0 (by generalize a.preset = pr; cases pr <;> decide) (decode160 a.preset _ h160.board) (atFlag a idx) (flagSpan he hi).fit
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((flagSpan he hi).rd q hq))
    (by rw [g15];exact BitVec.add_zero _)
  have x160 : s164.reg 5 = addr ((a.flags idx).toNat) :=
    z160.value.trans (congrArg addr (show readLE s160.mem (atFlag a idx) 1 = (a.flags idx).toNat from by rw [b160];exact (read.read (Nat.le_of_lt hi) (flagSpan he hi)).trans (flagEq he hi)))
  have m160 := z160.mem
  have k164 := k160.put z160 (by unfold Guard;decide)
  have b164 : s164.mem = s.mem := by rw [m160]
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (.Make_instruction_I (.ITYPE (2, .Regidx 5, .Regidx 5, .ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (retireMask _ _ h164.agree h164.board) rfl 5 (by decide)
    (s164.reg 5 &&& 2) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 5 = addr ((a.flags idx).toNat &&& 2) := by rw [z164.value,x160,maskEq]
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164];exact b164
  obtain ⟨u172,s172,h172,p168,m168,r168⟩ := jump168 h168 (hasFlag (a.flags idx) 1 = false) (by rw [x164,show s168.reg 0 = 0 from rfl];exact maskZero _)
  have k172 : Held e s172 := fun d hd ne => (r168 _).trans (k168 d hd ne)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  exact ⟨_,
    _,
    h172,
    ((p160.join p164).join p168),
    b172,
    k172,
    (by rw [r168 10, z164.other 10 (by decide), z160.other 10 (by decide), g10]),
    (by rw [r168 11, z164.other 11 (by decide), z160.other 11 (by decide), g11]),
    (by rw [r168 12, z164.other 12 (by decide), z160.other 12 (by decide), g12]),
    (by rw [r168 13, z164.other 13 (by decide), z160.other 13 (by decide), g13]),
    (by rw [r168 14, z164.other 14 (by decide), z160.other 14 (by decide), g14]),
    (by rw [r168 15, z164.other 15 (by decide), z160.other 15 (by decide), g15]),
    (by rw [r168 16, z164.other 16 (by decide), z160.other 16 (by decide), g16]),
    (by rw [r168 17, z164.other 17 (by decide), z160.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
