import LanternProofs.ConsolidationsArithmetic
import LanternProofs.ConsolidationsFold
import LanternProofs.RISCV64.ProcessPendingConsolidations.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessPendingConsolidations

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessPendingConsolidations
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessPendingConsolidations

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)

variable {xs : Array UInt64}
def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 164,
    quiet e 168,
    quiet e 172]


theorem runNext (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a.mode 164 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (ticket a idx))
    (g12 : s.reg 12 = addr (a.count - idx))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (following a))
    (g28 : s.reg 28 = addr (queueField a))
    (g7 : s.reg 7 = addr (field a)) :
    ∃ v t, Ready e a.mode 48 v t ∧
      Segment e u s v t (nextLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (ticket a (idx+1)) ∧
      t.reg 12 = addr (a.count-(idx+1)) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (following a) ∧
      t.reg 28 = addr (queueField a) ∧
      t.reg 7 = addr (field a) := by
  let s164 := s
  have h164 : Ready e a.mode 164 u s164 := h
  have k164 : Held e s164 := keep
  have b164 : s164.mem = s.mem := rfl
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 11 11 16)
    (by generalize a.mode = pr; cases pr <;> decide) (decode164 a.mode _ h164.board) (lantern_store_size.retireAddi _ _ h164.agree h164.board 11 11 16) rfl 11 (by decide)
    (s164.reg 11 + (16 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 11 = addr (ticket a (idx+1)) := by rw [z164.value,g11];exact ticketNext a idx
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164]
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 12 12 4095)
    (by generalize a.mode = pr; cases pr <;> decide) (decode168 a.mode _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 12 12 4095) rfl 12 (by decide)
    (s168.reg 12 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 12 = addr (a.count-(idx+1)) := by rw [z168.value,z164.other 12 (by decide),g12];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,m172,r172⟩ := jump172 h172
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  exact ⟨_,
    _,
    h176,
    ((p164.join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), z164.other 10 (by decide), g10]),
    (by rw [r172 11, z168.other 11 (by decide), x164]),
    (by rw [r172 12, x168]),
    (by rw [r172 13, z168.other 13 (by decide), z164.other 13 (by decide), g13]),
    (by rw [r172 14, z168.other 14 (by decide), z164.other 14 (by decide), g14]),
    (by rw [r172 28, z168.other 28 (by decide), z164.other 28 (by decide), g28]),
    (by rw [r172 7, z168.other 7 (by decide), z164.other 7 (by decide), g7])⟩

end Lantern.Proofs.RISCV64.ProcessPendingConsolidations
