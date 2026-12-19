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

def triplerightLog (e : Env) (_a : Args) : List Event := [
    quiet e 164,
    quiet e 168,
    quiet e 172]


theorem runTripleRight (_ha : admitted e m a) (_he : Entry m a)
    (ok : (a.right.toNat+a.right.toNat) < 2^64)
    (h : Ready e a.preset 164 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g13 : s.reg 13 = addr (a.right.toNat))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr ((a.right.toNat+a.right.toNat))) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat then 600 else 176) v t ∧
      Segment e u s v t (triplerightLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (prevPick a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a) ∧
      t.reg 17 = addr (header a) ∧
      t.reg 5 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by
  let s164 := s
  have h164 : Ready e a.preset 164 u s164 := h
  have k164 : Held e s164 := keep
  have b164 : s164.mem = s.mem := rfl
  obtain ⟨u168,s168,h168,p164,z164⟩ := writeReg h164 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode164 a.preset _ h164.board) (lantern_store_size.retireAddi _ _ h164.agree h164.board 7 5 0) rfl 7 (by decide)
    (s164.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h164.pc,h164.sp,rfl,rfl⟩)
  have x164 : s168.reg 7 = addr ((a.right.toNat+a.right.toNat)) := by rw [z164.value,g5];exact BitVec.add_zero _
  have m164 := z164.mem
  have k168 := k164.put z164 (by unfold Guard;decide)
  have b168 : s168.mem = s.mem := by rw [m164]
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (alu 5 5 13 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode168 a.preset _ h168.board) (lantern_store_size.retireAdd _ _ h168.agree h168.board 5 5 13) rfl 5 (by decide)
    (s168.reg 5 + s168.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 5 = addr ((a.right.toNat+a.right.toNat)+a.right.toNat) := by rw [z168.value,z164.other 5 (by decide),g5,z164.other 13 (by decide),g13];exact plusAddr ((a.right.toNat+a.right.toNat)) (a.right.toNat) ((a.right.toNat+a.right.toNat)+a.right.toNat) (by rfl)
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168];exact b168
  obtain ⟨u176,s176,h176,p172,m172,r172⟩ := jump172 h172 (2^64 ≤ (a.right.toNat+a.right.toNat)+a.right.toNat) (by rw [x168,z168.other 7 (by decide),x164];exact carry _ _ ok a.right.toNat_lt)
  have k176 : Held e s176 := fun d hd ne => (r172 _).trans (k172 d hd ne)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  exact ⟨_,
    _,
    h176,
    ((p164.join p168).join p172),
    b176,
    k176,
    (by rw [r172 10, z168.other 10 (by decide), z164.other 10 (by decide), g10]),
    (by rw [r172 11, z168.other 11 (by decide), z164.other 11 (by decide), g11]),
    (by rw [r172 12, z168.other 12 (by decide), z164.other 12 (by decide), g12]),
    (by rw [r172 14, z168.other 14 (by decide), z164.other 14 (by decide), g14]),
    (by rw [r172 15, z168.other 15 (by decide), z164.other 15 (by decide), g15]),
    (by rw [r172 16, z168.other 16 (by decide), z164.other 16 (by decide), g16]),
    (by rw [r172 17, z168.other 17 (by decide), z164.other 17 (by decide), g17]),
    (by rw [r172 5, x168])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
