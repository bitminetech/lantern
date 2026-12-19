import LanternProofs.PayloadIndexArithmetic
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def bumpLog (e : Env) (_a : Args) (_j : Nat) : List Event := [
    quiet e 144,
    quiet e 148,
    quiet e 152]


theorem runBump (_ha : admitted e m a) (_he : Entry m a)
    (hj : j < groups a.preset)
    (h : Ready e a.preset 144 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a (j+1) 0)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a (j+1) 0)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j)) :
    ∃ v t, Ready e a.preset (if j+1 < groups a.preset then 100 else 156) v t ∧
      Segment e u s v t (bumpLog e a j) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a (j+1) 0)) ∧
      t.reg 11 = addr (maskAddr a (j+1)) ∧
      t.reg 12 = addr (cell a (selected a (pos a (j+1) 0)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset-(j+1)) := by
  let s144 := s
  have h144 : Ready e a.preset 144 u s144 := h
  have k144 : Held e s144 := keep
  have b144 : s144.mem = s.mem := rfl
  obtain ⟨u148,s148,h148,p144,z144⟩ := writeReg h144 (by decide) (by decide) (addi 11 11 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board) (lantern_store_size.retireAddi _ _ h144.agree h144.board 11 11 8) rfl 11 (by decide)
    (s144.reg 11 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h144.pc,h144.sp,rfl,rfl⟩)
  have x144 : s148.reg 11 = addr (maskAddr a (j+1)) := by rw [z144.value,g11];exact plusAddr _ 8 _ (by unfold maskAddr;omega)
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : s148.mem = s.mem := by rw [m144]
  obtain ⟨u152,s152,h152,p148,z148⟩ := writeReg h148 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (lantern_store_size.retireAddi _ _ h148.agree h148.board 16 16 4095) rfl 16 (by decide)
    (s148.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have x148 : s152.reg 16 = addr (groups a.preset-(j+1)) := by rw [z148.value,z144.other 16 (by decide),g16];rw [← decLeft hj,BitVec.sub_eq_add_neg];rfl
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : s152.mem = s.mem := by rw [m148];exact b148
  obtain ⟨u156,s156,h156,p152,m152,r152⟩ := jump152 h152 (j+1 < groups a.preset) (by rw [x148,show s152.reg 0 = 0 from rfl];exact nonzero hj (by cases a.preset <;> decide))
  have k156 : Held e s156 := fun d hd ne => (r152 _).trans (k152 d hd ne)
  have b156 : s156.mem = s.mem := by rw [m152];exact b152
  exact ⟨_,
    _,
    h156,
    ((p144.join p148).join p152),
    b156,
    k156,
    (by rw [r152 10, z148.other 10 (by decide), z144.other 10 (by decide), g10]),
    (by rw [r152 11, z148.other 11 (by decide), x144]),
    (by rw [r152 12, z148.other 12 (by decide), z144.other 12 (by decide), g12]),
    (by rw [r152 13, z148.other 13 (by decide), z144.other 13 (by decide), g13]),
    (by rw [r152 16, x148])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
