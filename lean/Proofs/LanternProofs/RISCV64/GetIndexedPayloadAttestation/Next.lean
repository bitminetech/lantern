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
def nextLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List Event := [
    quiet e 128,
    quiet e 132,
    quiet e 136,
    quiet e 140]


theorem runNext (_ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e a.preset 128 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j k)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j k+1)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j))
    (g14 : s.reg 14 = addr (mask a j k))
    (g15 : s.reg 15 = addr (bits a.preset - k)) :
    ∃ v t, Ready e a.preset (if k+1 < bits a.preset then 108 else 144) v t ∧
      Segment e u s v t (nextLog e a j k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a j k+1)) ∧
      t.reg 11 = addr (maskAddr a j) ∧
      t.reg 12 = addr (cell a (selected a (pos a j k+1)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset - j) ∧
      t.reg 14 = addr (mask a j (k+1)) ∧
      t.reg 15 = addr (bits a.preset-(k+1)) := by
  let s128 := s
  have h128 : Ready e a.preset 128 u s128 := h
  have k128 : Held e s128 := keep
  have b128 : s128.mem = s.mem := rfl
  obtain ⟨u132,s132,h132,p128,z128⟩ := writeReg h128 (by decide) (by decide) (addi 10 10 8)
    (by generalize a.preset = pr; cases pr <;> decide) (decode128 a.preset _ h128.board) (lantern_store_size.retireAddi _ _ h128.agree h128.board 10 10 8) rfl 10 (by decide)
    (s128.reg 10 + (8 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h128.pc,h128.sp,rfl,rfl⟩)
  have x128 : s132.reg 10 = addr (seat a (pos a j k+1)) := by rw [z128.value,g10];exact plusAddr _ 8 _ (by unfold seat;omega)
  have m128 := z128.mem
  have k132 := k128.put z128 (by unfold Guard;decide)
  have b132 : s132.mem = s.mem := by rw [m128]
  obtain ⟨u136,s136,h136,p132,z132⟩ := writeReg h132 (by decide) (by decide) (shift 14 14 1 .SRLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode132 a.preset _ h132.board) (lantern_store_size.retireSrl _ _ h132.agree h132.board 14 14 1) rfl 14 (by decide)
    (s132.reg 14 >>> (1 : BitVec 6).toNat) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h132.pc,h132.sp,rfl,rfl⟩)
  have x132 : s136.reg 14 = addr (mask a j (k+1)) := by rw [z132.value,z128.other 14 (by decide),g14];exact Eq.trans (show _ = addr (mask a j k) >>> (1:Nat) by generalize a.preset = pr;cases pr <;> rfl) (shiftMask he hj k)
  have m132 := z132.mem
  have k136 := k132.put z132 (by unfold Guard;decide)
  have b136 : s136.mem = s.mem := by rw [m132];exact b132
  obtain ⟨u140,s140,h140,p136,z136⟩ := writeReg h136 (by decide) (by decide) (addi 15 15 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode136 a.preset _ h136.board) (lantern_store_size.retireAddi _ _ h136.agree h136.board 15 15 4095) rfl 15 (by decide)
    (s136.reg 15 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h136.pc,h136.sp,rfl,rfl⟩)
  have x136 : s140.reg 15 = addr (bits a.preset-(k+1)) := by rw [z136.value,z132.other 15 (by decide),z128.other 15 (by decide),g15];rw [← decLeft hk,BitVec.sub_eq_add_neg];rfl
  have m136 := z136.mem
  have k140 := k136.put z136 (by unfold Guard;decide)
  have b140 : s140.mem = s.mem := by rw [m136];exact b136
  obtain ⟨u144,s144,h144,p140,m140,r140⟩ := jump140 h140 (k+1 < bits a.preset) (by rw [x136,show s140.reg 0 = 0 from rfl];exact nonzero hk (by cases a.preset <;> decide))
  have k144 : Held e s144 := fun d hd ne => (r140 _).trans (k140 d hd ne)
  have b144 : s144.mem = s.mem := by rw [m140];exact b140
  exact ⟨_,
    _,
    h144,
    (((p128.join p132).join p136).join p140),
    b144,
    k144,
    (by rw [r140 10, z136.other 10 (by decide), z132.other 10 (by decide), x128]),
    (by rw [r140 11, z136.other 11 (by decide), z132.other 11 (by decide), z128.other 11 (by decide), g11]),
    (by rw [r140 12, z136.other 12 (by decide), z132.other 12 (by decide), z128.other 12 (by decide), g12]),
    (by rw [r140 13, z136.other 13 (by decide), z132.other 13 (by decide), z128.other 13 (by decide), g13]),
    (by rw [r140 16, z136.other 16 (by decide), z132.other 16 (by decide), z128.other 16 (by decide), g16]),
    (by rw [r140 14, z136.other 14 (by decide), x132]),
    (by rw [r140 15, x136])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
