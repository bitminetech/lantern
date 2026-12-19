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
def rotateLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 212,
    quiet e 216,
    quiet e 220,
    quiet e 224]


theorem runRotate (_ha : admitted e m a) (_he : Entry m a)
    (hi : idx < 6)
    (h : Ready e a.preset 212 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.out+168))
    (g11 : s.reg 11 = addr (payloadAddr a (3 * idx)))
    (g12 : s.reg 12 = addr (dest a (3 * idx)))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (6 - idx)) :
    ∃ v t, Ready e a.preset (if idx+1 < 6 then 188 else 228) v t ∧
      Segment e u s v t (rotateLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (payloadAddr a (3*(idx+1))) ∧
      t.reg 12 = addr (dest a (3*(idx+1))) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (6-(idx+1)) := by
  let s212 := s
  have h212 : Ready e a.preset 212 u s212 := h
  have k212 : Held e s212 := keep
  have b212 : s212.mem = s.mem := rfl
  obtain ⟨u216,s216,h216,p212,z212⟩ := writeReg h212 (by decide) (by decide) (addi 11 11 24)
    (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (lantern_store_size.retireAddi _ _ h212.agree h212.board 11 11 24) rfl 11 (by decide)
    (s212.reg 11 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have x212 : s216.reg 11 = addr (payloadAddr a (3*(idx+1))) := by rw [z212.value,g11];exact plusAddr _ 24 _ (by unfold payloadAddr;omega)
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212]
  obtain ⟨u220,s220,h220,p216,z216⟩ := writeReg h216 (by decide) (by decide) (addi 12 12 24)
    (by generalize a.preset = pr; cases pr <;> decide) (decode216 a.preset _ h216.board) (lantern_store_size.retireAddi _ _ h216.agree h216.board 12 12 24) rfl 12 (by decide)
    (s216.reg 12 + (24 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have x216 : s220.reg 12 = addr (dest a (3*(idx+1))) := by rw [z216.value,z212.other 12 (by decide),g12];exact plusAddr _ 24 _ (by unfold dest;omega)
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  obtain ⟨u224,s224,h224,p220,z220⟩ := writeReg h220 (by decide) (by decide) (addi 16 16 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode220 a.preset _ h220.board) (lantern_store_size.retireAddi _ _ h220.agree h220.board 16 16 4095) rfl 16 (by decide)
    (s220.reg 16 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h220.pc,h220.sp,rfl,rfl⟩)
  have x220 : s224.reg 16 = addr (6-(idx+1)) := by rw [z220.value,z216.other 16 (by decide),z212.other 16 (by decide),g16];rw [← decLeft hi,BitVec.sub_eq_add_neg];rfl
  have m220 := z220.mem
  have k224 := k220.put z220 (by unfold Guard;decide)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  obtain ⟨u228,s228,h228,p224,m224,r224⟩ := jump224 h224 (idx+1 < 6) (by rw [x220,show s224.reg 0 = 0 from rfl];exact nonzero hi (by decide))
  have k228 : Held e s228 := fun d hd ne => (r224 _).trans (k224 d hd ne)
  have b228 : s228.mem = s.mem := by rw [m224];exact b224
  exact ⟨_,
    _,
    h228,
    (((p212.join p216).join p220).join p224),
    b228,
    k228,
    (by rw [r224 10, z220.other 10 (by decide), z216.other 10 (by decide), z212.other 10 (by decide), g10]),
    (by rw [r224 11, z220.other 11 (by decide), z216.other 11 (by decide), x212]),
    (by rw [r224 12, z220.other 12 (by decide), x216]),
    (by rw [r224 13, z220.other 13 (by decide), z216.other 13 (by decide), z212.other 13 (by decide), g13]),
    (by rw [r224 16, x220])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
