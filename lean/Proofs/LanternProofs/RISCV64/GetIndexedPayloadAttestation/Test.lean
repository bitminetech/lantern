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
def testLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : List Event := [
    quiet e 108,
    quiet e 112]


theorem runTest (_ha : admitted e m a) (he : Entry m a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (h : Ready e a.preset 108 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (seat a (pos a j k)))
    (g11 : s.reg 11 = addr (maskAddr a j))
    (g12 : s.reg 12 = addr (cell a (selected a (pos a j k)).length))
    (g13 : s.reg 13 = addr (a.out))
    (g16 : s.reg 16 = addr (groups a.preset - j))
    (g14 : s.reg 14 = addr (mask a j k))
    (g15 : s.reg 15 = addr (bits a.preset - k)) :
    ∃ v t, Ready e a.preset (if chosen a (pos a j k) ≠ true then 128 else 116) v t ∧
      Segment e u s v t (testLog e a j k) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (seat a (pos a j k)) ∧
      t.reg 11 = addr (maskAddr a j) ∧
      t.reg 12 = addr (cell a (selected a (pos a j k)).length) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 16 = addr (groups a.preset - j) ∧
      t.reg 14 = addr (mask a j k) ∧
      t.reg 15 = addr (bits a.preset - k) := by
  let s108 := s
  have h108 : Ready e a.preset 108 u s108 := h
  have k108 : Held e s108 := keep
  have b108 : s108.mem = s.mem := rfl
  obtain ⟨u112,s112,h112,p108,z108⟩ := writeReg h108 (by decide) (by decide) (.Make_instruction_I (.ITYPE (1,.Regidx 14,.Regidx 17,.ANDI)))
    (by generalize a.preset = pr; cases pr <;> decide) (decode108 a.preset _ h108.board) (lantern_validator_room.retireGpr h108.agree h108.board 4 _ 17 _ (exec_ITYPE _ s108 (h108.agree.regs.next _) 1 14 17 .ANDI)) rfl 17 (by decide)
    (s108.reg 14 &&& (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h108.pc,h108.sp,rfl,rfl⟩)
  have x108 : s112.reg 17 = addr (mask a j k % 2) := by rw [z108.value,g14];exact Eq.trans (show _ = addr (mask a j k) &&& 1#64 by generalize a.preset = pr;cases pr <;> rfl) (bitEq he hj k)
  have m108 := z108.mem
  have k112 := k108.put z108 (by unfold Guard;decide)
  have b112 : s112.mem = s.mem := by rw [m108]
  obtain ⟨u116,s116,h116,p112,m112,r112⟩ := jump112 h112 (chosen a (pos a j k) ≠ true) (by rw [x108,show s112.reg 0 = 0 from rfl];exact zeroBit hk)
  have k116 : Held e s116 := fun d hd ne => (r112 _).trans (k112 d hd ne)
  have b116 : s116.mem = s.mem := by rw [m112];exact b112
  exact ⟨_,
    _,
    h116,
    (p108.join p112),
    b116,
    k116,
    (by rw [r112 10, z108.other 10 (by decide), g10]),
    (by rw [r112 11, z108.other 11 (by decide), g11]),
    (by rw [r112 12, z108.other 12 (by decide), g12]),
    (by rw [r112 13, z108.other 13 (by decide), g13]),
    (by rw [r112 16, z108.other 16 (by decide), g16]),
    (by rw [r112 14, z108.other 14 (by decide), g14]),
    (by rw [r112 15, z108.other 15 (by decide), g15])⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
