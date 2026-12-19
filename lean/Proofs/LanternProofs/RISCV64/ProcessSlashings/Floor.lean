import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.RISCV64.ProcessSlashings.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessSlashings

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessSlashings
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessSlashings

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def floorLog (e : Env) (_a : Args) : List Event := [
    quiet e 100,
    quiet e 104,
    quiet e 108]


theorem runFloor (_ha : admitted e m a) (_he : Entry m a)
    (small : acc < 2^64)
    (h : Ready e a.mode 100 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode (if 1000000000 ≤ acc then 116 else 112) v t ∧
      Segment e u s v t (floorLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (acc) ∧
      t.reg 5 = addr (1000000000) := by
  let s100 := s
  have h100 : Ready e a.mode 100 u s100 := h
  have k100 : Held e s100 := keep
  have b100 : s100.mem = s.mem := rfl
  obtain ⟨u104,s104,h104,p100,z100⟩ := writeReg h100 (by decide) (by decide) (high 5 244141)
    (by generalize a.mode = pr; cases pr <;> decide) (decode100 a.mode _ h100.board) (lantern_validator_room.retireGpr h100.agree h100.board 4 _ 5 _ (run_UTYPE_LUI _ 244141 5)) rfl 5 (by decide)
    (((244141 : BitVec 20) ++ 0#12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h100.pc,h100.sp,rfl,rfl⟩)
  have x100 : s104.reg 5 = addr (((244141 : BitVec 20).toNat * 4096)) := by rw [z100.value];generalize a.mode = pr;cases pr <;> rfl
  have m100 := z100.mem
  have k104 := k100.put z100 (by unfold Guard;decide)
  have b104 : s104.mem = s.mem := by rw [m100]
  obtain ⟨u108,s108,h108,p104,z104⟩ := writeReg h104 (by decide) (by decide) (addi 5 5 2560)
    (by generalize a.mode = pr; cases pr <;> decide) (decode104 a.mode _ h104.board) (lantern_store_size.retireAddi _ _ h104.agree h104.board 5 5 2560) rfl 5 (by decide)
    (s104.reg 5 + (2560 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h104.pc,h104.sp,rfl,rfl⟩)
  have x104 : s108.reg 5 = addr (1000000000) := by rw [z104.value,x100];rfl
  have m104 := z104.mem
  have k108 := k104.put z104 (by unfold Guard;decide)
  have b108 : s108.mem = s.mem := by rw [m104];exact b104
  obtain ⟨u112,s112,h112,p108,m108,r108⟩ := jump108 h108 (1000000000 ≤ acc) (by rw [z104.other 17 (by decide),z100.other 17 (by decide),g17,x104,addrVal small,addrVal (show 1000000000 < 2^64 by decide)])
  have k112 : Held e s112 := fun d hd ne => (r108 _).trans (k108 d hd ne)
  have b112 : s112.mem = s.mem := by rw [m108];exact b108
  exact ⟨_,
    _,
    h112,
    ((p100.join p104).join p108),
    b112,
    k112,
    (by rw [r108 10, z104.other 10 (by decide), z100.other 10 (by decide), g10]),
    (by rw [r108 13, z104.other 13 (by decide), z100.other 13 (by decide), g13]),
    (by rw [r108 7, z104.other 7 (by decide), z100.other 7 (by decide), g7]),
    (by rw [r108 17, z104.other 17 (by decide), z100.other 17 (by decide), g17]),
    (by rw [r108 5, x104])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
