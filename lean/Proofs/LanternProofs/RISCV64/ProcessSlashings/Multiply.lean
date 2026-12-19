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
def multiplyLog (e : Env) (_a : Args) : List Event := [
    quiet e 168,
    quiet e 172,
    quiet e 176]


theorem runMultiply (_ha : admitted e m a) (_he : Entry m a)
    (small : raw a < 2^64)
    (h : Ready e a.mode 168 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g5 : s.reg 5 = addr (raw a)) :
    ∃ v t, Ready e a.mode (if 2^64 ≤ scaled a then 376 else 180) v t ∧
      Segment e u s v t (multiplyLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 5 = addr (raw a) ∧
      t.reg 16 = addr (factor a.preset a.fork) := by
  let s168 := s
  have h168 : Ready e a.mode 168 u s168 := h
  have k168 : Held e s168 := keep
  have b168 : s168.mem = s.mem := rfl
  obtain ⟨u172,s172,h172,p168,z168⟩ := writeReg h168 (by decide) (by decide) (addi 16 0 (match a.mode with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3))
    (by generalize a.mode = pr; cases pr <;> decide) (decode168 a.mode _ h168.board) (lantern_store_size.retireAddi _ _ h168.agree h168.board 16 0 (match a.mode with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3)) rfl 16 (by decide)
    (s168.reg 0 + ((match a.mode with | .phase0 => 1 | .altair => 2 | .bellatrix => 3 | .electra => 3 | .smallAltair => 2 | .smallBellatrix => 3 | .smallElectra => 3) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h168.pc,h168.sp,rfl,rfl⟩)
  have x168 : s172.reg 16 = addr (factor a.preset a.fork) := by rw [z168.value,show s168.reg 0 = 0 from rfl];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have m168 := z168.mem
  have k172 := k168.put z168 (by unfold Guard;decide)
  have b172 : s172.mem = s.mem := by rw [m168]
  obtain ⟨u176,s176,h176,p172,z172⟩ := writeReg h172 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 16,.Regidx 5,.Regidx 12,lantern_store_size.mulhuOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode172 a.mode _ h172.board) (lantern_validator_room.retireGpr h172.agree h172.board 4 _ 12 _ (exec_MUL _ _ (h172.agree.regs.next _) 16 5 12 lantern_store_size.mulhuOp)) rfl 12 (by decide)
    (mult_to_bits_half (l := 64) .Unsigned .Unsigned (s172.reg 5) (s172.reg 16) .High) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h172.pc,h172.sp,rfl,rfl⟩)
  have x172 : s176.reg 12 = addr (scaled a / 2^64) := by rw [z172.value,mult_unsigned_high,z168.other 5 (by decide),g5,x168,addrVal small,addrVal (asFactor a)];rfl
  have m172 := z172.mem
  have k176 := k172.put z172 (by unfold Guard;decide)
  have b176 : s176.mem = s.mem := by rw [m172];exact b172
  obtain ⟨u180,s180,h180,p176,m176,r176⟩ := jump176 h176 (2^64 ≤ scaled a) (by rw [x172,show s176.reg 0 = 0 from rfl];exact scaledHigh a small)
  have k180 : Held e s180 := fun d hd ne => (r176 _).trans (k176 d hd ne)
  have b180 : s180.mem = s.mem := by rw [m176];exact b176
  exact ⟨_,
    _,
    h180,
    ((p168.join p172).join p176),
    b180,
    k180,
    (by rw [r176 10, z172.other 10 (by decide), z168.other 10 (by decide), g10]),
    (by rw [r176 13, z172.other 13 (by decide), z168.other 13 (by decide), g13]),
    (by rw [r176 7, z172.other 7 (by decide), z168.other 7 (by decide), g7]),
    (by rw [r176 17, z172.other 17 (by decide), z168.other 17 (by decide), g17]),
    (by rw [r176 5, z172.other 5 (by decide), z168.other 5 (by decide), g5]),
    (by rw [r176 16, z172.other 16 (by decide), x168])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
