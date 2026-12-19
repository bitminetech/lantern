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
def forkedLog (e : Env) (_a : Args) : List Event := [
    quiet e 304,
    quiet e 308]


theorem runForked (_ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e a.mode 304 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g5 : s.reg 5 = addr ((a.effective idx).toNat / 1000000000)) :
    ∃ v t, Ready e a.mode (if modern a.fork = true then 328 else 312) v t ∧
      Segment e u s v t (forkedLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 10 = addr (due a) ∧
      t.reg 15 = addr (cell a idx) ∧
      t.reg 16 = addr (rate a) ∧
      t.reg 17 = addr (divisor a) ∧
      t.reg 28 = addr (1000000000) ∧
      t.reg 5 = addr (product a idx) := by
  let s304 := s
  have h304 : Ready e a.mode 304 u s304 := h
  have k304 : Held e s304 := keep
  have b304 : s304.mem = s.mem := rfl
  obtain ⟨u308,s308,h308,p304,z304⟩ := writeReg h304 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 16,.Regidx 5,.Regidx 5,lantern_store_size.mulOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode304 a.mode _ h304.board) (lantern_validator_room.retireGpr h304.agree h304.board 4 _ 5 _ (exec_MUL _ _ (h304.agree.regs.next _) 16 5 5 lantern_store_size.mulOp)) rfl 5 (by decide)
    (mult_to_bits_half (l := 64) .Signed .Signed (s304.reg 5) (s304.reg 16) .Low) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h304.pc,h304.sp,rfl,rfl⟩)
  have x304 : s308.reg 5 = addr (product a idx) := by rw [z304.value,mult_signed_low,g5,g16,addrVal (unitsLt a idx),addrVal (rateLt ok)];apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat];rfl
  have m304 := z304.mem
  have k308 := k304.put z304 (by unfold Guard;decide)
  have b308 : s308.mem = s.mem := by rw [m304]
  obtain ⟨u312,s312,h312,p308,m308,r308⟩ := jump308 h308 (modern a.fork = true) (by rw [z304.other 17 (by decide),g17,show s308.reg 0 = 0 from rfl];exact divisorZero a ok)
  have k312 : Held e s312 := fun d hd ne => (r308 _).trans (k308 d hd ne)
  have b312 : s312.mem = s.mem := by rw [m308];exact b308
  exact ⟨_,
    _,
    h312,
    (p304.join p308),
    b312,
    k312,
    (by rw [r308 13, z304.other 13 (by decide), g13]),
    (by rw [r308 11, z304.other 11 (by decide), g11]),
    (by rw [r308 14, z304.other 14 (by decide), g14]),
    (by rw [r308 10, z304.other 10 (by decide), g10]),
    (by rw [r308 15, z304.other 15 (by decide), g15]),
    (by rw [r308 16, z304.other 16 (by decide), g16]),
    (by rw [r308 17, z304.other 17 (by decide), g17]),
    (by rw [r308 28, z304.other 28 (by decide), g28]),
    (by rw [r308 5, x304])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
