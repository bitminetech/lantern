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
def capLog (e : Env) (_a : Args) : List Event := [
    quiet e 180,
    quiet e 184]


theorem runCap (_ha : admitted e m a) (_he : Entry m a)
    (ok : safe a)
    (h : Ready e a.mode 180 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g17 : s.reg 17 = addr (stake a))
    (g5 : s.reg 5 = addr (raw a))
    (g16 : s.reg 16 = addr (factor a.preset a.fork)) :
    ∃ v t, Ready e a.mode (if scaled a < stake a then 192 else 188) v t ∧
      Segment e u s v t (capLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 17 = addr (stake a) ∧
      t.reg 5 = addr (scaled a) := by
  let s180 := s
  have h180 : Ready e a.mode 180 u s180 := h
  have k180 : Held e s180 := keep
  have b180 : s180.mem = s.mem := rfl
  obtain ⟨u184,s184,h184,p180,z180⟩ := writeReg h180 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 16,.Regidx 5,.Regidx 5,lantern_store_size.mulOp)))
    (by generalize a.mode = pr; cases pr <;> decide) (decode180 a.mode _ h180.board) (lantern_validator_room.retireGpr h180.agree h180.board 4 _ 5 _ (exec_MUL _ _ (h180.agree.regs.next _) 16 5 5 lantern_store_size.mulOp)) rfl 5 (by decide)
    (mult_to_bits_half (l := 64) .Signed .Signed (s180.reg 5) (s180.reg 16) .Low) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h180.pc,h180.sp,rfl,rfl⟩)
  have x180 : s184.reg 5 = addr (scaled a) := by rw [z180.value,mult_signed_low,g5,g16,addrVal (Nat.lt_of_le_of_lt (rawLe a) ok.2),addrVal (asFactor a)];apply BitVec.eq_of_toNat_eq;rw [BitVec.toNat_ofNat,Nat.mod_mod,BitVec.toNat_ofNat];rfl
  have m180 := z180.mem
  have k184 := k180.put z180 (by unfold Guard;decide)
  have b184 : s184.mem = s.mem := by rw [m180]
  obtain ⟨u188,s188,h188,p184,m184,r184⟩ := jump184 h184 (scaled a < stake a) (by rw [x180,z180.other 17 (by decide),g17,addrVal ok.2,addrVal (stakeLt ok)])
  have k188 : Held e s188 := fun d hd ne => (r184 _).trans (k184 d hd ne)
  have b188 : s188.mem = s.mem := by rw [m184];exact b184
  exact ⟨_,
    _,
    h188,
    (p180.join p184),
    b188,
    k188,
    (by rw [r184 10, z180.other 10 (by decide), g10]),
    (by rw [r184 13, z180.other 13 (by decide), g13]),
    (by rw [r184 7, z180.other 7 (by decide), g7]),
    (by rw [r184 17, z180.other 17 (by decide), g17]),
    (by rw [r184 5, x180])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
