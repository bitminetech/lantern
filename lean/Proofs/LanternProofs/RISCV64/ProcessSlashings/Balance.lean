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
def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 328 false (cell a idx) 8,
    quiet e 332]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (load : u64At s.mem (cell a idx) = bal xs idx)
    (hi : idx < a.validators)
    (good : valid a idx)
    (h : Ready e a.mode 328 u s)
    (keep : Held e s)
    (g13 : s.reg 13 = addr (a.out))
    (g11 : s.reg 11 = addr (record a idx))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g10 : s.reg 10 = addr (due a))
    (g15 : s.reg 15 = addr (cell a idx))
    (g16 : s.reg 16 = addr (rate a))
    (g17 : s.reg 17 = addr (divisor a))
    (g28 : s.reg 28 = addr (1000000000))
    (g5 : s.reg 5 = addr (penalty a idx)) :
    ∃ v t, Ready e a.mode (if penalty a idx ≤ bal xs idx then 340 else 336) v t ∧
      Segment e u s v t (balanceLog e a idx) ∧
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
      t.reg 5 = addr (penalty a idx) ∧
      t.reg 12 = addr (bal xs idx) := by
  let s328 := s
  have h328 : Ready e a.mode 328 u s328 := h
  have k328 : Held e s328 := keep
  have b328 : s328.mem = s.mem := rfl
  obtain ⟨u332,s332,h332,p328,z328⟩ := load8 h328 (by decide) (by decide)
    12 (by decide) 15 0 (by generalize a.mode = pr; cases pr <;> decide) (decode328 a.mode _ h328.board) (cell a idx) (cellSpan he hi).fit (cellSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he hi).rd q hq))
    (by rw [g15];exact BitVec.add_zero _)
  have x328 : s332.reg 12 = addr (bal xs idx) :=
    z328.value.trans (congrArg addr (show readLE s328.mem (cell a idx) 8 = bal xs idx from by rw [b328];exact load))
  have m328 := z328.mem
  have k332 := k328.put z328 (by unfold Guard;decide)
  have b332 : s332.mem = s.mem := by rw [m328]
  obtain ⟨u336,s336,h336,p332,m332,r332⟩ := jump332 h332 (penalty a idx ≤ bal xs idx) (by rw [x328,z328.other 5 (by decide),g5,addrVal (balLt xs idx),addrVal good.2])
  have k336 : Held e s336 := fun d hd ne => (r332 _).trans (k332 d hd ne)
  have b336 : s336.mem = s.mem := by rw [m332];exact b332
  exact ⟨_,
    _,
    h336,
    (p328.join p332),
    b336,
    k336,
    (by rw [r332 13, z328.other 13 (by decide), g13]),
    (by rw [r332 11, z328.other 11 (by decide), g11]),
    (by rw [r332 14, z328.other 14 (by decide), g14]),
    (by rw [r332 10, z328.other 10 (by decide), g10]),
    (by rw [r332 15, z328.other 15 (by decide), g15]),
    (by rw [r332 16, z328.other 16 (by decide), g16]),
    (by rw [r332 17, z328.other 17 (by decide), g17]),
    (by rw [r332 28, z328.other 28 (by decide), g28]),
    (by rw [r332 5, z328.other 5 (by decide), g5]),
    (by rw [r332 12, x328])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
