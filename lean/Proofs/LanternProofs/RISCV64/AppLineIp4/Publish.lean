import LanternProofs.RISCV64.AppLineIp4.Branch

noncomputable section

namespace Lantern.Proofs.RISCV64.AppLineIp4

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option linter.unusedSimpArgs false
set_option maxRecDepth 110000
set_option maxHeartbeats 1800000

open lantern_store_size (cStatus returnInst retireStatus retireReturn evenMask)
open lantern_store_size (bytePermissions shift loadRoom br addi retireLoad retireAddi retireSrl)
open lantern_store_size (retireSll retireBne retireBltu retireAdd alu)

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i n k : Nat} {bs : List Byte}

theorem publishSize (he : Entry m a) (ha : admitted e m a) (h : Ready e 104 u s)
    (loc : s.reg 11 = addr a.line) (val : s.reg 7 = addr (a.used+n))
    (pr : Progress m a s.mem n bs) (stop : bs = [] ∨ 512 ≤ a.used+n) :
    Play e m a u s (lastLog e a) := by
  have fit : Fits a.line 8 := by have := bounds he;unfold Fits;omega
  have bound : a.used+n < 2^64 := by have := bounds he;have := pr.le;unfold total at *;omega
  obtain ⟨v,f,H,w⟩ := write ha h (by decide) (by decide) 7 11 0 a.line (a.used+n)
    ((BitVec.add_zero _).trans loc) val fit he.lineAligned
    (window ha.2.2.2 (Nat.le_refl _) (by omega)) bound (fun _ hq => .inl hq)
    (by decide) (decode104 _ h.board)
  exact f.pre (finish ha H (pr.finish he (pr.done stop) w)
    (by decide) (by decide) (by decide) (by decide) (decode108 _ H.board) decode112)

end Lantern.Proofs.RISCV64.AppLineIp4
