import LanternProofs.AddBuilderScan
import LanternProofs.AddBuilderToRegistry
import LanternProofs.RISCV64.AddBuilderToRegistry.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.AddBuilderToRegistry

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AddBuilderToRegistry
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.AddBuilderToRegistry

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def dueLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 36 false (pos a idx+88) 8,
    quiet e 40]


theorem runDue (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a.preset 36 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.key))
    (g12 : s.reg 12 = addr (a.version))
    (g13 : s.reg 13 = addr (a.recipient))
    (g14 : s.reg 14 = addr (a.amount))
    (g15 : s.reg 15 = addr (a.slot))
    (g17 : s.reg 17 = addr (field a))
    (g5 : s.reg 5 = addr (pos a idx))
    (g16 : s.reg 16 = addr (now m a))
    (g6 : s.reg 6 = addr (n)) :
    ∃ v t, Ready e a.preset (if now m a < due m a idx then 52 else 44) v t ∧
      Segment e u s v t (dueLog e a idx) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 17 = addr (field a) ∧
      t.reg 5 = addr (pos a idx) ∧
      t.reg 16 = addr (now m a) ∧
      t.reg 6 = addr (n) := by
  let s36 := s
  have h36 : Ready e a.preset 36 u s36 := h
  have k36 : Held e s36 := keep
  have b36 : s36.mem = m := orig
  obtain ⟨u40,s40,h40,p36,z36⟩ := load8 h36 (by decide) (by decide)
    7 (by decide) 5 88 (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (pos a idx+88) (itemSpan he hi (off:=88) (.inr rfl)).fit (itemSpan he hi (off:=88) (.inr rfl)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=88) (.inr rfl)).rd q hq))
    (by rw [g5];exact (BitVec.ofNat_add (pos a idx) 88).symm)
  have x36 : s40.reg 7 = addr (due m a idx) :=
    z36.value.trans (congrArg addr (show readLE s36.mem (pos a idx+88) 8 = due m a idx from by rw [b36];rfl))
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = m := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,m40,r40⟩ := jump40 h40 (now m a < due m a idx) (by rw [x36,z36.other 16 (by decide),g16,addrVal (nowLt _ _),addrVal (show due m a idx < 2^64 from GetIndexForNewBuilder.u64At_lt _ _)])
  have k44 : Held e s44 := fun d hd ne => (r40 _).trans (k40 d hd ne)
  have b44 : s44.mem = m := by rw [m40];exact b40
  exact ⟨_,
    _,
    h44,
    (p36.join p40),
    b44,
    k44,
    (by rw [r40 10, z36.other 10 (by decide), g10]),
    (by rw [r40 11, z36.other 11 (by decide), g11]),
    (by rw [r40 12, z36.other 12 (by decide), g12]),
    (by rw [r40 13, z36.other 13 (by decide), g13]),
    (by rw [r40 14, z36.other 14 (by decide), g14]),
    (by rw [r40 15, z36.other 15 (by decide), g15]),
    (by rw [r40 17, z36.other 17 (by decide), g17]),
    (by rw [r40 5, z36.other 5 (by decide), g5]),
    (by rw [r40 16, z36.other 16 (by decide), g16]),
    (by rw [r40 6, z36.other 6 (by decide), g6])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
