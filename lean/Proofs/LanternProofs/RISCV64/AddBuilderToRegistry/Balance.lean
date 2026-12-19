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

def balanceLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 44 false (pos a idx+72) 8,
    quiet e 48]


theorem runBalance (ha : admitted e m a) (he : Entry m a)
    (hi : idx < a.count)
    (h : Ready e a.preset 44 u s) (orig : s.mem = m)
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
    ∃ v t, Ready e a.preset (if funds m a idx = 0 then 108 else 52) v t ∧
      Segment e u s v t (balanceLog e a idx) ∧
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
  let s44 := s
  have h44 : Ready e a.preset 44 u s44 := h
  have k44 : Held e s44 := keep
  have b44 : s44.mem = m := orig
  obtain ⟨u48,s48,h48,p44,z44⟩ := load8 h44 (by decide) (by decide)
    7 (by decide) 5 72 (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (pos a idx+72) (itemSpan he hi (off:=72) (.inl rfl)).fit (itemSpan he hi (off:=72) (.inl rfl)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=72) (.inl rfl)).rd q hq))
    (by rw [g5];exact (BitVec.ofNat_add (pos a idx) 72).symm)
  have x44 : s48.reg 7 = addr (funds m a idx) :=
    z44.value.trans (congrArg addr (show readLE s44.mem (pos a idx+72) 8 = funds m a idx from by rw [b44];rfl))
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = m := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,m48,r48⟩ := jump48 h48 (funds m a idx = 0) (by rw [x44,show s48.reg 0 = 0 from rfl];exact addrZero (GetIndexForNewBuilder.u64At_lt _ _))
  have k52 : Held e s52 := fun d hd ne => (r48 _).trans (k48 d hd ne)
  have b52 : s52.mem = m := by rw [m48];exact b48
  exact ⟨_,
    _,
    h52,
    (p44.join p48),
    b52,
    k52,
    (by rw [r48 10, z44.other 10 (by decide), g10]),
    (by rw [r48 11, z44.other 11 (by decide), g11]),
    (by rw [r48 12, z44.other 12 (by decide), g12]),
    (by rw [r48 13, z44.other 13 (by decide), g13]),
    (by rw [r48 14, z44.other 14 (by decide), g14]),
    (by rw [r48 15, z44.other 15 (by decide), g15]),
    (by rw [r48 17, z44.other 17 (by decide), g17]),
    (by rw [r48 5, z44.other 5 (by decide), g5]),
    (by rw [r48 16, z44.other 16 (by decide), g16]),
    (by rw [r48 6, z44.other 6 (by decide), g6])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
