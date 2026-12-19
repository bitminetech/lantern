import LanternProofs.InactivityArithmetic
import LanternProofs.InactivityFold
import LanternProofs.RISCV64.ProcessInactivityUpdates.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessInactivityUpdates

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessInactivityUpdates
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessInactivityUpdates

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
open EthLib.Consensus (hasFlag)
def addLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 208 false (dest a idx) 8,
    rwEvent e 212 false (a.config+192) 8,
    quiet e 216,
    quiet e 220]


theorem runAdd (ha : admitted e m a) (he : Entry m a)
    (read : Progress m a s.mem idx)
    (hi : idx < a.validators)
    (ok : biasPtr a ≠ 0)
    (h : Ready e a.preset 208 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (source a idx))
    (g11 : s.reg 11 = addr (biasPtr a))
    (g12 : s.reg 12 = addr (recovery a))
    (g13 : s.reg 13 = addr (a.out))
    (g14 : s.reg 14 = addr (current a))
    (g15 : s.reg 15 = addr (atFlag a idx))
    (g16 : s.reg 16 = addr (dest a idx))
    (g17 : s.reg 17 = addr (a.validators - idx)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.scores idx).toNat+a.bias.toNat then 292 else 224) v t ∧
      Segment e u s v t (addLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (source a idx) ∧
      t.reg 11 = addr (biasPtr a) ∧
      t.reg 12 = addr (recovery a) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 14 = addr (current a) ∧
      t.reg 15 = addr (atFlag a idx) ∧
      t.reg 16 = addr (dest a idx) ∧
      t.reg 17 = addr (a.validators - idx) ∧
      t.reg 5 = addr ((a.scores idx).toNat+a.bias.toNat) := by
  let s208 := s
  have h208 : Ready e a.preset 208 u s208 := h
  have k208 : Held e s208 := keep
  have b208 : s208.mem = s.mem := rfl
  obtain ⟨u212,s212,h212,p208,z208⟩ := load8 h208 (by decide) (by decide)
    5 (by decide) 16 0 (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board) (dest a idx) (destSpan he hi).fit (destSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((destSpan he hi).rd q hq))
    (by rw [g16];exact BitVec.add_zero _)
  have x208 : s212.reg 5 = addr ((a.scores idx).toNat) :=
    z208.value.trans (congrArg addr (show readLE s208.mem (dest a idx) 8 = (a.scores idx).toNat from by rw [b208];exact read.score hi))
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208]
  obtain ⟨u216,s216,h216,p212,z212⟩ := load8 h212 (by decide) (by decide)
    6 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (a.config+192) (configSpan he (off:=192) (by decide)).fit (configSpan he (off:=192) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((configSpan he (off:=192) (by decide)).rd q hq))
    (by rw [z208.other 11 (by decide),g11];rw [ptrOk ok];exact BitVec.add_zero _)
  have x212 : s216.reg 6 = addr (a.bias.toNat) :=
    z212.value.trans (congrArg addr (show readLE s212.mem (a.config+192) 8 = a.bias.toNat from by rw [b212];exact (read.read (Nat.le_of_lt hi) (configSpan he (off:=192) (by decide)).toInput).trans he.bias))
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212];exact b212
  obtain ⟨u220,s220,h220,p216,z216⟩ := writeReg h216 (by decide) (by decide) (alu 5 5 6 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode216 a.preset _ h216.board) (lantern_store_size.retireAdd _ _ h216.agree h216.board 5 5 6) rfl 5 (by decide)
    (s216.reg 5 + s216.reg 6) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h216.pc,h216.sp,rfl,rfl⟩)
  have x216 : s220.reg 5 = addr ((a.scores idx).toNat+a.bias.toNat) := by rw [z216.value,z212.other 5 (by decide),x208,x212];exact (BitVec.ofNat_add ((a.scores idx).toNat) (a.bias.toNat)).symm
  have m216 := z216.mem
  have k220 := k216.put z216 (by unfold Guard;decide)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  obtain ⟨u224,s224,h224,p220,m220,r220⟩ := jump220 h220 (2^64 ≤ (a.scores idx).toNat+a.bias.toNat) (by rw [x216,z216.other 6 (by decide),x212,addrVal a.bias.toNat_lt];exact carry (a.scores idx) a.bias)
  have k224 : Held e s224 := fun d hd ne => (r220 _).trans (k220 d hd ne)
  have b224 : s224.mem = s.mem := by rw [m220];exact b220
  exact ⟨_,
    _,
    h224,
    (((p208.join p212).join p216).join p220),
    b224,
    k224,
    (by rw [r220 10, z216.other 10 (by decide), z212.other 10 (by decide), z208.other 10 (by decide), g10]),
    (by rw [r220 11, z216.other 11 (by decide), z212.other 11 (by decide), z208.other 11 (by decide), g11]),
    (by rw [r220 12, z216.other 12 (by decide), z212.other 12 (by decide), z208.other 12 (by decide), g12]),
    (by rw [r220 13, z216.other 13 (by decide), z212.other 13 (by decide), z208.other 13 (by decide), g13]),
    (by rw [r220 14, z216.other 14 (by decide), z212.other 14 (by decide), z208.other 14 (by decide), g14]),
    (by rw [r220 15, z216.other 15 (by decide), z212.other 15 (by decide), z208.other 15 (by decide), g15]),
    (by rw [r220 16, z216.other 16 (by decide), z212.other 16 (by decide), z208.other 16 (by decide), g16]),
    (by rw [r220 17, z216.other 17 (by decide), z212.other 17 (by decide), z208.other 17 (by decide), g17]),
    (by rw [r220 5, x216])⟩

end Lantern.Proofs.RISCV64.ProcessInactivityUpdates
