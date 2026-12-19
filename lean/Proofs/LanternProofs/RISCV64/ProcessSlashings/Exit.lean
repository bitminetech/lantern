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
def exitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 64 false (record a idx+112) 8,
    quiet e 68]


theorem runExit (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (h : Ready e a.mode 64 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode (if (a.exitEpoch idx).toNat ≤ current a then 88 else 72) v t ∧
      Segment e u s v t (exitLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) := by
  let s64 := s
  have h64 : Ready e a.mode 64 u s64 := h
  have k64 : Held e s64 := keep
  have b64 : s64.mem = s.mem := rfl
  obtain ⟨u68,s68,h68,p64,z64⟩ := load8 h64 (by decide) (by decide)
    5 (by decide) 11 112 (by generalize a.mode = pr; cases pr <;> decide) (decode64 a.mode _ h64.board) (record a idx+112) (itemSpan he hi (off:=112) (by decide) (by decide)).fit (itemSpan he hi (off:=112) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=112) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=112);omega)
  have x64 : s68.reg 5 = addr ((a.exitEpoch idx).toNat) :=
    z64.value.trans (congrArg addr (show readLE s64.mem (record a idx+112) 8 = (a.exitEpoch idx).toNat from by rw [b64,orig];exact exitEpochRead he idx hi))
  have m64 := z64.mem
  have k68 := k64.put z64 (by unfold Guard;decide)
  have b68 : s68.mem = s.mem := by rw [m64]
  obtain ⟨u72,s72,h72,p68,m68,r68⟩ := jump68 h68 ((a.exitEpoch idx).toNat ≤ current a) (by rw [z64.other 12 (by decide),g12,x64,addrVal (epochLt a),addrVal (a.exitEpoch idx).toNat_lt])
  have k72 : Held e s72 := fun d hd ne => (r68 _).trans (k68 d hd ne)
  have b72 : s72.mem = s.mem := by rw [m68];exact b68
  exact ⟨_,
    _,
    h72,
    (p64.join p68),
    b72,
    k72,
    (by rw [r68 10, z64.other 10 (by decide), g10]),
    (by rw [r68 13, z64.other 13 (by decide), g13]),
    (by rw [r68 7, z64.other 7 (by decide), g7]),
    (by rw [r68 14, z64.other 14 (by decide), g14]),
    (by rw [r68 11, z64.other 11 (by decide), g11]),
    (by rw [r68 12, z64.other 12 (by decide), g12]),
    (by rw [r68 17, z64.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
