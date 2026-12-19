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
def activationLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 56 false (record a idx+104) 8,
    quiet e 60]


theorem runActivation (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (hi : idx < a.validators)
    (h : Ready e a.mode 56 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g13 : s.reg 13 = addr (a.out))
    (g7 : s.reg 7 = addr (field a))
    (g14 : s.reg 14 = addr (a.validators - idx))
    (g11 : s.reg 11 = addr (record a idx))
    (g12 : s.reg 12 = addr (current a))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.mode (if current a < (a.activation idx).toNat then 88 else 64) v t ∧
      Segment e u s v t (activationLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 7 = addr (field a) ∧
      t.reg 14 = addr (a.validators - idx) ∧
      t.reg 11 = addr (record a idx) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 17 = addr (acc) := by
  let s56 := s
  have h56 : Ready e a.mode 56 u s56 := h
  have k56 : Held e s56 := keep
  have b56 : s56.mem = s.mem := rfl
  obtain ⟨u60,s60,h60,p56,z56⟩ := load8 h56 (by decide) (by decide)
    5 (by decide) 11 104 (by generalize a.mode = pr; cases pr <;> decide) (decode56 a.mode _ h56.board) (record a idx+104) (itemSpan he hi (off:=104) (by decide) (by decide)).fit (itemSpan he hi (off:=104) (by decide) (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((itemSpan he hi (off:=104) (by decide) (by decide)).rd q hq))
    (by rw [g11];apply plusAddr (y:=104);omega)
  have x56 : s60.reg 5 = addr ((a.activation idx).toNat) :=
    z56.value.trans (congrArg addr (show readLE s56.mem (record a idx+104) 8 = (a.activation idx).toNat from by rw [b56,orig];exact activationRead he idx hi))
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = s.mem := by rw [m56]
  obtain ⟨u64,s64,h64,p60,m60,r60⟩ := jump60 h60 (current a < (a.activation idx).toNat) (by rw [z56.other 12 (by decide),g12,x56,addrVal (epochLt a),addrVal (a.activation idx).toNat_lt])
  have k64 : Held e s64 := fun d hd ne => (r60 _).trans (k60 d hd ne)
  have b64 : s64.mem = s.mem := by rw [m60];exact b60
  exact ⟨_,
    _,
    h64,
    (p56.join p60),
    b64,
    k64,
    (by rw [r60 10, z56.other 10 (by decide), g10]),
    (by rw [r60 13, z56.other 13 (by decide), g13]),
    (by rw [r60 7, z56.other 7 (by decide), g7]),
    (by rw [r60 14, z56.other 14 (by decide), g14]),
    (by rw [r60 11, z56.other 11 (by decide), g11]),
    (by rw [r60 12, z56.other 12 (by decide), g12]),
    (by rw [r60 17, z56.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessSlashings
