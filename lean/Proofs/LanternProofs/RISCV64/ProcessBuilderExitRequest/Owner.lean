import LanternProofs.ProcessBuilderExitRequest.Access
import LanternProofs.RISCV64.ProcessBuilderExitRequest.Extra

noncomputable section
namespace Lantern.Proofs.RISCV64.ProcessBuilderExitRequest

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProcessBuilderExitRequest
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ProcessBuilderExitRequest

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {pos acc : Nat}

def ownerLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    rwEvent e 192 false (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8,
    quiet e 196]


theorem runOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner false idx pos acc))
    (orig : s.mem = m)
    (h : Ready e a.preset 192 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.state+a.start+40*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.count-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if idx ≠ (item a false pos).builderIndex.toNat then 212 else 200) v t ∧
      Segment e u s v t (ownerLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.state+a.start+40*pos) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (a.count-pos) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc) := by
  let s192 := s
  have h192 : Ready e a.preset 192 u s192 := h
  have k192 : Held e s192 := keep
  have b192 : s192.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < a.count at hj
  obtain ⟨u196,s196,h196,p192,z192⟩ := load8 h192 (by decide) (by decide)
    5 (by decide) 11 32 (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) (indexSpan he (pay:=false) hj).fit (indexSpan he (pay:=false) hj).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((indexSpan he (pay:=false) hj).rd q hq))
    (by rw [g11];exact plusAddr _ 32 _ rfl)
  have x192 : s196.reg 5 = addr ((item a false pos).builderIndex.toNat) :=
    z192.value.trans (congrArg addr (show readLE s192.mem (Lantern.Reference.ProcessBuilderExitRequest.row a false pos+32) 8 = (item a false pos).builderIndex.toNat from by rw [b192,orig];exact (he.queued false pos hj).2))
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : s196.mem = s.mem := by rw [m192]
  obtain ⟨u200,s200,h200,p196,m196,r196⟩ := jump196 h196 (idx ≠ (item a false pos).builderIndex.toNat) (by rw [z192.other 16 (by decide),g16,x192];exact not_congr (sameAddr (by have := bounds he;omega) (UInt64.toNat_lt _)))
  have k200 : Held e s200 := fun d hd ne => (r196 _).trans (k196 d hd ne)
  have b200 : s200.mem = s.mem := by rw [m196];exact b196
  exact ⟨_,
    _,
    h200,
    (p192.join p196),
    b200,
    k200,
    (by rw [r196 10, z192.other 10 (by decide), g10]),
    (by rw [r196 11, z192.other 11 (by decide), g11]),
    (by rw [r196 12, z192.other 12 (by decide), g12]),
    (by rw [r196 13, z192.other 13 (by decide), g13]),
    (by rw [r196 14, z192.other 14 (by decide), g14]),
    (by rw [r196 15, z192.other 15 (by decide), g15]),
    (by rw [r196 16, z192.other 16 (by decide), g16]),
    (by rw [r196 17, z192.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
