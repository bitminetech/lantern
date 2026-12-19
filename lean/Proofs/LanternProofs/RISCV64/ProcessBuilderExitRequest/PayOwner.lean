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

def payownerLog (e : Env) (a : Args) (_idx : Nat) (pos : Nat) (_acc : Nat) : List Event := [
    rwEvent e 240 false (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8,
    quiet e 244]


theorem runPayOwner (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.owner true idx pos acc))
    (orig : s.mem = m)
    (h : Ready e a.preset 240 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (payBase a+56*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (length a-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if idx ≠ (item a true pos).builderIndex.toNat then 260 else 248) v t ∧
      Segment e u s v t (payownerLog e a idx pos acc) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (payBase a+56*pos) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 13 = addr (length a-pos) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (acc) := by
  let s240 := s
  have h240 : Ready e a.preset 240 u s240 := h
  have k240 : Held e s240 := keep
  have b240 : s240.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  change pos < length a at hj
  obtain ⟨u244,s244,h244,p240,z240⟩ := load8 h240 (by decide) (by decide)
    5 (by decide) 11 40 (by generalize a.preset = pr; cases pr <;> decide) (decode240 a.preset _ h240.board) (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) (indexSpan he (pay:=true) hj).fit (indexSpan he (pay:=true) hj).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((indexSpan he (pay:=true) hj).rd q hq))
    (by rw [g11];exact plusAddr _ 40 _ (by rfl))
  have x240 : s244.reg 5 = addr ((item a true pos).builderIndex.toNat) :=
    z240.value.trans (congrArg addr (show readLE s240.mem (Lantern.Reference.ProcessBuilderExitRequest.row a true pos+32) 8 = (item a true pos).builderIndex.toNat from by rw [b240,orig];exact (he.queued true pos hj).2))
  have m240 := z240.mem
  have k244 := k240.put z240 (by unfold Guard;decide)
  have b244 : s244.mem = s.mem := by rw [m240]
  obtain ⟨u248,s248,h248,p244,m244,r244⟩ := jump244 h244 (idx ≠ (item a true pos).builderIndex.toNat) (by rw [z240.other 16 (by decide),g16,x240];exact not_congr (sameAddr (by have := bounds he;omega) (UInt64.toNat_lt _)))
  have k248 : Held e s248 := fun d hd ne => (r244 _).trans (k244 d hd ne)
  have b248 : s248.mem = s.mem := by rw [m244];exact b244
  exact ⟨_,
    _,
    h248,
    (p240.join p244),
    b248,
    k248,
    (by rw [r244 10, z240.other 10 (by decide), g10]),
    (by rw [r244 11, z240.other 11 (by decide), g11]),
    (by rw [r244 12, z240.other 12 (by decide), g12]),
    (by rw [r244 13, z240.other 13 (by decide), g13]),
    (by rw [r244 14, z240.other 14 (by decide), g14]),
    (by rw [r244 15, z240.other 15 (by decide), g15]),
    (by rw [r244 16, z240.other 16 (by decide), g16]),
    (by rw [r244 17, z240.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
