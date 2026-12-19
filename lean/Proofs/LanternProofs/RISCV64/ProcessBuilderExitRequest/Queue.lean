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

def queueLog (e : Env) (_a : Args) (_idx : Nat) (_pos : Nat) (_acc : Nat) : List Event := [
    quiet e 188]


theorem runQueue (_ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.queue idx pos acc))
    (_orig : s.mem = m)
    (h : Ready e a.preset 188 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.state+a.start+40*pos))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.count-pos))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx))
    (g17 : s.reg 17 = addr (acc)) :
    ∃ v t, Ready e a.preset (if pos = a.count then 224 else 192) v t ∧
      Segment e u s v t (queueLog e a idx pos acc) ∧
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
  let s188 := s
  have h188 : Ready e a.preset 188 u s188 := h
  have k188 : Held e s188 := keep
  have b188 : s188.mem = s.mem := rfl
  obtain ⟨hi,hj,small⟩ := hp
  unfold cap at small
  obtain ⟨u192,s192,h192,p188,m188,r188⟩ := jump188 h188 (pos = a.count) (by rw [g13,show s188.reg 0 = 0 from rfl];exact (addrZero (d:=a.count-pos) (by have := bounds he;omega)).trans (by omega))
  have k192 : Held e s192 := fun d hd ne => (r188 _).trans (k188 d hd ne)
  have b192 : s192.mem = s.mem := by rw [m188]
  exact ⟨_,
    _,
    h192,
    p188,
    b192,
    k192,
    (by rw [r188 10, g10]),
    (by rw [r188 11, g11]),
    (by rw [r188 12, g12]),
    (by rw [r188 13, g13]),
    (by rw [r188 14, g14]),
    (by rw [r188 15, g15]),
    (by rw [r188 16, g16]),
    (by rw [r188 17, g17])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
