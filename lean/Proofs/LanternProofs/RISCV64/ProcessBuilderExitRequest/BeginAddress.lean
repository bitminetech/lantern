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

def beginaddressLog (e : Env) (_a : Args) (_idx : Nat) : List Event := [
    quiet e 124]


theorem runBeginAddress (_ha : admitted e m a) (_he : Entry m a)
    (hp : permitted a (.beginAddress idx))
    (_orig : s.mem = m)
    (h : Ready e a.preset 124 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset 128 v t ∧
      Segment e u s v t (beginaddressLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) ∧
      t.reg 17 = addr (0) := by
  let s124 := s
  have h124 : Ready e a.preset 124 u s124 := h
  have k124 : Held e s124 := keep
  have b124 : s124.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u128,s128,h128,p124,z124⟩ := writeReg h124 (by decide) (by decide) (addi 17 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode124 a.preset _ h124.board) (lantern_store_size.retireAddi _ _ h124.agree h124.board 17 0 0) rfl 17 (by decide)
    (s124.reg 0 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h124.pc,h124.sp,rfl,rfl⟩)
  have x124 : s128.reg 17 = addr (0) := by rw [z124.value,show s124.reg 0 = 0 from rfl];rfl
  have m124 := z124.mem
  have k128 := k124.put z124 (by unfold Guard;decide)
  have b128 : s128.mem = s.mem := by rw [m124]
  exact ⟨_,
    _,
    h128,
    p124,
    b128,
    k128,
    (by rw [z124.other 10 (by decide), g10]),
    (by rw [z124.other 11 (by decide), g11]),
    (by rw [z124.other 12 (by decide), g12]),
    (by rw [z124.other 14 (by decide), g14]),
    (by rw [z124.other 15 (by decide), g15]),
    (by rw [z124.other 16 (by decide), g16]),
    x124⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
