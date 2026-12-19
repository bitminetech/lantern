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

def checkexitLog (e : Env) (a : Args) (idx : Nat) : List Event := [
    rwEvent e 112 false (record a idx+88) 8,
    quiet e 116,
    quiet e 120]


theorem runCheckExit (ha : admitted e m a) (he : Entry m a)
    (hp : permitted a (.checkExit idx))
    (orig : s.mem = m)
    (h : Ready e a.preset 112 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.request))
    (g12 : s.reg 12 = addr (a.config))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (record a idx))
    (g16 : s.reg 16 = addr (idx)) :
    ∃ v t, Ready e a.preset (if ¬far a idx then 300 else 124) v t ∧
      Segment e u s v t (checkexitLog e a idx) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.request) ∧
      t.reg 12 = addr (a.config) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (record a idx) ∧
      t.reg 16 = addr (idx) := by
  let s112 := s
  have h112 : Ready e a.preset 112 u s112 := h
  have k112 : Held e s112 := keep
  have b112 : s112.mem = s.mem := rfl
  have hi : idx < a.size := hp
  obtain ⟨u116,s116,h116,p112,z112⟩ := load8 h112 (by decide) (by decide)
    5 (by decide) 15 88 (by generalize a.preset = pr; cases pr <;> decide) (decode112 a.preset _ h112.board) (record a idx+88) (withdrawSpan he hi).fit (withdrawSpan he hi).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((withdrawSpan he hi).rd q hq))
    (by rw [g15];exact plusAddr _ 88 _ rfl)
  have x112 : s116.reg 5 = addr ((a.builder idx).withdrawableEpoch.toNat) :=
    z112.value.trans (congrArg addr (show readLE s112.mem (record a idx+88) 8 = (a.builder idx).withdrawableEpoch.toNat from by rw [b112,orig];exact he.exits idx hi))
  have m112 := z112.mem
  have k116 := k112.put z112 (by unfold Guard;decide)
  have b116 : s116.mem = s.mem := by rw [m112]
  obtain ⟨u120,s120,h120,p116,z116⟩ := writeReg h116 (by decide) (by decide) (addi 5 5 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode116 a.preset _ h116.board) (lantern_store_size.retireAddi _ _ h116.agree h116.board 5 5 1) rfl 5 (by decide)
    (s116.reg 5 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h116.pc,h116.sp,rfl,rfl⟩)
  have x116 : s120.reg 5 = addr ((a.builder idx).withdrawableEpoch.toNat+1) := by rw [z116.value,x112];exact (plusAddr _ 1 _ rfl)
  have m116 := z116.mem
  have k120 := k116.put z116 (by unfold Guard;decide)
  have b120 : s120.mem = s.mem := by rw [m116];exact b116
  obtain ⟨u124,s124,h124,p120,m120,r120⟩ := jump120 h120 (¬far a idx) (by rw [x116,show s120.reg 0 = 0 from rfl];exact farSucc a idx)
  have k124 : Held e s124 := fun d hd ne => (r120 _).trans (k120 d hd ne)
  have b124 : s124.mem = s.mem := by rw [m120];exact b120
  exact ⟨_,
    _,
    h124,
    ((p112.join p116).join p120),
    b124,
    k124,
    (by rw [r120 10, z116.other 10 (by decide), z112.other 10 (by decide), g10]),
    (by rw [r120 11, z116.other 11 (by decide), z112.other 11 (by decide), g11]),
    (by rw [r120 12, z116.other 12 (by decide), z112.other 12 (by decide), g12]),
    (by rw [r120 14, z116.other 14 (by decide), z112.other 14 (by decide), g14]),
    (by rw [r120 15, z116.other 15 (by decide), z112.other 15 (by decide), g15]),
    (by rw [r120 16, z116.other 16 (by decide), z112.other 16 (by decide), g16])⟩

end Lantern.Proofs.RISCV64.ProcessBuilderExitRequest
