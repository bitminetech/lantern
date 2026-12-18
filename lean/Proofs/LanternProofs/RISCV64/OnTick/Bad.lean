import LanternProofs.OnTickCalc
import LanternProofs.RISCV64.OnTick.Basic
noncomputable section
namespace Lantern.Proofs.RISCV64.OnTick

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.OnTick
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.OnTick

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

open Lantern.Reference.OnTickPerSlot (slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
def badLog (e : Env) (a : Args) := [quiet e 184, rwEvent e 188 true (loc a 0) 8, quiet e 192]

theorem runBad (ha : admitted e m a) (he : Entry m a) (w : Words)
    (h : Ready e a.preset 184 u s) (bank : Bank m a s.mem (w))
    (keep : Held e s)
    (g12 : s.reg 12 = addr a.verdict) :
    ∃ v t, Ready e a.preset 196 v t ∧
      Segment e u s v t (badLog e a) ∧
      Bank m a t.mem (set w 0 4) ∧
      Held e t ∧
      Wrote s.mem t.mem a.verdict 8 4 ∧
      t.reg 10 = addr 0 := by
  let s184 := s
  have h184 : Ready e a.preset 184 u s184 := h
  have k184 : Held e s184 := keep
  have b184 : Bank m a s184.mem (w) := bank
  obtain ⟨u188,s188,h188,p184,z184⟩ := writeReg h184 (by decide) (by decide) (addi 13 0 4)
    (by generalize a.preset = pr; cases pr <;> decide) (decode184 a.preset _ h184.board) (lantern_store_size.retireAddi _ _ h184.agree h184.board 13 0 4) rfl 13 (by decide)
    (s184.reg 0 + 4#64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h184.pc,h184.sp,rfl,rfl⟩)
  have x184 : s188.reg 13 = addr 4 := by rw [z184.value];simp [CPU.reg,addr]
  have m184 := z184.mem
  have k188 := k184.put z184 (by unfold Guard;decide)
  have b188 : Bank m a s188.mem (w) := by rw [m184]; exact b184
  obtain ⟨u192,s192,h192,p188,r188,wr188⟩ := storeOutput ha h188 (by decide) (by decide)
    13 12 0 (by generalize a.preset = pr; cases pr <;> decide) (decode188 a.preset _ h188.board)
    (fit he (i:=0) (by decide)) (aligned he 0) (by rw [z184.other 12 (by decide),g12];exact BitVec.add_zero _)
    (fun _ => Lantern.Proofs.OnTick.write (by decide)) (x:=4) x184 (by decide)
  have k192 : Held e s192 := fun d hd ne => (r188 _).trans (k188 d hd ne)
  have b192 := b188.put he (i:=0) (by decide) wr188
  obtain ⟨u196,s196,h196,p192,z192⟩ := writeReg h192 (by decide) (by decide) (addi 10 0 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode192 a.preset _ h192.board) (lantern_store_size.retireAddi _ _ h192.agree h192.board 10 0 0) rfl 10 (by decide)
    (s192.reg 0 + 0#64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  have x192 : s196.reg 10 = addr 0 := by rw [z192.value];simp [CPU.reg,addr]
  have m192 := z192.mem
  have k196 := k192.put z192 (by unfold Guard;decide)
  have b196 : Bank m a s196.mem (set (w) 0 4) := by rw [m192]; exact b192
  exact ⟨_,
    _,
    h196,
    ((p184.join p188).join p192),
    b196,
    k196,
    by rw [m192];rw [← m184];exact wr188,
    x192⟩

end Lantern.Proofs.RISCV64.OnTick
