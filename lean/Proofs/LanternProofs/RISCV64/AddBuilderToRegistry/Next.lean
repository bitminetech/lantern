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

def nextLog (e : Env) (_a : Args) : List Event := [
    quiet e 52,
    quiet e 56,
    quiet e 60]


theorem runNext (_ha : admitted e m a)
    (h : Ready e a.preset 52 u s) (orig : s.mem = m)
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
    (g6 : s.reg 6 = addr (n+1)) :
    ∃ v t, Ready e a.preset 32 v t ∧
      Segment e u s v t (nextLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.key) ∧
      t.reg 12 = addr (a.version) ∧
      t.reg 13 = addr (a.recipient) ∧
      t.reg 14 = addr (a.amount) ∧
      t.reg 15 = addr (a.slot) ∧
      t.reg 17 = addr (field a) ∧
      t.reg 5 = addr (pos a (idx+1)) ∧
      t.reg 16 = addr (now m a) ∧
      t.reg 6 = addr (n) := by
  let s52 := s
  have h52 : Ready e a.preset 52 u s52 := h
  have k52 : Held e s52 := keep
  have b52 : s52.mem = m := orig
  obtain ⟨u56,s56,h56,p52,z52⟩ := writeReg h52 (by decide) (by decide) (addi 5 5 96)
    (by generalize a.preset = pr; cases pr <;> decide) (decode52 a.preset _ h52.board) (lantern_store_size.retireAddi _ _ h52.agree h52.board 5 5 96) rfl 5 (by decide)
    (s52.reg 5 + (96 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h52.pc,h52.sp,rfl,rfl⟩)
  have x52 : s56.reg 5 = addr (pos a (idx+1)) := by rw [z52.value,g5];exact nextPos a idx
  have m52 := z52.mem
  have k56 := k52.put z52 (by unfold Guard;decide)
  have b56 : s56.mem = m := by rw [m52];exact b52
  obtain ⟨u60,s60,h60,p56,z56⟩ := writeReg h56 (by decide) (by decide) (addi 6 6 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode56 a.preset _ h56.board) (lantern_store_size.retireAddi _ _ h56.agree h56.board 6 6 4095) rfl 6 (by decide)
    (s56.reg 6 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h56.pc,h56.sp,rfl,rfl⟩)
  have x56 : s60.reg 6 = addr (n) := by rw [z56.value,z52.other 6 (by decide),g6,show addr (n+1) = addr n + addr 1 from BitVec.ofNat_add n 1,BitVec.add_assoc];exact BitVec.add_zero _
  have m56 := z56.mem
  have k60 := k56.put z56 (by unfold Guard;decide)
  have b60 : s60.mem = m := by rw [m56];exact b56
  obtain ⟨u64,s64,h64,p60,m60,r60⟩ := jump60 h60
  have k64 : Held e s64 := fun d hd ne => (r60 _).trans (k60 d hd ne)
  have b64 : s64.mem = m := by rw [m60];exact b60
  exact ⟨_,
    _,
    h64,
    ((p52.join p56).join p60),
    b64,
    k64,
    (by rw [r60 10, z56.other 10 (by decide), z52.other 10 (by decide), g10]),
    (by rw [r60 11, z56.other 11 (by decide), z52.other 11 (by decide), g11]),
    (by rw [r60 12, z56.other 12 (by decide), z52.other 12 (by decide), g12]),
    (by rw [r60 13, z56.other 13 (by decide), z52.other 13 (by decide), g13]),
    (by rw [r60 14, z56.other 14 (by decide), z52.other 14 (by decide), g14]),
    (by rw [r60 15, z56.other 15 (by decide), z52.other 15 (by decide), g15]),
    (by rw [r60 17, z56.other 17 (by decide), z52.other 17 (by decide), g17]),
    (by rw [r60 5, z56.other 5 (by decide), x52]),
    (by rw [r60 16, z56.other 16 (by decide), z52.other 16 (by decide), g16]),
    (by rw [r60 6, x56])⟩

end Lantern.Proofs.RISCV64.AddBuilderToRegistry
