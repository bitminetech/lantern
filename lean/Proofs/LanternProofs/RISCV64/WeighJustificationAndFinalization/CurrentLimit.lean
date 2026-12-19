import LanternProofs.JustificationSpans
import LanternProofs.RISCV64.WeighJustificationAndFinalization.CpuLemmas

noncomputable section
namespace Lantern.Proofs.RISCV64.WeighJustificationAndFinalization

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.WeighJustificationAndFinalization
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.WeighJustificationAndFinalization

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {src : Nat}

def currentlimitLog (e : Env) (_a : Args) : List Event := [
    quiet e 200,
    quiet e 204,
    quiet e 208,
    quiet e 212,
    quiet e 216]


theorem runCurrentLimit (_ha : admitted e m a) (_he : Entry m a)
    (h : Ready e a.preset 200 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g12 : s.reg 12 = addr (current a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a))
    (g5 : s.reg 5 = addr (firstSlot a (current a))) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ firstSlot a (current a)+history a then 600 else 220) v t ∧
      Segment e u s v t (currentlimitLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 12 = addr (current a) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a) ∧
      t.reg 17 = addr (header a) := by
  let s200 := s
  have h200 : Ready e a.preset 200 u s200 := h
  have k200 : Held e s200 := keep
  have b200 : s200.mem = s.mem := rfl
  obtain ⟨u204,s204,h204,p200,z200⟩ := writeReg h200 (by decide) (by decide) (addi 28 0 (if a.preset = .mainnet then 512 else 4))
    (by generalize a.preset = pr; cases pr <;> decide) (decode200 a.preset _ h200.board) (lantern_store_size.retireAddi _ _ h200.agree h200.board 28 0 (if a.preset = .mainnet then 512 else 4)) rfl 28 (by decide)
    (s200.reg 0 + ((if a.preset = .mainnet then 512 else 4) : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h200.pc,h200.sp,rfl,rfl⟩)
  have x200 : s204.reg 28 = addr (history a / 16) := by rw [z200.value,show s200.reg 0 = 0 from rfl];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m200 := z200.mem
  have k204 := k200.put z200 (by unfold Guard;decide)
  have b204 : s204.mem = s.mem := by rw [m200]
  obtain ⟨u208,s208,h208,p204,z204⟩ := writeReg h204 (by decide) (by decide) (shift 28 28 4 .SLLI)
    (by generalize a.preset = pr; cases pr <;> decide) (decode204 a.preset _ h204.board) (lantern_store_size.retireSll _ _ h204.agree h204.board 28 28 4) rfl 28 (by decide)
    (s204.reg 28 <<< (4:Nat)) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h204.pc,h204.sp,rfl,rfl⟩)
  have x204 : s208.reg 28 = addr (history a) := by rw [z204.value,x200];unfold history;generalize a.preset = pr;cases pr <;> rfl
  have m204 := z204.mem
  have k208 := k204.put z204 (by unfold Guard;decide)
  have b208 : s208.mem = s.mem := by rw [m204];exact b204
  obtain ⟨u212,s212,h212,p208,z208⟩ := writeReg h208 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode208 a.preset _ h208.board) (lantern_store_size.retireAddi _ _ h208.agree h208.board 7 5 0) rfl 7 (by decide)
    (s208.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h208.pc,h208.sp,rfl,rfl⟩)
  have x208 : s212.reg 7 = addr (firstSlot a (current a)) := by rw [z208.value,z204.other 5 (by decide),z200.other 5 (by decide),g5];exact BitVec.add_zero _
  have m208 := z208.mem
  have k212 := k208.put z208 (by unfold Guard;decide)
  have b212 : s212.mem = s.mem := by rw [m208];exact b208
  obtain ⟨u216,s216,h216,p212,z212⟩ := writeReg h212 (by decide) (by decide) (alu 5 5 28 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode212 a.preset _ h212.board) (lantern_store_size.retireAdd _ _ h212.agree h212.board 5 5 28) rfl 5 (by decide)
    (s212.reg 5 + s212.reg 28) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h212.pc,h212.sp,rfl,rfl⟩)
  have x212 : s216.reg 5 = addr (firstSlot a (current a)+history a) := by rw [z212.value,z208.other 5 (by decide),z204.other 5 (by decide),z200.other 5 (by decide),g5,z208.other 28 (by decide),x204];exact plusAddr (firstSlot a (current a)) (history a) (firstSlot a (current a)+history a) (by rfl)
  have m212 := z212.mem
  have k216 := k212.put z212 (by unfold Guard;decide)
  have b216 : s216.mem = s.mem := by rw [m212];exact b212
  obtain ⟨u220,s220,h220,p216,m216,r216⟩ := jump216 h216 (2^64 ≤ firstSlot a (current a)+history a) (by rw [x212,z212.other 7 (by decide),x208];exact carry _ _ (firstLt (a:=a) (Nat.sub_le _ 1) (Nat.le_refl _)) (show history a < 2^64 by have := params a;omega))
  have k220 : Held e s220 := fun d hd ne => (r216 _).trans (k216 d hd ne)
  have b220 : s220.mem = s.mem := by rw [m216];exact b216
  exact ⟨_,
    _,
    h220,
    ((((p200.join p204).join p208).join p212).join p216),
    b220,
    k220,
    (by rw [r216 10, z212.other 10 (by decide), z208.other 10 (by decide), z204.other 10 (by decide), z200.other 10 (by decide), g10]),
    (by rw [r216 12, z212.other 12 (by decide), z208.other 12 (by decide), z204.other 12 (by decide), z200.other 12 (by decide), g12]),
    (by rw [r216 14, z212.other 14 (by decide), z208.other 14 (by decide), z204.other 14 (by decide), z200.other 14 (by decide), g14]),
    (by rw [r216 15, z212.other 15 (by decide), z208.other 15 (by decide), z204.other 15 (by decide), z200.other 15 (by decide), g15]),
    (by rw [r216 16, z212.other 16 (by decide), z208.other 16 (by decide), z204.other 16 (by decide), z200.other 16 (by decide), g16]),
    (by rw [r216 17, z212.other 17 (by decide), z208.other 17 (by decide), z204.other 17 (by decide), z200.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
