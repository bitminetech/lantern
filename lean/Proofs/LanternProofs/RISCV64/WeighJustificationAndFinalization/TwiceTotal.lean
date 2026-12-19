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

def twicetotalLog (e : Env) (a : Args) : List Event := [
    rwEvent e 32 false (a.totalPtr) 8,
    quiet e 36,
    quiet e 40,
    quiet e 44]


theorem runTwiceTotal (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 32 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.totalPtr))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g5 : s.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.total.toNat+a.total.toNat) then 600 else 48) v t ∧
      Segment e u s v t (twicetotalLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 13 = addr (a.currPtr) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 5 = addr ((a.left.toNat+a.left.toNat)+a.left.toNat) := by
  let s32 := s
  have h32 : Ready e a.preset 32 u s32 := h
  have k32 : Held e s32 := keep
  have b32 : s32.mem = s.mem := rfl
  obtain ⟨u36,s36,h36,p32,z32⟩ := load8 h32 (by decide) (by decide)
    11 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode32 a.preset _ h32.board) (a.totalPtr) (totalSpan he).fit (totalSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((totalSpan he).rd q hq))
    (by rw [g11];apply plusAddr (y:=0);omega)
  have x32 : s36.reg 11 = addr (a.total.toNat) :=
    z32.value.trans (congrArg addr (show readLE s32.mem (a.totalPtr) 8 = a.total.toNat from by rw [b32,orig];exact he.total))
  have m32 := z32.mem
  have k36 := k32.put z32 (by unfold Guard;decide)
  have b36 : s36.mem = s.mem := by rw [m32]
  obtain ⟨u40,s40,h40,p36,z36⟩ := writeReg h36 (by decide) (by decide) (addi 7 11 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode36 a.preset _ h36.board) (lantern_store_size.retireAddi _ _ h36.agree h36.board 7 11 0) rfl 7 (by decide)
    (s36.reg 11 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h36.pc,h36.sp,rfl,rfl⟩)
  have x36 : s40.reg 7 = addr (a.total.toNat) := by rw [z36.value,x32];exact BitVec.add_zero _
  have m36 := z36.mem
  have k40 := k36.put z36 (by unfold Guard;decide)
  have b40 : s40.mem = s.mem := by rw [m36];exact b36
  obtain ⟨u44,s44,h44,p40,z40⟩ := writeReg h40 (by decide) (by decide) (alu 11 11 11 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (lantern_store_size.retireAdd _ _ h40.agree h40.board 11 11 11) rfl 11 (by decide)
    (s40.reg 11 + s40.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h40.pc,h40.sp,rfl,rfl⟩)
  have x40 : s44.reg 11 = addr ((a.total.toNat+a.total.toNat)) := by rw [z40.value,z36.other 11 (by decide),x32];exact plusAddr (a.total.toNat) (a.total.toNat) ((a.total.toNat+a.total.toNat)) (by rfl)
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = s.mem := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,m44,r44⟩ := jump44 h44 (2^64 ≤ (a.total.toNat+a.total.toNat)) (by rw [x40,z40.other 7 (by decide),x36];exact carry _ _ a.total.toNat_lt a.total.toNat_lt)
  have k48 : Held e s48 := fun d hd ne => (r44 _).trans (k44 d hd ne)
  have b48 : s48.mem = s.mem := by rw [m44];exact b44
  exact ⟨_,
    _,
    h48,
    (((p32.join p36).join p40).join p44),
    b48,
    k48,
    (by rw [r44 10, z40.other 10 (by decide), z36.other 10 (by decide), z32.other 10 (by decide), g10]),
    (by rw [r44 11, x40]),
    (by rw [r44 13, z40.other 13 (by decide), z36.other 13 (by decide), z32.other 13 (by decide), g13]),
    (by rw [r44 14, z40.other 14 (by decide), z36.other 14 (by decide), z32.other 14 (by decide), g14]),
    (by rw [r44 5, z40.other 5 (by decide), z36.other 5 (by decide), z32.other 5 (by decide), g5])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
