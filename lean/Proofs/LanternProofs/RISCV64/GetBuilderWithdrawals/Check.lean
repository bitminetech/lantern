import LanternProofs.GetBuilderWithdrawals
import LanternProofs.RISCV64.GetBuilderWithdrawals.Branches

noncomputable section
namespace Lantern.Proofs.RISCV64.GetBuilderWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetBuilderWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetBuilderWithdrawals

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}

def checkLog (e : Env) (a : Args) : List Event := [
    rwEvent e 40 false (a.number) 8,
    quiet e 44,
    quiet e 48,
    quiet e 52]


theorem runCheck (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a.preset 40 u s) (orig : s.mem = m)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.number))
    (g13 : s.reg 13 = addr (a.out))
    (g15 : s.reg 15 = addr (field a))
    (g12 : s.reg 12 = addr (count a)) :
    ∃ v t, Ready e a.preset (if room a < count a then 192 else 56) v t ∧
      Segment e u s v t (checkLog e a) ∧
      t.mem = m ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (a.first) ∧
      t.reg 13 = addr (a.out) ∧
      t.reg 15 = addr (field a) ∧
      t.reg 12 = addr (count a) := by
  let s40 := s
  have h40 : Ready e a.preset 40 u s40 := h
  have k40 : Held e s40 := keep
  have b40 : s40.mem = m := orig
  obtain ⟨u44,s44,h44,p40,z40⟩ := load8 h40 (by decide) (by decide)
    11 (by decide) 11 0 (by generalize a.preset = pr; cases pr <;> decide) (decode40 a.preset _ h40.board) (a.number) (indexSpan he).fit (indexSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((indexSpan he).rd q hq))
    (by rw [g11];exact BitVec.add_zero _)
  have x40 : s44.reg 11 = addr (a.first) :=
    z40.value.trans (congrArg addr (show readLE s40.mem (a.number) 8 = a.first from by rw [b40];exact he.index))
  have m40 := z40.mem
  have k44 := k40.put z40 (by unfold Guard;decide)
  have b44 : s44.mem = m := by rw [m40];exact b40
  obtain ⟨u48,s48,h48,p44,z44⟩ := writeReg h44 (by decide) (by decide) (addi 14 0 4095)
    (by generalize a.preset = pr; cases pr <;> decide) (decode44 a.preset _ h44.board) (lantern_store_size.retireAddi _ _ h44.agree h44.board 14 0 4095) rfl 14 (by decide)
    (s44.reg 0 + (4095 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h44.pc,h44.sp,rfl,rfl⟩)
  have x44 : s48.reg 14 = addr (2^64-1) := by rw [z44.value,show s44.reg 0 = 0 from rfl];rfl
  have m44 := z44.mem
  have k48 := k44.put z44 (by unfold Guard;decide)
  have b48 : s48.mem = m := by rw [m44];exact b44
  obtain ⟨u52,s52,h52,p48,z48⟩ := writeReg h48 (by decide) (by decide) (alu 14 14 11 .SUB)
    (by generalize a.preset = pr; cases pr <;> decide) (decode48 a.preset _ h48.board) (lantern_validator_room.retireSub _ _ h48.agree h48.board 14 14 11) rfl 14 (by decide)
    (s48.reg 14 - s48.reg 11) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h48.pc,h48.sp,rfl,rfl⟩)
  have x48 : s52.reg 14 = addr (room a) := by rw [z48.value,x44,z44.other 11 (by decide),x40];exact roomEq he
  have m48 := z48.mem
  have k52 := k48.put z48 (by unfold Guard;decide)
  have b52 : s52.mem = m := by rw [m48];exact b48
  obtain ⟨u56,s56,h56,p52,m52,r52⟩ := jump52 h52 (room a < count a) (by rw [x48,z48.other 12 (by decide),z44.other 12 (by decide),z40.other 12 (by decide),g12,AddBuilderToRegistry.addrVal (roomLt a),AddBuilderToRegistry.addrVal (countLt a)])
  have k56 : Held e s56 := fun d hd ne => (r52 _).trans (k52 d hd ne)
  have b56 : s56.mem = m := by rw [m52];exact b52
  exact ⟨_,
    _,
    h56,
    (((p40.join p44).join p48).join p52),
    b56,
    k56,
    (by rw [r52 10, z48.other 10 (by decide), z44.other 10 (by decide), z40.other 10 (by decide), g10]),
    (by rw [r52 11, z48.other 11 (by decide), z44.other 11 (by decide), x40]),
    (by rw [r52 13, z48.other 13 (by decide), z44.other 13 (by decide), z40.other 13 (by decide), g13]),
    (by rw [r52 15, z48.other 15 (by decide), z44.other 15 (by decide), z40.other 15 (by decide), g15]),
    (by rw [r52 12, z48.other 12 (by decide), z44.other 12 (by decide), z40.other 12 (by decide), g12])⟩

end Lantern.Proofs.RISCV64.GetBuilderWithdrawals
