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

def doublerightLog (e : Env) (a : Args) : List Event := [
    rwEvent e 144 false (a.currPtr) 8,
    quiet e 148,
    quiet e 152,
    quiet e 156,
    quiet e 160]


theorem runDoubleRight (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 144 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr ((a.total.toNat+a.total.toNat)))
    (g12 : s.reg 12 = addr (prevPick a))
    (g13 : s.reg 13 = addr (a.currPtr))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (before a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.right.toNat+a.right.toNat) then 600 else 164) v t ∧
      Segment e u s v t (doublerightLog e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr ((a.total.toNat+a.total.toNat)) ∧
      t.reg 12 = addr (prevPick a) ∧
      t.reg 13 = addr (a.right.toNat) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (before a) ∧
      t.reg 17 = addr (header a) ∧
      t.reg 5 = addr ((a.right.toNat+a.right.toNat)) := by
  let s144 := s
  have h144 : Ready e a.preset 144 u s144 := h
  have k144 : Held e s144 := keep
  have b144 : s144.mem = s.mem := rfl
  obtain ⟨u148,s148,h148,p144,z144⟩ := load8 h144 (by decide) (by decide)
    13 (by decide) 13 0 (by generalize a.preset = pr; cases pr <;> decide) (decode144 a.preset _ h144.board) (a.currPtr) (currSpan he).fit (currSpan he).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((currSpan he).rd q hq))
    (by rw [g13];apply plusAddr (y:=0);omega)
  have x144 : s148.reg 13 = addr (a.right.toNat) :=
    z144.value.trans (congrArg addr (show readLE s144.mem (a.currPtr) 8 = a.right.toNat from by rw [b144,orig];exact he.right))
  have m144 := z144.mem
  have k148 := k144.put z144 (by unfold Guard;decide)
  have b148 : s148.mem = s.mem := by rw [m144]
  obtain ⟨u152,s152,h152,p148,z148⟩ := writeReg h148 (by decide) (by decide) (addi 5 13 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode148 a.preset _ h148.board) (lantern_store_size.retireAddi _ _ h148.agree h148.board 5 13 0) rfl 5 (by decide)
    (s148.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h148.pc,h148.sp,rfl,rfl⟩)
  have x148 : s152.reg 5 = addr (a.right.toNat) := by rw [z148.value,x144];exact BitVec.add_zero _
  have m148 := z148.mem
  have k152 := k148.put z148 (by unfold Guard;decide)
  have b152 : s152.mem = s.mem := by rw [m148];exact b148
  obtain ⟨u156,s156,h156,p152,z152⟩ := writeReg h152 (by decide) (by decide) (addi 7 5 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode152 a.preset _ h152.board) (lantern_store_size.retireAddi _ _ h152.agree h152.board 7 5 0) rfl 7 (by decide)
    (s152.reg 5 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h152.pc,h152.sp,rfl,rfl⟩)
  have x152 : s156.reg 7 = addr (a.right.toNat) := by rw [z152.value,x148];exact BitVec.add_zero _
  have m152 := z152.mem
  have k156 := k152.put z152 (by unfold Guard;decide)
  have b156 : s156.mem = s.mem := by rw [m152];exact b152
  obtain ⟨u160,s160,h160,p156,z156⟩ := writeReg h156 (by decide) (by decide) (alu 5 5 13 .ADD)
    (by generalize a.preset = pr; cases pr <;> decide) (decode156 a.preset _ h156.board) (lantern_store_size.retireAdd _ _ h156.agree h156.board 5 5 13) rfl 5 (by decide)
    (s156.reg 5 + s156.reg 13) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h156.pc,h156.sp,rfl,rfl⟩)
  have x156 : s160.reg 5 = addr ((a.right.toNat+a.right.toNat)) := by rw [z156.value,z152.other 5 (by decide),x148,z152.other 13 (by decide),z148.other 13 (by decide),x144];exact plusAddr (a.right.toNat) (a.right.toNat) ((a.right.toNat+a.right.toNat)) (by rfl)
  have m156 := z156.mem
  have k160 := k156.put z156 (by unfold Guard;decide)
  have b160 : s160.mem = s.mem := by rw [m156];exact b156
  obtain ⟨u164,s164,h164,p160,m160,r160⟩ := jump160 h160 (2^64 ≤ (a.right.toNat+a.right.toNat)) (by rw [x156,z156.other 7 (by decide),x152];exact carry _ _ a.right.toNat_lt a.right.toNat_lt)
  have k164 : Held e s164 := fun d hd ne => (r160 _).trans (k160 d hd ne)
  have b164 : s164.mem = s.mem := by rw [m160];exact b160
  exact ⟨_,
    _,
    h164,
    ((((p144.join p148).join p152).join p156).join p160),
    b164,
    k164,
    (by rw [r160 10, z156.other 10 (by decide), z152.other 10 (by decide), z148.other 10 (by decide), z144.other 10 (by decide), g10]),
    (by rw [r160 11, z156.other 11 (by decide), z152.other 11 (by decide), z148.other 11 (by decide), z144.other 11 (by decide), g11]),
    (by rw [r160 12, z156.other 12 (by decide), z152.other 12 (by decide), z148.other 12 (by decide), z144.other 12 (by decide), g12]),
    (by rw [r160 13, z156.other 13 (by decide), z152.other 13 (by decide), z148.other 13 (by decide), x144]),
    (by rw [r160 14, z156.other 14 (by decide), z152.other 14 (by decide), z148.other 14 (by decide), z144.other 14 (by decide), g14]),
    (by rw [r160 15, z156.other 15 (by decide), z152.other 15 (by decide), z148.other 15 (by decide), z144.other 15 (by decide), g15]),
    (by rw [r160 16, z156.other 16 (by decide), z152.other 16 (by decide), z148.other 16 (by decide), z144.other 16 (by decide), g16]),
    (by rw [r160 17, z156.other 17 (by decide), z152.other 17 (by decide), z148.other 17 (by decide), z144.other 17 (by decide), g17]),
    (by rw [r160 5, x156])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
