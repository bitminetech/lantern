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

def add1Log (e : Env) (a : Args) : List Event := [
    rwEvent e 292 false (cell a 1) 8,
    quiet e 296,
    quiet e 300,
    quiet e 304]


theorem runAdd1 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 292 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.words 1).toNat+2 then 600 else 308) v t ∧
      Segment e u s v t (add1Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 13 = addr ((a.words 1).toNat+2) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s292 := s
  have h292 : Ready e a.preset 292 u s292 := h
  have k292 : Held e s292 := keep
  have b292 : s292.mem = s.mem := rfl
  obtain ⟨u296,s296,h296,p292,z292⟩ := load8 h292 (by decide) (by decide)
    13 (by decide) 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode292 a.preset _ h292.board) (cell a 1) (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 1 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=8);unfold cell;omega)
  have x292 : s296.reg 13 = addr ((a.words 1).toNat) :=
    z292.value.trans (congrArg addr (show readLE s292.mem (cell a 1) 8 = (a.words 1).toNat from by rw [b292,orig];exact he.words 1 (by decide)))
  have m292 := z292.mem
  have k296 := k292.put z292 (by unfold Guard;decide)
  have b296 : s296.mem = s.mem := by rw [m292]
  obtain ⟨u300,s300,h300,p296,z296⟩ := writeReg h296 (by decide) (by decide) (addi 7 13 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode296 a.preset _ h296.board) (lantern_store_size.retireAddi _ _ h296.agree h296.board 7 13 0) rfl 7 (by decide)
    (s296.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h296.pc,h296.sp,rfl,rfl⟩)
  have x296 : s300.reg 7 = addr ((a.words 1).toNat) := by rw [z296.value,x292];exact BitVec.add_zero _
  have m296 := z296.mem
  have k300 := k296.put z296 (by unfold Guard;decide)
  have b300 : s300.mem = s.mem := by rw [m296];exact b296
  obtain ⟨u304,s304,h304,p300,z300⟩ := writeReg h300 (by decide) (by decide) (addi 13 13 2)
    (by generalize a.preset = pr; cases pr <;> decide) (decode300 a.preset _ h300.board) (lantern_store_size.retireAddi _ _ h300.agree h300.board 13 13 2) rfl 13 (by decide)
    (s300.reg 13 + (2 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h300.pc,h300.sp,rfl,rfl⟩)
  have x300 : s304.reg 13 = addr ((a.words 1).toNat+2) := by rw [z300.value,z296.other 13 (by decide),x292];exact plusAddr ((a.words 1).toNat) (2) ((a.words 1).toNat+2) (by rfl)
  have m300 := z300.mem
  have k304 := k300.put z300 (by unfold Guard;decide)
  have b304 : s304.mem = s.mem := by rw [m300];exact b300
  obtain ⟨u308,s308,h308,p304,m304,r304⟩ := jump304 h304 (2^64 ≤ (a.words 1).toNat+2) (by rw [x300,z300.other 7 (by decide),x296];exact carry _ _ (a.words 1).toNat_lt (show 2 < 2^64 by decide))
  have k308 : Held e s308 := fun d hd ne => (r304 _).trans (k304 d hd ne)
  have b308 : s308.mem = s.mem := by rw [m304];exact b304
  exact ⟨_,
    _,
    h308,
    (((p292.join p296).join p300).join p304),
    b308,
    k308,
    (by rw [r304 10, z300.other 10 (by decide), z296.other 10 (by decide), z292.other 10 (by decide), g10]),
    (by rw [r304 11, z300.other 11 (by decide), z296.other 11 (by decide), z292.other 11 (by decide), g11]),
    (by rw [r304 12, z300.other 12 (by decide), z296.other 12 (by decide), z292.other 12 (by decide), g12]),
    (by rw [r304 13, x300]),
    (by rw [r304 14, z300.other 14 (by decide), z296.other 14 (by decide), z292.other 14 (by decide), g14]),
    (by rw [r304 15, z300.other 15 (by decide), z296.other 15 (by decide), z292.other 15 (by decide), g15]),
    (by rw [r304 16, z300.other 16 (by decide), z296.other 16 (by decide), z292.other 16 (by decide), g16]),
    (by rw [r304 17, z300.other 17 (by decide), z296.other 17 (by decide), z292.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
