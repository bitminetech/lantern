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

def add2Log (e : Env) (a : Args) : List Event := [
    rwEvent e 336 false (cell a 6) 8,
    quiet e 340,
    quiet e 344,
    quiet e 348]


theorem runAdd2 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 336 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.words 6).toNat+2 then 600 else 352) v t ∧
      Segment e u s v t (add2Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 13 = addr ((a.words 6).toNat+2) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s336 := s
  have h336 : Ready e a.preset 336 u s336 := h
  have k336 : Held e s336 := keep
  have b336 : s336.mem = s.mem := rfl
  obtain ⟨u340,s340,h340,p336,z336⟩ := load8 h336 (by decide) (by decide)
    13 (by decide) 17 48 (by generalize a.preset = pr; cases pr <;> decide) (decode336 a.preset _ h336.board) (cell a 6) (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 6 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=48);unfold cell;omega)
  have x336 : s340.reg 13 = addr ((a.words 6).toNat) :=
    z336.value.trans (congrArg addr (show readLE s336.mem (cell a 6) 8 = (a.words 6).toNat from by rw [b336,orig];exact he.words 6 (by decide)))
  have m336 := z336.mem
  have k340 := k336.put z336 (by unfold Guard;decide)
  have b340 : s340.mem = s.mem := by rw [m336]
  obtain ⟨u344,s344,h344,p340,z340⟩ := writeReg h340 (by decide) (by decide) (addi 7 13 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode340 a.preset _ h340.board) (lantern_store_size.retireAddi _ _ h340.agree h340.board 7 13 0) rfl 7 (by decide)
    (s340.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h340.pc,h340.sp,rfl,rfl⟩)
  have x340 : s344.reg 7 = addr ((a.words 6).toNat) := by rw [z340.value,x336];exact BitVec.add_zero _
  have m340 := z340.mem
  have k344 := k340.put z340 (by unfold Guard;decide)
  have b344 : s344.mem = s.mem := by rw [m340];exact b340
  obtain ⟨u348,s348,h348,p344,z344⟩ := writeReg h344 (by decide) (by decide) (addi 13 13 2)
    (by generalize a.preset = pr; cases pr <;> decide) (decode344 a.preset _ h344.board) (lantern_store_size.retireAddi _ _ h344.agree h344.board 13 13 2) rfl 13 (by decide)
    (s344.reg 13 + (2 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h344.pc,h344.sp,rfl,rfl⟩)
  have x344 : s348.reg 13 = addr ((a.words 6).toNat+2) := by rw [z344.value,z340.other 13 (by decide),x336];exact plusAddr ((a.words 6).toNat) (2) ((a.words 6).toNat+2) (by rfl)
  have m344 := z344.mem
  have k348 := k344.put z344 (by unfold Guard;decide)
  have b348 : s348.mem = s.mem := by rw [m344];exact b344
  obtain ⟨u352,s352,h352,p348,m348,r348⟩ := jump348 h348 (2^64 ≤ (a.words 6).toNat+2) (by rw [x344,z344.other 7 (by decide),x340];exact carry _ _ (a.words 6).toNat_lt (show 2 < 2^64 by decide))
  have k352 : Held e s352 := fun d hd ne => (r348 _).trans (k348 d hd ne)
  have b352 : s352.mem = s.mem := by rw [m348];exact b348
  exact ⟨_,
    _,
    h352,
    (((p336.join p340).join p344).join p348),
    b352,
    k352,
    (by rw [r348 10, z344.other 10 (by decide), z340.other 10 (by decide), z336.other 10 (by decide), g10]),
    (by rw [r348 11, z344.other 11 (by decide), z340.other 11 (by decide), z336.other 11 (by decide), g11]),
    (by rw [r348 12, z344.other 12 (by decide), z340.other 12 (by decide), z336.other 12 (by decide), g12]),
    (by rw [r348 13, x344]),
    (by rw [r348 14, z344.other 14 (by decide), z340.other 14 (by decide), z336.other 14 (by decide), g14]),
    (by rw [r348 15, z344.other 15 (by decide), z340.other 15 (by decide), z336.other 15 (by decide), g15]),
    (by rw [r348 16, z344.other 16 (by decide), z340.other 16 (by decide), z336.other 16 (by decide), g16]),
    (by rw [r348 17, z344.other 17 (by decide), z340.other 17 (by decide), z336.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
