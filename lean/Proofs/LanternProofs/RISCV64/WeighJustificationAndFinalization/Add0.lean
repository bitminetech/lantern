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

def add0Log (e : Env) (a : Args) : List Event := [
    rwEvent e 248 false (cell a 1) 8,
    quiet e 252,
    quiet e 256,
    quiet e 260]


theorem runAdd0 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 248 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.words 1).toNat+3 then 600 else 264) v t ∧
      Segment e u s v t (add0Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 13 = addr ((a.words 1).toNat+3) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s248 := s
  have h248 : Ready e a.preset 248 u s248 := h
  have k248 : Held e s248 := keep
  have b248 : s248.mem = s.mem := rfl
  obtain ⟨u252,s252,h252,p248,z248⟩ := load8 h248 (by decide) (by decide)
    13 (by decide) 17 8 (by generalize a.preset = pr; cases pr <;> decide) (decode248 a.preset _ h248.board) (cell a 1) (cellSpan he 1 (by decide)).fit (cellSpan he 1 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 1 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=8);unfold cell;omega)
  have x248 : s252.reg 13 = addr ((a.words 1).toNat) :=
    z248.value.trans (congrArg addr (show readLE s248.mem (cell a 1) 8 = (a.words 1).toNat from by rw [b248,orig];exact he.words 1 (by decide)))
  have m248 := z248.mem
  have k252 := k248.put z248 (by unfold Guard;decide)
  have b252 : s252.mem = s.mem := by rw [m248]
  obtain ⟨u256,s256,h256,p252,z252⟩ := writeReg h252 (by decide) (by decide) (addi 7 13 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode252 a.preset _ h252.board) (lantern_store_size.retireAddi _ _ h252.agree h252.board 7 13 0) rfl 7 (by decide)
    (s252.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h252.pc,h252.sp,rfl,rfl⟩)
  have x252 : s256.reg 7 = addr ((a.words 1).toNat) := by rw [z252.value,x248];exact BitVec.add_zero _
  have m252 := z252.mem
  have k256 := k252.put z252 (by unfold Guard;decide)
  have b256 : s256.mem = s.mem := by rw [m252];exact b252
  obtain ⟨u260,s260,h260,p256,z256⟩ := writeReg h256 (by decide) (by decide) (addi 13 13 3)
    (by generalize a.preset = pr; cases pr <;> decide) (decode256 a.preset _ h256.board) (lantern_store_size.retireAddi _ _ h256.agree h256.board 13 13 3) rfl 13 (by decide)
    (s256.reg 13 + (3 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h256.pc,h256.sp,rfl,rfl⟩)
  have x256 : s260.reg 13 = addr ((a.words 1).toNat+3) := by rw [z256.value,z252.other 13 (by decide),x248];exact plusAddr ((a.words 1).toNat) (3) ((a.words 1).toNat+3) (by rfl)
  have m256 := z256.mem
  have k260 := k256.put z256 (by unfold Guard;decide)
  have b260 : s260.mem = s.mem := by rw [m256];exact b256
  obtain ⟨u264,s264,h264,p260,m260,r260⟩ := jump260 h260 (2^64 ≤ (a.words 1).toNat+3) (by rw [x256,z256.other 7 (by decide),x252];exact carry _ _ (a.words 1).toNat_lt (show 3 < 2^64 by decide))
  have k264 : Held e s264 := fun d hd ne => (r260 _).trans (k260 d hd ne)
  have b264 : s264.mem = s.mem := by rw [m260];exact b260
  exact ⟨_,
    _,
    h264,
    (((p248.join p252).join p256).join p260),
    b264,
    k264,
    (by rw [r260 10, z256.other 10 (by decide), z252.other 10 (by decide), z248.other 10 (by decide), g10]),
    (by rw [r260 11, z256.other 11 (by decide), z252.other 11 (by decide), z248.other 11 (by decide), g11]),
    (by rw [r260 12, z256.other 12 (by decide), z252.other 12 (by decide), z248.other 12 (by decide), g12]),
    (by rw [r260 13, x256]),
    (by rw [r260 14, z256.other 14 (by decide), z252.other 14 (by decide), z248.other 14 (by decide), g14]),
    (by rw [r260 15, z256.other 15 (by decide), z252.other 15 (by decide), z248.other 15 (by decide), g15]),
    (by rw [r260 16, z256.other 16 (by decide), z252.other 16 (by decide), z248.other 16 (by decide), g16]),
    (by rw [r260 17, z256.other 17 (by decide), z252.other 17 (by decide), z248.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
