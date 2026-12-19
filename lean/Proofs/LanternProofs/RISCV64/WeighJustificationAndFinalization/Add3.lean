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

def add3Log (e : Env) (a : Args) : List Event := [
    rwEvent e 380 false (cell a 6) 8,
    quiet e 384,
    quiet e 388,
    quiet e 392]


theorem runAdd3 (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem = m)
    (h : Ready e a.preset 380 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (src))
    (g12 : s.reg 12 = addr (pick a))
    (g14 : s.reg 14 = addr (a.out))
    (g15 : s.reg 15 = addr (current a))
    (g16 : s.reg 16 = addr (bits a))
    (g17 : s.reg 17 = addr (header a)) :
    ∃ v t, Ready e a.preset (if 2^64 ≤ (a.words 6).toNat+1 then 600 else 396) v t ∧
      Segment e u s v t (add3Log e a) ∧
      t.mem = s.mem ∧
      Held e t ∧
      t.reg 10 = addr (a.state) ∧
      t.reg 11 = addr (src) ∧
      t.reg 12 = addr (pick a) ∧
      t.reg 13 = addr ((a.words 6).toNat+1) ∧
      t.reg 14 = addr (a.out) ∧
      t.reg 15 = addr (current a) ∧
      t.reg 16 = addr (bits a) ∧
      t.reg 17 = addr (header a) := by
  let s380 := s
  have h380 : Ready e a.preset 380 u s380 := h
  have k380 : Held e s380 := keep
  have b380 : s380.mem = s.mem := rfl
  obtain ⟨u384,s384,h384,p380,z380⟩ := load8 h380 (by decide) (by decide)
    13 (by decide) 17 48 (by generalize a.preset = pr; cases pr <;> decide) (decode380 a.preset _ h380.board) (cell a 6) (cellSpan he 6 (by decide)).fit (cellSpan he 6 (by decide)).aligned
    (fun q hq => by rw [← ha.1.read]; exact ha.2.readPerm q ((cellSpan he 6 (by decide)).rd q hq))
    (by rw [g17];apply plusAddr (y:=48);unfold cell;omega)
  have x380 : s384.reg 13 = addr ((a.words 6).toNat) :=
    z380.value.trans (congrArg addr (show readLE s380.mem (cell a 6) 8 = (a.words 6).toNat from by rw [b380,orig];exact he.words 6 (by decide)))
  have m380 := z380.mem
  have k384 := k380.put z380 (by unfold Guard;decide)
  have b384 : s384.mem = s.mem := by rw [m380]
  obtain ⟨u388,s388,h388,p384,z384⟩ := writeReg h384 (by decide) (by decide) (addi 7 13 0)
    (by generalize a.preset = pr; cases pr <;> decide) (decode384 a.preset _ h384.board) (lantern_store_size.retireAddi _ _ h384.agree h384.board 7 13 0) rfl 7 (by decide)
    (s384.reg 13 + (0 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h384.pc,h384.sp,rfl,rfl⟩)
  have x384 : s388.reg 7 = addr ((a.words 6).toNat) := by rw [z384.value,x380];exact BitVec.add_zero _
  have m384 := z384.mem
  have k388 := k384.put z384 (by unfold Guard;decide)
  have b388 : s388.mem = s.mem := by rw [m384];exact b384
  obtain ⟨u392,s392,h392,p388,z388⟩ := writeReg h388 (by decide) (by decide) (addi 13 13 1)
    (by generalize a.preset = pr; cases pr <;> decide) (decode388 a.preset _ h388.board) (lantern_store_size.retireAddi _ _ h388.agree h388.board 13 13 1) rfl 13 (by decide)
    (s388.reg 13 + (1 : BitVec 12).signExtend 64) rfl (by rfl) (ds:=[]) (Event.mk.injEq .. |>.mpr ⟨h388.pc,h388.sp,rfl,rfl⟩)
  have x388 : s392.reg 13 = addr ((a.words 6).toNat+1) := by rw [z388.value,z384.other 13 (by decide),x380];exact plusAddr ((a.words 6).toNat) (1) ((a.words 6).toNat+1) (by rfl)
  have m388 := z388.mem
  have k392 := k388.put z388 (by unfold Guard;decide)
  have b392 : s392.mem = s.mem := by rw [m388];exact b388
  obtain ⟨u396,s396,h396,p392,m392,r392⟩ := jump392 h392 (2^64 ≤ (a.words 6).toNat+1) (by rw [x388,z388.other 7 (by decide),x384];exact carry _ _ (a.words 6).toNat_lt (show 1 < 2^64 by decide))
  have k396 : Held e s396 := fun d hd ne => (r392 _).trans (k392 d hd ne)
  have b396 : s396.mem = s.mem := by rw [m392];exact b392
  exact ⟨_,
    _,
    h396,
    (((p380.join p384).join p388).join p392),
    b396,
    k396,
    (by rw [r392 10, z388.other 10 (by decide), z384.other 10 (by decide), z380.other 10 (by decide), g10]),
    (by rw [r392 11, z388.other 11 (by decide), z384.other 11 (by decide), z380.other 11 (by decide), g11]),
    (by rw [r392 12, z388.other 12 (by decide), z384.other 12 (by decide), z380.other 12 (by decide), g12]),
    (by rw [r392 13, x388]),
    (by rw [r392 14, z388.other 14 (by decide), z384.other 14 (by decide), z380.other 14 (by decide), g14]),
    (by rw [r392 15, z388.other 15 (by decide), z384.other 15 (by decide), z380.other 15 (by decide), g15]),
    (by rw [r392 16, z388.other 16 (by decide), z384.other 16 (by decide), z380.other 16 (by decide), g16]),
    (by rw [r392 17, z388.other 17 (by decide), z384.other 17 (by decide), z380.other 17 (by decide), g17])⟩

end Lantern.Proofs.RISCV64.WeighJustificationAndFinalization
