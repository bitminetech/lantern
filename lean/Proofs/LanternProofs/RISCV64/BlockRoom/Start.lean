import LanternProofs.BlockRoom.Backend
import LanternProofs.RISCV64.BlockRoom.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockStart (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vote t ∧ (backend e m a).segment s t (ticksStart .riscv64) := by
  intro s  hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,arg0,arg1,mem⟩ := hs
  let d := reloc e.base a
  obtain ⟨u4,s4,h4,p0,v0,k0,m0⟩ := writeReg h0 (by decide) (by decide)
    (tablePC d.hi) (wide0 _) (decode0 _ _ h0.ready.board)
    (retireUpper _ _ h0.ready.agree h0.ready.board _) rfl 15 (by decide)
    (s0.pc + (d.hi.append (0#12)).signExtend 64) rfl rfl
  obtain ⟨u8,s8,h8,p4,v4,k4,m4⟩ := writeReg h4 (by decide) (by decide)
    (addi 15 15 d.lo) (wide4 _) (decode4 _ _ h4.ready.board)
    (lantern_store_size.retireAddi _ _ h4.ready.agree h4.ready.board 15 15 d.lo) rfl 15 (by decide)
    (addr a.table) (by
      change cpuPut (cpuAdvance s4 4) 15 (s4.reg 15 + d.lo.signExtend 64) = _
      rw [v0,show s0.pc = e.base from h0.ready.pc.trans (BitVec.add_zero _),ha.1.reach]) rfl

  exact ⟨⟨u8,s8⟩,⟨h8,
      ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0)),
      ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans arg1)),
      v4,
      ((m4.trans m0)).trans mem⟩,
    (p0.join p4)⟩

end Lantern.Proofs.RISCV64.BlockRoom
