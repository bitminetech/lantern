import LanternProofs.AttestationScore.Backend
import LanternProofs.RISCV64.AttestationScore.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.AttestationScore

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AttestationScore
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).initRows t ∧ (backend e m a).segment s t (ticksStart a .riscv64) := by
  intro s   hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,arg0,arg1,arg2,mem⟩ := hs
  obtain ⟨u4,s4,h4,p0,v0,k0,m0⟩ := loadInput ha he h0 (by decide) (by decide) 14 10 264 (by decide) (wide0 _) (decode0 _ _ h0.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [arg0];exact addrPlus _ 264) (Ancestor.start) (he.blocks)
  obtain ⟨u8,s8,h8,p4,v4,k4,m4⟩ := writeReg h4 (by decide) (by decide) (alu 14 14 10 .ADD) (wide4 _) (decode4 _ _ h4.ready.board)
    (lantern_store_size.retireAdd _ _ h4.ready.agree h4.ready.board _ _ _) rfl 14 (by decide) (addr (base a)) (by change cpuPut (cpuAdvance s4 4) 14 (s4.reg 14 + s4.reg 10) = _;rw [v0,((k0 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u12,s12,h12,p8,v8,k8,m8⟩ := loadInput ha he h8 (by decide) (by decide) 15 11 0 (by decide) (wide8 _) (decode8 _ _ h8.ready.board)
    (he.queryWord (i:=0) (by simp)) (by rw [((k4 11 (by decide)).trans ((k0 11 (by decide)).trans arg1))];exact BitVec.add_zero _) (offset a a.target) (he.requested)
  obtain ⟨u16,s16,h16,p12,v12,k12,m12⟩ := writeReg h12 (by decide) (by decide) (alu 15 15 14 .ADD) (wide12 _) (decode12 _ _ h12.ready.board)
    (lantern_store_size.retireAdd _ _ h12.ready.agree h12.ready.board _ _ _) rfl 15 (by decide) (addr (node a a.target)) (by change cpuPut (cpuAdvance s12 4) 15 (s12.reg 15 + s12.reg 14) = _;rw [v8,((k8 14 (by decide)).trans v4),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u20,s20,h20,p16,v16,k16,m16⟩ := loadInput ha he h16 (by decide) (by decide) 15 15 64 (by decide) (wide16 _) (decode16 _ _ h16.ready.board)
    (he.nodeWord he.live (by simp)) (by rw [v12];exact addrPlus _ 64) (targetSlot m a) (rfl)
  exact ⟨⟨u20,s20⟩,⟨h20,
      ((k16 10 (by decide)).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0))))),
      ((k16 11 (by decide)).trans ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans arg1))))),
      ((k16 12 (by decide)).trans ((k12 12 (by decide)).trans ((k8 12 (by decide)).trans ((k4 12 (by decide)).trans ((k0 12 (by decide)).trans arg2))))),
      ((k16 14 (by decide)).trans ((k12 14 (by decide)).trans ((k8 14 (by decide)).trans v4))),
      v16,
      ((m16.trans (m12.trans (m8.trans (m4.trans m0))))).trans mem⟩,
    (p0.join (p4.join (p8.join (p12.join p16))))⟩

end Lantern.Proofs.RISCV64.AttestationScore
