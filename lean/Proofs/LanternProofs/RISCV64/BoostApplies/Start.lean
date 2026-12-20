import LanternProofs.BoostApplies.Backend
import LanternProofs.RISCV64.BoostApplies.Frame

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

theorem blockStart (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s →
    ∃ t, (backend e m a).vtest 0 a.validators (score m a) t ∧ (backend e m a).segment s t (ticksStart a .riscv64) := by
  intro s  hs
  let s0 := s.cpu
  let u0 := s.sail
  obtain ⟨h0,arg0,arg1,arg2,arg3,mem⟩ := hs
  obtain ⟨u4,s4,h4,p0,v0,k0,m0⟩ := loadInput ha he h0 (by decide) (by decide) 14 12 8 (by decide) (wide0 _) (decode0 _ _ h0.ready.board)
    (he.scoreWord (Or.inr rfl)) (by rw [arg2];exact addrPlus _ 8) (score m a) (rfl)
  obtain ⟨u8,s8,h8,p4,v4,k4,m4⟩ := loadInput ha he h4 (by decide) (by decide) 15 10 280 (by decide) (wide4 _) (decode4 _ _ h4.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [((k0 10 (by decide)).trans arg0)];exact addrPlus _ 280) (a.valOffset) (he.vals)
  obtain ⟨u12,s12,h12,p8,v8,k8,m8⟩ := writeReg h8 (by decide) (by decide) (alu 15 15 10 .ADD) (wide8 _) (decode8 _ _ h8.ready.board)
    (lantern_store_size.retireAdd _ _ h8.ready.agree h8.ready.board _ _ _) rfl 15 (by decide) (addr (member a 0)) (by change cpuPut (cpuAdvance s8 4) 15 (s8.reg 15 + s8.reg 10) = _;rw [v4,((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u16,s16,h16,p12,v12,k12,m12⟩ := loadInput ha he h12 (by decide) (by decide) 16 10 288 (by decide) (wide12 _) (decode12 _ _ h12.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0)))];exact addrPlus _ 288) (a.validators) (he.size)
  obtain ⟨u20,s20,h20,p16,v16,k16,m16⟩ := writeReg h16 (by decide) (by decide) (addi 5 0 18) (wide16 _) (decode16 _ _ h16.ready.board)
    (lantern_store_size.retireAddi _ _ h16.ready.agree h16.ready.board _ _ _) rfl 5 (by decide) (addr 18) (rfl) rfl
  obtain ⟨u24,s24,h24,p20,v20,k20,m20⟩ := writeReg h20 (by decide) (by decide) (addi 6 0 22) (wide20 _) (decode20 _ _ h20.ready.board)
    (lantern_store_size.retireAddi _ _ h20.ready.agree h20.ready.board _ _ _) rfl 6 (by decide) (addr 22) (rfl) rfl
  exact ⟨⟨u24,s24⟩,⟨h24,
      ((k20 10 (by decide)).trans ((k16 10 (by decide)).trans ((k12 10 (by decide)).trans ((k8 10 (by decide)).trans ((k4 10 (by decide)).trans ((k0 10 (by decide)).trans arg0)))))),
      ((k20 11 (by decide)).trans ((k16 11 (by decide)).trans ((k12 11 (by decide)).trans ((k8 11 (by decide)).trans ((k4 11 (by decide)).trans ((k0 11 (by decide)).trans arg1)))))),
      ((k20 12 (by decide)).trans ((k16 12 (by decide)).trans ((k12 12 (by decide)).trans ((k8 12 (by decide)).trans ((k4 12 (by decide)).trans ((k0 12 (by decide)).trans arg2)))))),
      ((k20 13 (by decide)).trans ((k16 13 (by decide)).trans ((k12 13 (by decide)).trans ((k8 13 (by decide)).trans ((k4 13 (by decide)).trans ((k0 13 (by decide)).trans arg3)))))),
      ((k20 14 (by decide)).trans ((k16 14 (by decide)).trans ((k12 14 (by decide)).trans ((k8 14 (by decide)).trans ((k4 14 (by decide)).trans v0))))),
      ((k20 15 (by decide)).trans ((k16 15 (by decide)).trans ((k12 15 (by decide)).trans v8))),
      ((k20 16 (by decide)).trans ((k16 16 (by decide)).trans v12)),
      ((k20 5 (by decide)).trans v16),
      v20,
      ((m20.trans (m16.trans (m12.trans (m8.trans (m4.trans m0)))))).trans mem⟩,
    (p0.join (p4.join (p8.join (p12.join (p16.join p20)))))⟩

end Lantern.Proofs.RISCV64.BoostApplies
