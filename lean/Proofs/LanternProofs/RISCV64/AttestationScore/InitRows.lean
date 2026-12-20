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

theorem blockInitRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).initRows s →
    ∃ t, (backend e m a).initSum t ∧ (backend e m a).segment s t (ticksInitRows a .riscv64) := by
  intro s   hs
  let s20 := s.cpu
  let u20 := s.sail
  obtain ⟨h20,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u24,s24,h24,p20,v20,k20,m20⟩ := loadInput ha he h20 (by decide) (by decide) 13 10 280 (by decide) (wide20 _) (decode20 _ _ h20.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [arg0];exact addrPlus _ 280) (a.valOffset) (he.vals)
  obtain ⟨u28,s28,h28,p24,v24,k24,m24⟩ := writeReg h24 (by decide) (by decide) (alu 13 13 10 .ADD) (wide24 _) (decode24 _ _ h24.ready.board)
    (lantern_store_size.retireAdd _ _ h24.ready.agree h24.ready.board _ _ _) rfl 13 (by decide) (addr (member a 0)) (by change cpuPut (cpuAdvance s24 4) 13 (s24.reg 13 + s24.reg 10) = _;rw [v20,((k20 10 (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u32,s32,h32,p28,v28,k28,m28⟩ := loadInput ha he h28 (by decide) (by decide) 16 10 288 (by decide) (wide28 _) (decode28 _ _ h28.ready.board)
    (he.headerWord (by decide) (by decide)) (by rw [((k24 10 (by decide)).trans ((k20 10 (by decide)).trans arg0))];exact addrPlus _ 288) (a.validators) (he.size)
  obtain ⟨u36,s36,h36,p32,v32,k32,m32⟩ := writeReg h32 (by decide) (by decide) (alu 16 16 16 .ADD) (wide32 _) (decode32 _ _ h32.ready.board)
    (lantern_store_size.retireAdd _ _ h32.ready.agree h32.ready.board _ _ _) rfl 16 (by decide) (addr (packed a.validators 0)) (by change cpuPut (cpuAdvance s32 4) 16 (s32.reg 16 + s32.reg 16) = _;rw [v28,addrPlus,show a.validators+a.validators = packed a.validators 0 by simp [packed,cap,Nat.mul_two]] <;> rfl) rfl
  exact ⟨⟨u36,s36⟩,⟨h36,
      ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11 (by decide)).trans ((k20 11 (by decide)).trans arg1)))),
      ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12 (by decide)).trans ((k20 12 (by decide)).trans arg2)))),
      ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans v24)),
      ((k32 14 (by decide)).trans ((k28 14 (by decide)).trans ((k24 14 (by decide)).trans ((k20 14 (by decide)).trans arg3)))),
      ((k32 15 (by decide)).trans ((k28 15 (by decide)).trans ((k24 15 (by decide)).trans ((k20 15 (by decide)).trans arg4)))),
      v32,
      ((m32.trans (m28.trans (m24.trans m20)))).trans mem⟩,
    (p20.join (p24.join (p28.join p32)))⟩

end Lantern.Proofs.RISCV64.AttestationScore
