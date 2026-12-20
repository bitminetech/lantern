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

theorem blockNextV (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).nextV i n w s →
    ∃ t, (backend e m a).vtest (i+1) n w t ∧ (backend e m a).segment s t (ticksNextV .riscv64) := by
  intro s i n w hi hw hs
  let s56 := s.cpu
  let u56 := s.sail
  obtain ⟨h56,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have pos : addr (member a i) + addr (32) = addr (member a (i+1)) := by
    rw [addrPlus];simp [member,Nat.add_mul,Nat.add_assoc]
  obtain ⟨u60,s60,h60,p56,v56,k56,m56⟩ := writeReg h56 (by decide) (by decide) (addi 15 15 32) (wide56 _) (decode56 _ _ h56.ready.board)
    (lantern_store_size.retireAddi _ _ h56.ready.agree h56.ready.board _ _ _) rfl 15 (by decide) (addr (member a (i+1))) (by
      change cpuPut (cpuAdvance s56 4) 15 (s56.reg 15 + addr 32) = _
      rw [arg5];exact congrArg (cpuPut (cpuAdvance s56 4) 15) (pos)) rfl
  obtain ⟨u64,s64,h64,p60,v60,k60,m60⟩ := writeReg h60 (by decide) (by decide) (addi 16 16 4095) (wide60 _) (decode60 _ _ h60.ready.board)
    (lantern_store_size.retireAddi _ _ h60.ready.agree h60.ready.board _ _ _) rfl 16 (by decide) (addr n) (by
      change cpuPut (cpuAdvance s60 4) 16 (s60.reg 16 + (-addr 1)) = _
      rw [((k56 16 (by decide)).trans arg6),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s60 4) 16) ((addrMinus (by omega : 1 ≤ n+1)).trans (by simp))) rfl
  obtain ⟨u24,s24,h24,p64,k64,m64⟩ := jumpStep h64 (by decide) (by decide) (jump (-40)) (wide64 _) (decode64 _ _ h64.ready.board)
    (ProduceInSlashing.retireJump _ _ h64.ready.agree h64.ready.board (-40) (by decide) (h64.ready.even (by decide) (by decide))) 24 rfl (by
      change (({s64 with pc := s64.pc + (-40 : Addr)} : CPU)) = _
      rw [h64.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u24,s24⟩,⟨h24,
      ((k64 10).trans ((k60 10 (by decide)).trans ((k56 10 (by decide)).trans arg0))),
      ((k64 11).trans ((k60 11 (by decide)).trans ((k56 11 (by decide)).trans arg1))),
      ((k64 12).trans ((k60 12 (by decide)).trans ((k56 12 (by decide)).trans arg2))),
      ((k64 13).trans ((k60 13 (by decide)).trans ((k56 13 (by decide)).trans arg3))),
      ((k64 14).trans ((k60 14 (by decide)).trans ((k56 14 (by decide)).trans arg4))),
      ((k64 15).trans ((k60 15 (by decide)).trans v56)),
      ((k64 16).trans v60),
      ((k64 5).trans ((k60 5 (by decide)).trans ((k56 5 (by decide)).trans arg7))),
      ((k64 6).trans ((k60 6 (by decide)).trans ((k56 6 (by decide)).trans arg8))),
      ((m64.trans (m60.trans m56))).trans mem⟩,
    (p56.join (p60.join p64))⟩

end Lantern.Proofs.RISCV64.BoostApplies
