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

theorem blockNextB (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).nextB i n s →
    ∃ t, (backend e m a).btest (i+1) n t ∧ (backend e m a).segment s t (ticksNextB .riscv64) := by
  intro s i n hi hs
  let s132 := s.cpu
  let u132 := s.sail
  obtain ⟨h132,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have pos : addr (node a i) + addr (stride a.preset) = addr (node a (i+1)) := by
    rw [addrPlus];simp [node,Nat.add_mul,Nat.add_assoc]
  obtain ⟨u136,s136,h136,p132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide) (addi 15 15 (if a.preset = .mainnet then 576 else 328)) (wide132 _) (decode132 _ _ h132.ready.board)
    (lantern_store_size.retireAddi _ _ h132.ready.agree h132.ready.board _ _ _) rfl 15 (by decide) (addr (node a (i+1))) (by change cpuPut (cpuAdvance s132 4) 15 (s132.reg 15 + (if a.preset = .mainnet then 576#12 else 328#12).signExtend 64) = _;rw [arg4];apply congrArg (cpuPut (cpuAdvance s132 4) 15);exact Eq.trans (by cases a.preset <;> rfl) pos) rfl
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := writeReg h136 (by decide) (by decide) (addi 16 16 4095) (wide136 _) (decode136 _ _ h136.ready.board)
    (lantern_store_size.retireAddi _ _ h136.ready.agree h136.ready.board _ _ _) rfl 16 (by decide) (addr n) (by
      change cpuPut (cpuAdvance s136 4) 16 (s136.reg 16 + (-addr 1)) = _
      rw [((k132 16 (by decide)).trans arg5),← BitVec.sub_eq_add_neg];exact congrArg (cpuPut (cpuAdvance s136 4) 16) ((addrMinus (by omega : 1 ≤ n+1)).trans (by simp))) rfl
  obtain ⟨u96,s96,h96,p140,k140,m140⟩ := jumpStep h140 (by decide) (by decide) (jump (-44)) (wide140 _) (decode140 _ _ h140.ready.board)
    (ProduceInSlashing.retireJump _ _ h140.ready.agree h140.ready.board (-44) (by decide) (h140.ready.even (by decide) (by decide))) 96 rfl (by
      change (({s140 with pc := s140.pc + (-44 : Addr)} : CPU)) = _
      rw [h140.ready.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨⟨u96,s96⟩,⟨h96,
      ((k140 11).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans arg0))),
      ((k140 12).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans arg1))),
      ((k140 13).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans arg2))),
      ((k140 14).trans ((k136 14 (by decide)).trans ((k132 14 (by decide)).trans arg3))),
      ((k140 15).trans ((k136 15 (by decide)).trans v132)),
      ((k140 16).trans v136),
      ((m140.trans (m136.trans m132))).trans mem⟩,
    (p132.join (p136.join p140))⟩

end Lantern.Proofs.RISCV64.BoostApplies
