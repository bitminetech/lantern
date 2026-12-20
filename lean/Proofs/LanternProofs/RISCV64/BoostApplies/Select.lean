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

theorem blockSelect (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).select i n w s →
    ∃ t, (if Lantern.Reference.BoostApplies.flags m a i = 18 then (backend e m a).invalid t else (backend e m a).present i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .riscv64) := by
  intro s i n w hi hw hs
  let s28 := s.cpu
  let u28 := s.sail
  obtain ⟨h28,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 22 = addr (Lantern.Reference.BoostApplies.flags m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨u32,s32,h32,p28,v28,k28,m28⟩ := loadInput ha he h28 (by decide) (by decide) 17 15 24 (by decide) (wide28 _) (decode28 _ _ h28.ready.board)
    (he.memberWord (by omega) (Or.inr rfl)) (by rw [arg5];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨u36,s36,h36,p32,v32,k32,m32⟩ := writeReg h32 (by decide) (by decide) (.Make_instruction_I (.ITYPE (22,.Regidx 17,.Regidx 17,.ANDI))) (wide32 _) (decode32 _ _ h32.ready.board)
    (lantern_seen_size.retireAndi _ _ h32.ready.agree h32.ready.board 17 17 22) rfl 17 (by decide) (addr (Lantern.Reference.BoostApplies.flags m a i)) (by change cpuPut (cpuAdvance s32 4) 17 (s32.reg 17 &&& addr 22) = _;rw [v28,bits]) rfl
  have hx : Lantern.Reference.BoostApplies.flags m a i < cap := by unfold Lantern.Reference.BoostApplies.flags;exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 18 < cap := by decide
  have hh : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) ↔ Lantern.Reference.BoostApplies.flags m a i = 18 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : Lantern.Reference.BoostApplies.flags m a i = 18
  · simp only [ite_eq_left ok]
    have same : addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := hh.mpr ok
    obtain ⟨u180,s180,h180,p36,k36,m36⟩ := jumpStep h36 (by decide) (by decide) (br 17 5 144 .BEQ) (wide36 _) (decode36 _ _ h36.ready.board)
      (ProduceInSlashing.retireBeq _ _ h36.ready.agree h36.ready.board 17 5 (144) (by decide) (h36.ready.even (by decide) (by decide))) 180 rfl (by
        change (if decide (s36.reg 17 = s36.reg 5) then ({s36 with pc := s36.pc + (144 : Addr)} : CPU) else cpuAdvance s36 4) = _
        simp only [decide_eq_true (show s36.reg 17 = s36.reg 5 by rw [v32,((k32 5 (by decide)).trans ((k28 5 (by decide)).trans arg7))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h36.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
        ((m36.trans (m32.trans m28))).trans mem⟩,
      (p28.join (p32.join p36))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (Lantern.Reference.BoostApplies.flags m a i) = addr (18) := fun eq => ok (hh.mp eq)
    obtain ⟨u40,s40,h40,p36,k36,m36⟩ := jumpStep h36 (by decide) (by decide) (br 17 5 144 .BEQ) (wide36 _) (decode36 _ _ h36.ready.board)
      (ProduceInSlashing.retireBeq _ _ h36.ready.agree h36.ready.board 17 5 (144) (by decide) (h36.ready.even (by decide) (by decide))) 40 rfl (by
        change (if decide (s36.reg 17 = s36.reg 5) then ({s36 with pc := s36.pc + (144 : Addr)} : CPU) else cpuAdvance s36 4) = _
        simp only [decide_eq_false (show ¬s36.reg 17 = s36.reg 5 by rw [v32,((k32 5 (by decide)).trans ((k28 5 (by decide)).trans arg7))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s36.pc + 4#64 = e.base + addr 40 := advanceAt h36.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u40,s40⟩,⟨h40,
        ((k36 10).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans arg0))),
        ((k36 11).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans arg1))),
        ((k36 12).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans arg2))),
        ((k36 13).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans arg3))),
        ((k36 14).trans ((k32 14 (by decide)).trans ((k28 14 (by decide)).trans arg4))),
        ((k36 15).trans ((k32 15 (by decide)).trans ((k28 15 (by decide)).trans arg5))),
        ((k36 16).trans ((k32 16 (by decide)).trans ((k28 16 (by decide)).trans arg6))),
        ((k36 5).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans arg7))),
        ((k36 6).trans ((k32 6 (by decide)).trans ((k28 6 (by decide)).trans arg8))),
        ((k36 17).trans v32),
        ((m36.trans (m32.trans m28))).trans mem⟩,
      (p28.join (p32.join p36))⟩

end Lantern.Proofs.RISCV64.BoostApplies
