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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → w < cap → (backend e m a).addWeight i n w s →
    ∃ t, (if w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).overflow t) ∧ (backend e m a).segment s t (ticksAddWeight a i .riscv64) := by
  intro s i n w hi hw hs
  let s44 := s.cpu
  let u44 := s.sail
  obtain ⟨h44,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,mem⟩ := hs
  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  obtain ⟨u48,s48,h48,p44,v44,k44,m44⟩ := loadInput ha he h44 (by decide) (by decide) 17 15 16 (by decide) (wide44 _) (decode44 _ _ h44.ready.board)
    (he.memberWord (by omega) (Or.inl rfl)) (by rw [arg5];exact addrPlus _ 16) (balance m a i) (rfl)
  obtain ⟨u52,s52,h52,p48,v48,k48,m48⟩ := writeReg h48 (by decide) (by decide) (alu 14 14 17 .ADD) (wide48 _) (decode48 _ _ h48.ready.board)
    (lantern_store_size.retireAdd _ _ h48.ready.agree h48.ready.board _ _ _) rfl 14 (by decide) (addr (w+balance m a i)) (by change cpuPut (cpuAdvance s48 4) 14 (s48.reg 14 + s48.reg 17) = _;rw [((k44 14 (by decide)).trans arg4),v44,addrPlus] <;> rfl) rfl
  by_cases ok : w + balance m a i < cap
  · simp only [ite_eq_left ok]
    obtain ⟨u56,s56,h56,p52,k52,m52⟩ := jumpStep h52 (by decide) (by decide) (br 14 17 120 .BLTU) (wide52 _) (decode52 _ _ h52.ready.board)
      (lantern_store_size.retireBltu _ _ h52.ready.agree h52.ready.board 14 17 (120) (by apply access0_of_mod2; change (s52.pc + addr 120).toNat%2 = 0;rw [h52.ready.pc,BitVec.add_assoc,addrPlus,pcNat h52.ready.code (by decide)];have := h52.ready.code.aligned;omega)) 56 rfl (by
        change (if decide ((s52.reg 14).toNat < (s52.reg 17).toNat) then ({s52 with pc := s52.pc + (120 : Addr)} : CPU) else cpuAdvance s52 4) = _
        simp only [decide_eq_false (show ¬(s52.reg 14).toNat < (s52.reg 17).toNat by rw [v48,((k48 17 (by decide)).trans v44),addrNat hy,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok];unfold cap at *;omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s52.pc + 4#64 = e.base + addr 56 := advanceAt h52.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u56,s56⟩,⟨h56,
        ((k52 10).trans ((k48 10 (by decide)).trans ((k44 10 (by decide)).trans arg0))),
        ((k52 11).trans ((k48 11 (by decide)).trans ((k44 11 (by decide)).trans arg1))),
        ((k52 12).trans ((k48 12 (by decide)).trans ((k44 12 (by decide)).trans arg2))),
        ((k52 13).trans ((k48 13 (by decide)).trans ((k44 13 (by decide)).trans arg3))),
        ((k52 14).trans v48),
        ((k52 15).trans ((k48 15 (by decide)).trans ((k44 15 (by decide)).trans arg5))),
        ((k52 16).trans ((k48 16 (by decide)).trans ((k44 16 (by decide)).trans arg6))),
        ((k52 5).trans ((k48 5 (by decide)).trans ((k44 5 (by decide)).trans arg7))),
        ((k52 6).trans ((k48 6 (by decide)).trans ((k44 6 (by decide)).trans arg8))),
        ((m52.trans (m48.trans m44))).trans mem⟩,
      (p44.join (p48.join p52))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u172,s172,h172,p52,k52,m52⟩ := jumpStep h52 (by decide) (by decide) (br 14 17 120 .BLTU) (wide52 _) (decode52 _ _ h52.ready.board)
      (lantern_store_size.retireBltu _ _ h52.ready.agree h52.ready.board 14 17 (120) (by apply access0_of_mod2; change (s52.pc + addr 120).toNat%2 = 0;rw [h52.ready.pc,BitVec.add_assoc,addrPlus,pcNat h52.ready.code (by decide)];have := h52.ready.code.aligned;omega)) 172 rfl (by
        change (if decide ((s52.reg 14).toNat < (s52.reg 17).toNat) then ({s52 with pc := s52.pc + (120 : Addr)} : CPU) else cpuAdvance s52 4) = _
        simp only [decide_eq_true (show (s52.reg 14).toNat < (s52.reg 17).toNat by rw [v48,((k48 17 (by decide)).trans v44),addrNat hy,BitVec.toNat_ofNat,Nat.mod_eq_sub_mod (Nat.le_of_not_lt ok),Nat.mod_eq_of_lt (by unfold cap at *;omega)];unfold cap at *;omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h52.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u172,s172⟩,⟨h172,
        ((m52.trans (m48.trans m44))).trans mem⟩,
      (p44.join (p48.join p52))⟩

end Lantern.Proofs.RISCV64.BoostApplies
