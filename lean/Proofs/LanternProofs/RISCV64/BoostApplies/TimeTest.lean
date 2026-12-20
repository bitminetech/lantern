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

theorem blockTimeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n}, i+n+1 = a.nodes → (backend e m a).timeTest i n s →
    ∃ t, (if timely m (node a i) = 0 then (backend e m a).nextB i n t else (backend e m a).authorTest i n t) ∧ (backend e m a).segment s t (ticksTimeTest a i .riscv64) := by
  intro s i n hi hs
  let s104 := s.cpu
  let u104 := s.sail
  obtain ⟨h104,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  have bits : addr (u64At m (node a i+168)) &&& addr 2 = addr (timely m (node a i)) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨u108,s108,h108,p104,v104,k104,m104⟩ := loadInput ha he h104 (by decide) (by decide) 17 15 168 (by decide) (wide104 _) (decode104 _ _ h104.ready.board)
    (he.nodeWord (by omega) (Or.inr (Or.inr rfl))) (by rw [arg4];exact addrPlus _ 168) (u64At m (node a i+168)) (rfl)
  obtain ⟨u112,s112,h112,p108,v108,k108,m108⟩ := writeReg h108 (by decide) (by decide) (.Make_instruction_I (.ITYPE (2,.Regidx 17,.Regidx 17,.ANDI))) (wide108 _) (decode108 _ _ h108.ready.board)
    (lantern_seen_size.retireAndi _ _ h108.ready.agree h108.ready.board 17 17 2) rfl 17 (by decide) (addr (timely m (node a i))) (by change cpuPut (cpuAdvance s108 4) 17 (s108.reg 17 &&& addr 2) = _;rw [v104,bits]) rfl
  have lt : timely m (node a i) < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases ok : timely m (node a i) = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u132,s132,h132,p112,k112,m112⟩ := jumpStep h112 (by decide) (by decide) (br 17 0 20 .BEQ) (wide112 _) (decode112 _ _ h112.ready.board)
      (ProduceInSlashing.retireBeq _ _ h112.ready.agree h112.ready.board 17 0 (20) (by decide) (h112.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide (s112.reg 17 = s112.reg 0) then ({s112 with pc := s112.pc + (20 : Addr)} : CPU) else cpuAdvance s112 4) = _
        simp only [decide_eq_true (show s112.reg 17 = s112.reg 0 by rw [show s112.reg 0 = (0 : Addr) from rfl];exact by rw [v108,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h112.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u132,s132⟩,⟨h132,
        ((k112 11).trans ((k108 11 (by decide)).trans ((k104 11 (by decide)).trans arg0))),
        ((k112 12).trans ((k108 12 (by decide)).trans ((k104 12 (by decide)).trans arg1))),
        ((k112 13).trans ((k108 13 (by decide)).trans ((k104 13 (by decide)).trans arg2))),
        ((k112 14).trans ((k108 14 (by decide)).trans ((k104 14 (by decide)).trans arg3))),
        ((k112 15).trans ((k108 15 (by decide)).trans ((k104 15 (by decide)).trans arg4))),
        ((k112 16).trans ((k108 16 (by decide)).trans ((k104 16 (by decide)).trans arg5))),
        ((m112.trans (m108.trans m104))).trans mem⟩,
      (p104.join (p108.join p112))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u116,s116,h116,p112,k112,m112⟩ := jumpStep h112 (by decide) (by decide) (br 17 0 20 .BEQ) (wide112 _) (decode112 _ _ h112.ready.board)
      (ProduceInSlashing.retireBeq _ _ h112.ready.agree h112.ready.board 17 0 (20) (by decide) (h112.ready.even (by decide) (by decide))) 116 rfl (by
        change (if decide (s112.reg 17 = s112.reg 0) then ({s112 with pc := s112.pc + (20 : Addr)} : CPU) else cpuAdvance s112 4) = _
        simp only [decide_eq_false (show ¬s112.reg 17 = s112.reg 0 by rw [show s112.reg 0 = (0 : Addr) from rfl];exact by rw [v108];exact notZero (Nat.pos_of_ne_zero ok) lt),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s112.pc + 4#64 = e.base + addr 116 := advanceAt h112.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u116,s116⟩,⟨h116,
        ((k112 11).trans ((k108 11 (by decide)).trans ((k104 11 (by decide)).trans arg0))),
        ((k112 12).trans ((k108 12 (by decide)).trans ((k104 12 (by decide)).trans arg1))),
        ((k112 13).trans ((k108 13 (by decide)).trans ((k104 13 (by decide)).trans arg2))),
        ((k112 14).trans ((k108 14 (by decide)).trans ((k104 14 (by decide)).trans arg3))),
        ((k112 15).trans ((k108 15 (by decide)).trans ((k104 15 (by decide)).trans arg4))),
        ((k112 16).trans ((k108 16 (by decide)).trans ((k104 16 (by decide)).trans arg5))),
        ((m112.trans (m108.trans m104))).trans mem⟩,
      (p104.join (p108.join p112))⟩

end Lantern.Proofs.RISCV64.BoostApplies
