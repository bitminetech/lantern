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

theorem blockModeTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).modeTest i n w j s →
    ∃ t, (if selector m a = 3 then (backend e m a).fullTest i n w j t else (backend e m a).parentTest i n w j t) ∧ (backend e m a).segment s t (ticksModeTest a .riscv64) := by
  intro s i n w j hi hj hs
  let s84 := s.cpu
  let u84 := s.sail
  obtain ⟨h84,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u88,s88,h88,p84,v84,k84,m84⟩ := writeReg h84 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 30,.Regidx 30,lantern_store_size.mulOp))) (wide84 _) (decode84 _ _ h84.ready.board)
    (retireTimes h84.ready 30 30 5) rfl 30 (by decide) (addr (offset a j)) (by change cpuPut (cpuAdvance s84 4) 30 (mult_to_bits_half (l := 64) .Signed .Signed (s84.reg 30) (s84.reg 5) .Low) = _;rw [arg12,arg7,lowMul,← BitVec.ofNat_mul] <;> rfl) rfl
  obtain ⟨u92,s92,h92,p88,v88,k88,m88⟩ := writeReg h88 (by decide) (by decide) (alu 30 30 14 .ADD) (wide88 _) (decode88 _ _ h88.ready.board)
    (lantern_store_size.retireAdd _ _ h88.ready.agree h88.ready.board _ _ _) rfl 30 (by decide) (addr (node a j)) (by change cpuPut (cpuAdvance s88 4) 30 (s88.reg 30 + s88.reg 14) = _;rw [v84,((k84 14 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u96,s96,h96,p92,v92,k92,m92⟩ := loadInput ha he h92 (by decide) (by decide) 31 11 8 (by decide) (wide92 _) (decode92 _ _ h92.ready.board)
    (he.queryWord (i:=8) (by simp)) (by rw [((k88 11 (by decide)).trans ((k84 11 (by decide)).trans arg0))];exact addrPlus _ 8) (selector m a) (rfl)
  have hx : selector m a < cap := SeenSize.u64At_lt ..
  have hy : 3 < cap := by decide
  have hh : addr (selector m a) = addr (3) ↔ selector m a = 3 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : selector m a = 3
  · simp only [ite_eq_left ok]
    have same : addr (selector m a) = addr (3) := hh.mpr ok
    obtain ⟨u148,s148,h148,p96,k96,m96⟩ := jumpStep h96 (by decide) (by decide) (br 31 29 52 .BEQ) (wide96 _) (decode96 _ _ h96.ready.board)
      (ProduceInSlashing.retireBeq _ _ h96.ready.agree h96.ready.board 31 29 (52) (by decide) (h96.ready.even (by decide) (by decide))) 148 rfl (by
        change (if decide (s96.reg 31 = s96.reg 29) then ({s96 with pc := s96.pc + (52 : Addr)} : CPU) else cpuAdvance s96 4) = _
        simp only [decide_eq_true (show s96.reg 31 = s96.reg 29 by rw [v92,((k92 29 (by decide)).trans ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans arg11)))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h96.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u148,s148⟩,⟨h148,
        ((k96 11).trans ((k92 11 (by decide)).trans ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans arg0)))),
        ((k96 12).trans ((k92 12 (by decide)).trans ((k88 12 (by decide)).trans ((k84 12 (by decide)).trans arg1)))),
        ((k96 13).trans ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans ((k84 13 (by decide)).trans arg2)))),
        ((k96 14).trans ((k92 14 (by decide)).trans ((k88 14 (by decide)).trans ((k84 14 (by decide)).trans arg3)))),
        ((k96 15).trans ((k92 15 (by decide)).trans ((k88 15 (by decide)).trans ((k84 15 (by decide)).trans arg4)))),
        ((k96 16).trans ((k92 16 (by decide)).trans ((k88 16 (by decide)).trans ((k84 16 (by decide)).trans arg5)))),
        ((k96 17).trans ((k92 17 (by decide)).trans ((k88 17 (by decide)).trans ((k84 17 (by decide)).trans arg6)))),
        ((k96 5).trans ((k92 5 (by decide)).trans ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans arg7)))),
        ((k96 6).trans ((k92 6 (by decide)).trans ((k88 6 (by decide)).trans ((k84 6 (by decide)).trans arg8)))),
        ((k96 7).trans ((k92 7 (by decide)).trans ((k88 7 (by decide)).trans ((k84 7 (by decide)).trans arg9)))),
        ((k96 28).trans ((k92 28 (by decide)).trans ((k88 28 (by decide)).trans ((k84 28 (by decide)).trans arg10)))),
        ((k96 29).trans ((k92 29 (by decide)).trans ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans arg11)))),
        ((k96 30).trans ((k92 30 (by decide)).trans v88)),
        ((m96.trans (m92.trans (m88.trans m84)))).trans mem⟩,
      (p84.join (p88.join (p92.join p96)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (selector m a) = addr (3) := fun eq => ok (hh.mp eq)
    obtain ⟨u100,s100,h100,p96,k96,m96⟩ := jumpStep h96 (by decide) (by decide) (br 31 29 52 .BEQ) (wide96 _) (decode96 _ _ h96.ready.board)
      (ProduceInSlashing.retireBeq _ _ h96.ready.agree h96.ready.board 31 29 (52) (by decide) (h96.ready.even (by decide) (by decide))) 100 rfl (by
        change (if decide (s96.reg 31 = s96.reg 29) then ({s96 with pc := s96.pc + (52 : Addr)} : CPU) else cpuAdvance s96 4) = _
        simp only [decide_eq_false (show ¬s96.reg 31 = s96.reg 29 by rw [v92,((k92 29 (by decide)).trans ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans arg11)))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s96.pc + 4#64 = e.base + addr 100 := advanceAt h96.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u100,s100⟩,⟨h100,
        ((k96 11).trans ((k92 11 (by decide)).trans ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans arg0)))),
        ((k96 12).trans ((k92 12 (by decide)).trans ((k88 12 (by decide)).trans ((k84 12 (by decide)).trans arg1)))),
        ((k96 13).trans ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans ((k84 13 (by decide)).trans arg2)))),
        ((k96 14).trans ((k92 14 (by decide)).trans ((k88 14 (by decide)).trans ((k84 14 (by decide)).trans arg3)))),
        ((k96 15).trans ((k92 15 (by decide)).trans ((k88 15 (by decide)).trans ((k84 15 (by decide)).trans arg4)))),
        ((k96 16).trans ((k92 16 (by decide)).trans ((k88 16 (by decide)).trans ((k84 16 (by decide)).trans arg5)))),
        ((k96 17).trans ((k92 17 (by decide)).trans ((k88 17 (by decide)).trans ((k84 17 (by decide)).trans arg6)))),
        ((k96 5).trans ((k92 5 (by decide)).trans ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans arg7)))),
        ((k96 6).trans ((k92 6 (by decide)).trans ((k88 6 (by decide)).trans ((k84 6 (by decide)).trans arg8)))),
        ((k96 7).trans ((k92 7 (by decide)).trans ((k88 7 (by decide)).trans ((k84 7 (by decide)).trans arg9)))),
        ((k96 28).trans ((k92 28 (by decide)).trans ((k88 28 (by decide)).trans ((k84 28 (by decide)).trans arg10)))),
        ((k96 29).trans ((k92 29 (by decide)).trans ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans arg11)))),
        ((k96 30).trans ((k92 30 (by decide)).trans v88)),
        ((m96.trans (m92.trans (m88.trans m84)))).trans mem⟩,
      (p84.join (p88.join (p92.join p96)))⟩

end Lantern.Proofs.RISCV64.AttestationScore
