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

theorem blockBitTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).bitTest i n w j s →
    ∃ t, (if present m a i = 0 then (backend e m a).setEmpty i n w j t else (backend e m a).fullTest i n w j t) ∧ (backend e m a).segment s t (ticksBitTest a i .riscv64) := by
  intro s i n w j hi hj hs
  let s136 := s.cpu
  let u136 := s.sail
  obtain ⟨h136,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 8 = addr (present m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := loadInput ha he h136 (by decide) (by decide) 31 13 24 (by decide) (wide136 _) (decode136 _ _ h136.ready.board)
    (he.memberWord (k:=24) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨u144,s144,h144,p140,v140,k140,m140⟩ := writeReg h140 (by decide) (by decide) (.Make_instruction_I (.ITYPE (8,.Regidx 31,.Regidx 31,.ANDI))) (wide140 _) (decode140 _ _ h140.ready.board)
    (lantern_seen_size.retireAndi _ _ h140.ready.agree h140.ready.board 31 31 8) rfl 31 (by decide) (addr (present m a i)) (by change cpuPut (cpuAdvance s140 4) 31 (s140.reg 31 &&& addr 8) = _;rw [v136,bits]) rfl
  have lt : present m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  by_cases ok : present m a i = 0
  · simp only [ite_eq_left ok]
    obtain ⟨u164,s164,h164,p144,k144,m144⟩ := jumpStep h144 (by decide) (by decide) (br 31 0 20 .BEQ) (wide144 _) (decode144 _ _ h144.ready.board)
      (ProduceInSlashing.retireBeq _ _ h144.ready.agree h144.ready.board 31 0 (20) (by decide) (h144.ready.even (by decide) (by decide))) 164 rfl (by
        change (if decide (s144.reg 31 = s144.reg 0) then ({s144 with pc := s144.pc + (20 : Addr)} : CPU) else cpuAdvance s144 4) = _
        simp only [decide_eq_true (show s144.reg 31 = s144.reg 0 by rw [show s144.reg 0 = (0 : Addr) from rfl];exact by rw [v140,ok];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h144.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u164,s164⟩,⟨h164,
        ((k144 11).trans ((k140 11 (by decide)).trans ((k136 11 (by decide)).trans arg0))),
        ((k144 12).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans arg1))),
        ((k144 13).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans arg2))),
        ((k144 14).trans ((k140 14 (by decide)).trans ((k136 14 (by decide)).trans arg3))),
        ((k144 15).trans ((k140 15 (by decide)).trans ((k136 15 (by decide)).trans arg4))),
        ((k144 16).trans ((k140 16 (by decide)).trans ((k136 16 (by decide)).trans arg5))),
        ((k144 17).trans ((k140 17 (by decide)).trans ((k136 17 (by decide)).trans arg6))),
        ((k144 5).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans arg7))),
        ((k144 6).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans arg8))),
        ((k144 7).trans ((k140 7 (by decide)).trans ((k136 7 (by decide)).trans arg9))),
        ((k144 28).trans ((k140 28 (by decide)).trans ((k136 28 (by decide)).trans arg10))),
        ((k144 29).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans arg11))),
        ((k144 30).trans ((k140 30 (by decide)).trans ((k136 30 (by decide)).trans arg12))),
        ((m144.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join p144))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u148,s148,h148,p144,k144,m144⟩ := jumpStep h144 (by decide) (by decide) (br 31 0 20 .BEQ) (wide144 _) (decode144 _ _ h144.ready.board)
      (ProduceInSlashing.retireBeq _ _ h144.ready.agree h144.ready.board 31 0 (20) (by decide) (h144.ready.even (by decide) (by decide))) 148 rfl (by
        change (if decide (s144.reg 31 = s144.reg 0) then ({s144 with pc := s144.pc + (20 : Addr)} : CPU) else cpuAdvance s144 4) = _
        simp only [decide_eq_false (show ¬s144.reg 31 = s144.reg 0 by rw [show s144.reg 0 = (0 : Addr) from rfl];exact by rw [v140];exact notZero (Nat.pos_of_ne_zero ok) lt),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s144.pc + 4#64 = e.base + addr 148 := advanceAt h144.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u148,s148⟩,⟨h148,
        ((k144 11).trans ((k140 11 (by decide)).trans ((k136 11 (by decide)).trans arg0))),
        ((k144 12).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans arg1))),
        ((k144 13).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans arg2))),
        ((k144 14).trans ((k140 14 (by decide)).trans ((k136 14 (by decide)).trans arg3))),
        ((k144 15).trans ((k140 15 (by decide)).trans ((k136 15 (by decide)).trans arg4))),
        ((k144 16).trans ((k140 16 (by decide)).trans ((k136 16 (by decide)).trans arg5))),
        ((k144 17).trans ((k140 17 (by decide)).trans ((k136 17 (by decide)).trans arg6))),
        ((k144 5).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans arg7))),
        ((k144 6).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans arg8))),
        ((k144 7).trans ((k140 7 (by decide)).trans ((k136 7 (by decide)).trans arg9))),
        ((k144 28).trans ((k140 28 (by decide)).trans ((k136 28 (by decide)).trans arg10))),
        ((k144 29).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans arg11))),
        ((k144 30).trans ((k140 30 (by decide)).trans ((k136 30 (by decide)).trans arg12))),
        ((m144.trans (m140.trans m136))).trans mem⟩,
      (p136.join (p140.join p144))⟩

end Lantern.Proofs.RISCV64.AttestationScore
