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

theorem blockSameRoot (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j p}, i+n+1 = a.validators → j < a.nodes → p < cap → (backend e m a).sameRoot i n w j p s →
    ∃ t, (if j = a.target then (backend e m a).pendingTest i n w p t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSameRoot a .riscv64) := by
  intro s i n w j p hi hj hp hs
  let s208 := s.cpu
  let u208 := s.sail
  obtain ⟨h208,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨u212,s212,h212,p208,v208,k208,m208⟩ := writeReg h208 (by decide) (by decide) (alu 30 30 14 .SUB) (wide208 _) (decode208 _ _ h208.ready.board)
    (lantern_validator_room.retireSub _ _ h208.ready.agree h208.ready.board 30 30 14) rfl 30 (by decide) (addr (offset a j)) (by change cpuPut (cpuAdvance s208 4) 30 (s208.reg 30 - s208.reg 14) = _;rw [arg12,arg3,show node a j = base a + offset a j from rfl,← addrPlus,show ∀ a b : BitVec 64, a+b-a=b from by intros;bv_omega] <;> rfl) rfl
  obtain ⟨u216,s216,h216,p212,v212,k212,m212⟩ := loadInput ha he h212 (by decide) (by decide) 10 11 0 (by decide) (wide212 _) (decode212 _ _ h212.ready.board)
    (he.queryWord (i:=0) (by simp)) (by rw [((k208 11 (by decide)).trans arg0)];exact BitVec.add_zero _) (offset a a.target) (he.requested)
  have hx : offset a j < cap := he.offsetFit hj
  have hy : offset a a.target < cap := he.offsetFit he.live
  have hh : addr (offset a j) = addr (offset a a.target) ↔ offset a j = offset a a.target := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  rw [offsetEq] at hh
  by_cases ok : j = a.target
  · simp only [ite_eq_left ok]
    have same : addr (offset a j) = addr (offset a a.target) := hh.mpr ok
    obtain ⟨u220,s220,h220,p216,k216,m216⟩ := jumpStep h216 (by decide) (by decide) (br 30 10 32 .BNE) (wide216 _) (decode216 _ _ h216.ready.board)
      (lantern_store_size.retireBne _ _ h216.ready.agree h216.ready.board 30 10 (32) (by decide) (h216.ready.even (by decide) (by decide))) 220 rfl (by
        change (if decide (s216.reg 30 ≠ s216.reg 10) then ({s216 with pc := s216.pc + (32 : Addr)} : CPU) else cpuAdvance s216 4) = _
        simp only [decide_eq_false (show ¬s216.reg 30 ≠ s216.reg 10 by rw [((k212 30 (by decide)).trans v208),v212];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s216.pc + 4#64 = e.base + addr 220 := advanceAt h216.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u220,s220⟩,⟨h220,
        ((k216 11).trans ((k212 11 (by decide)).trans ((k208 11 (by decide)).trans arg0))),
        ((k216 12).trans ((k212 12 (by decide)).trans ((k208 12 (by decide)).trans arg1))),
        ((k216 13).trans ((k212 13 (by decide)).trans ((k208 13 (by decide)).trans arg2))),
        ((k216 14).trans ((k212 14 (by decide)).trans ((k208 14 (by decide)).trans arg3))),
        ((k216 15).trans ((k212 15 (by decide)).trans ((k208 15 (by decide)).trans arg4))),
        ((k216 16).trans ((k212 16 (by decide)).trans ((k208 16 (by decide)).trans arg5))),
        ((k216 17).trans ((k212 17 (by decide)).trans ((k208 17 (by decide)).trans arg6))),
        ((k216 5).trans ((k212 5 (by decide)).trans ((k208 5 (by decide)).trans arg7))),
        ((k216 6).trans ((k212 6 (by decide)).trans ((k208 6 (by decide)).trans arg8))),
        ((k216 7).trans ((k212 7 (by decide)).trans ((k208 7 (by decide)).trans arg9))),
        ((k216 28).trans ((k212 28 (by decide)).trans ((k208 28 (by decide)).trans arg10))),
        ((k216 29).trans ((k212 29 (by decide)).trans ((k208 29 (by decide)).trans arg11))),
        ((k216 31).trans ((k212 31 (by decide)).trans ((k208 31 (by decide)).trans arg13))),
        ((m216.trans (m212.trans m208))).trans mem⟩,
      (p208.join (p212.join p216))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (offset a j) = addr (offset a a.target) := fun eq => ok (hh.mp eq)
    obtain ⟨u248,s248,h248,p216,k216,m216⟩ := jumpStep h216 (by decide) (by decide) (br 30 10 32 .BNE) (wide216 _) (decode216 _ _ h216.ready.board)
      (lantern_store_size.retireBne _ _ h216.ready.agree h216.ready.board 30 10 (32) (by decide) (h216.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s216.reg 30 ≠ s216.reg 10) then ({s216 with pc := s216.pc + (32 : Addr)} : CPU) else cpuAdvance s216 4) = _
        simp only [decide_eq_true (show s216.reg 30 ≠ s216.reg 10 by rw [((k212 30 (by decide)).trans v208),v212];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h216.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k216 11).trans ((k212 11 (by decide)).trans ((k208 11 (by decide)).trans arg0))),
        ((k216 12).trans ((k212 12 (by decide)).trans ((k208 12 (by decide)).trans arg1))),
        ((k216 13).trans ((k212 13 (by decide)).trans ((k208 13 (by decide)).trans arg2))),
        ((k216 14).trans ((k212 14 (by decide)).trans ((k208 14 (by decide)).trans arg3))),
        ((k216 15).trans ((k212 15 (by decide)).trans ((k208 15 (by decide)).trans arg4))),
        ((k216 16).trans ((k212 16 (by decide)).trans ((k208 16 (by decide)).trans arg5))),
        ((k216 17).trans ((k212 17 (by decide)).trans ((k208 17 (by decide)).trans arg6))),
        ((k216 5).trans ((k212 5 (by decide)).trans ((k208 5 (by decide)).trans arg7))),
        ((k216 6).trans ((k212 6 (by decide)).trans ((k208 6 (by decide)).trans arg8))),
        ((k216 7).trans ((k212 7 (by decide)).trans ((k208 7 (by decide)).trans arg9))),
        ((k216 28).trans ((k212 28 (by decide)).trans ((k208 28 (by decide)).trans arg10))),
        ((k216 29).trans ((k212 29 (by decide)).trans ((k208 29 (by decide)).trans arg11))),
        ((m216.trans (m212.trans m208))).trans mem⟩,
      (p208.join (p212.join p216))⟩

end Lantern.Proofs.RISCV64.AttestationScore
