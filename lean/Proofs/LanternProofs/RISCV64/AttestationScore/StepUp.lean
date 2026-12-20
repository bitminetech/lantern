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

theorem blockStepUp (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).stepUp i n w j s →
    ∃ t, (if parent m a j = missing then (backend e m a).unknown t else (backend e m a).follow i n w (parent m a j) (inherited m a j) t) ∧ (backend e m a).segment s t (ticksStepUp a j .riscv64) := by
  intro s i n w j hi hj hs
  let s184 := s.cpu
  let u184 := s.sail
  obtain ⟨h184,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u188,s188,h188,p184,v184,k184,m184⟩ := loadInput ha he h184 (by decide) (by decide) 31 30 256 (by decide) (wide184 _) (decode184 _ _ h184.ready.board)
    (he.nodeWord hj (by simp)) (by rw [arg12];exact addrPlus _ 256) (inherited m a j) (rfl)
  obtain ⟨u192,s192,h192,p188,v188,k188,m188⟩ := loadInput ha he h188 (by decide) (by decide) 30 30 80 (by decide) (wide188 _) (decode188 _ _ h188.ready.board)
    (he.nodeWord hj (by simp)) (by rw [((k184 30 (by decide)).trans arg12)];exact addrPlus _ 80) (parent m a j) (rfl)
  have hx : parent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (parent m a j) = addr (missing) ↔ parent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : parent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (parent m a j) = addr (missing) := hh.mpr ok
    obtain ⟨u284,s284,h284,p192,k192,m192⟩ := jumpStep h192 (by decide) (by decide) (br 30 6 92 .BEQ) (wide192 _) (decode192 _ _ h192.ready.board)
      (ProduceInSlashing.retireBeq _ _ h192.ready.agree h192.ready.board 30 6 (92) (by decide) (h192.ready.even (by decide) (by decide))) 284 rfl (by
        change (if decide (s192.reg 30 = s192.reg 6) then ({s192 with pc := s192.pc + (92 : Addr)} : CPU) else cpuAdvance s192 4) = _
        simp only [decide_eq_true (show s192.reg 30 = s192.reg 6 by rw [v188,((k188 6 (by decide)).trans ((k184 6 (by decide)).trans arg8))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h192.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u284,s284⟩,⟨h284,
        ((m192.trans (m188.trans m184))).trans mem⟩,
      (p184.join (p188.join p192))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (parent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨u196,s196,h196,p192,k192,m192⟩ := jumpStep h192 (by decide) (by decide) (br 30 6 92 .BEQ) (wide192 _) (decode192 _ _ h192.ready.board)
      (ProduceInSlashing.retireBeq _ _ h192.ready.agree h192.ready.board 30 6 (92) (by decide) (h192.ready.even (by decide) (by decide))) 196 rfl (by
        change (if decide (s192.reg 30 = s192.reg 6) then ({s192 with pc := s192.pc + (92 : Addr)} : CPU) else cpuAdvance s192 4) = _
        simp only [decide_eq_false (show ¬s192.reg 30 = s192.reg 6 by rw [v188,((k188 6 (by decide)).trans ((k184 6 (by decide)).trans arg8))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s192.pc + 4#64 = e.base + addr 196 := advanceAt h192.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u196,s196⟩,⟨h196,
        ((k192 11).trans ((k188 11 (by decide)).trans ((k184 11 (by decide)).trans arg0))),
        ((k192 12).trans ((k188 12 (by decide)).trans ((k184 12 (by decide)).trans arg1))),
        ((k192 13).trans ((k188 13 (by decide)).trans ((k184 13 (by decide)).trans arg2))),
        ((k192 14).trans ((k188 14 (by decide)).trans ((k184 14 (by decide)).trans arg3))),
        ((k192 15).trans ((k188 15 (by decide)).trans ((k184 15 (by decide)).trans arg4))),
        ((k192 16).trans ((k188 16 (by decide)).trans ((k184 16 (by decide)).trans arg5))),
        ((k192 17).trans ((k188 17 (by decide)).trans ((k184 17 (by decide)).trans arg6))),
        ((k192 5).trans ((k188 5 (by decide)).trans ((k184 5 (by decide)).trans arg7))),
        ((k192 6).trans ((k188 6 (by decide)).trans ((k184 6 (by decide)).trans arg8))),
        ((k192 7).trans ((k188 7 (by decide)).trans ((k184 7 (by decide)).trans arg9))),
        ((k192 28).trans ((k188 28 (by decide)).trans ((k184 28 (by decide)).trans arg10))),
        ((k192 29).trans ((k188 29 (by decide)).trans ((k184 29 (by decide)).trans arg11))),
        ((k192 30).trans v188),
        ((k192 31).trans ((k188 31 (by decide)).trans v184)),
        ((m192.trans (m188.trans m184))).trans mem⟩,
      (p184.join (p188.join p192))⟩

end Lantern.Proofs.RISCV64.AttestationScore
