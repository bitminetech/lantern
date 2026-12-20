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

theorem blockParentTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).parentTest i n w j s →
    ∃ t, (if payloadParent m a j = missing then (backend e m a).slotTest i n w j t else (backend e m a).parentStatus i n w j (payloadParent m a j) t) ∧ (backend e m a).segment s t (ticksParentTest a j .riscv64) := by
  intro s i n w j hi hj hs
  let s100 := s.cpu
  let u100 := s.sail
  obtain ⟨h100,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u104,s104,h104,p100,v100,k100,m100⟩ := loadInput ha he h100 (by decide) (by decide) 31 30 264 (by decide) (wide100 _) (decode100 _ _ h100.ready.board)
    (he.nodeWord hj (by simp)) (by rw [arg12];exact addrPlus _ 264) (payloadParent m a j) (rfl)
  have hx : payloadParent m a j < cap := SeenSize.u64At_lt ..
  have hy : missing < cap := by decide
  have hh : addr (payloadParent m a j) = addr (missing) ↔ payloadParent m a j = missing := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : payloadParent m a j = missing
  · simp only [ite_eq_left ok]
    have same : addr (payloadParent m a j) = addr (missing) := hh.mpr ok
    obtain ⟨u124,s124,h124,p104,k104,m104⟩ := jumpStep h104 (by decide) (by decide) (br 31 6 20 .BEQ) (wide104 _) (decode104 _ _ h104.ready.board)
      (ProduceInSlashing.retireBeq _ _ h104.ready.agree h104.ready.board 31 6 (20) (by decide) (h104.ready.even (by decide) (by decide))) 124 rfl (by
        change (if decide (s104.reg 31 = s104.reg 6) then ({s104 with pc := s104.pc + (20 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_true (show s104.reg 31 = s104.reg 6 by rw [v100,((k100 6 (by decide)).trans arg8)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h104.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u124,s124⟩,⟨h124,
        ((k104 11).trans ((k100 11 (by decide)).trans arg0)),
        ((k104 12).trans ((k100 12 (by decide)).trans arg1)),
        ((k104 13).trans ((k100 13 (by decide)).trans arg2)),
        ((k104 14).trans ((k100 14 (by decide)).trans arg3)),
        ((k104 15).trans ((k100 15 (by decide)).trans arg4)),
        ((k104 16).trans ((k100 16 (by decide)).trans arg5)),
        ((k104 17).trans ((k100 17 (by decide)).trans arg6)),
        ((k104 5).trans ((k100 5 (by decide)).trans arg7)),
        ((k104 6).trans ((k100 6 (by decide)).trans arg8)),
        ((k104 7).trans ((k100 7 (by decide)).trans arg9)),
        ((k104 28).trans ((k100 28 (by decide)).trans arg10)),
        ((k104 29).trans ((k100 29 (by decide)).trans arg11)),
        ((k104 30).trans ((k100 30 (by decide)).trans arg12)),
        ((m104.trans m100)).trans mem⟩,
      (p100.join p104)⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (payloadParent m a j) = addr (missing) := fun eq => ok (hh.mp eq)
    obtain ⟨u108,s108,h108,p104,k104,m104⟩ := jumpStep h104 (by decide) (by decide) (br 31 6 20 .BEQ) (wide104 _) (decode104 _ _ h104.ready.board)
      (ProduceInSlashing.retireBeq _ _ h104.ready.agree h104.ready.board 31 6 (20) (by decide) (h104.ready.even (by decide) (by decide))) 108 rfl (by
        change (if decide (s104.reg 31 = s104.reg 6) then ({s104 with pc := s104.pc + (20 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_false (show ¬s104.reg 31 = s104.reg 6 by rw [v100,((k100 6 (by decide)).trans arg8)];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s104.pc + 4#64 = e.base + addr 108 := advanceAt h104.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u108,s108⟩,⟨h108,
        ((k104 11).trans ((k100 11 (by decide)).trans arg0)),
        ((k104 12).trans ((k100 12 (by decide)).trans arg1)),
        ((k104 13).trans ((k100 13 (by decide)).trans arg2)),
        ((k104 14).trans ((k100 14 (by decide)).trans arg3)),
        ((k104 15).trans ((k100 15 (by decide)).trans arg4)),
        ((k104 16).trans ((k100 16 (by decide)).trans arg5)),
        ((k104 17).trans ((k100 17 (by decide)).trans arg6)),
        ((k104 5).trans ((k100 5 (by decide)).trans arg7)),
        ((k104 6).trans ((k100 6 (by decide)).trans arg8)),
        ((k104 7).trans ((k100 7 (by decide)).trans arg9)),
        ((k104 28).trans ((k100 28 (by decide)).trans arg10)),
        ((k104 29).trans ((k100 29 (by decide)).trans arg11)),
        ((k104 30).trans ((k100 30 (by decide)).trans arg12)),
        ((k104 31).trans v100),
        ((m104.trans m100)).trans mem⟩,
      (p100.join p104)⟩

end Lantern.Proofs.RISCV64.AttestationScore
