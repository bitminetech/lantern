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

theorem blockParentStatus (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j y}, i+n+1 = a.validators → j < a.nodes → y < a.nodes → (backend e m a).parentStatus i n w j y s →
    ∃ t, (if invalid m a y = 1 then (backend e m a).nextV i n w t else (backend e m a).slotTest i n w j t) ∧ (backend e m a).segment s t (ticksParentStatus a y .riscv64) := by
  intro s i n w j y hi hj hyLive hs
  let s108 := s.cpu
  let u108 := s.sail
  obtain ⟨h108,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,arg13,mem⟩ := hs
  obtain ⟨u112,s112,h112,p108,v108,k108,m108⟩ := writeReg h108 (by decide) (by decide) (.Make_instruction_M (.MUL (.Regidx 5,.Regidx 31,.Regidx 31,lantern_store_size.mulOp))) (wide108 _) (decode108 _ _ h108.ready.board)
    (retireTimes h108.ready 31 31 5) rfl 31 (by decide) (addr (offset a y)) (by change cpuPut (cpuAdvance s108 4) 31 (mult_to_bits_half (l := 64) .Signed .Signed (s108.reg 31) (s108.reg 5) .Low) = _;rw [arg13,arg7,lowMul,← BitVec.ofNat_mul] <;> rfl) rfl
  obtain ⟨u116,s116,h116,p112,v112,k112,m112⟩ := writeReg h112 (by decide) (by decide) (alu 31 31 14 .ADD) (wide112 _) (decode112 _ _ h112.ready.board)
    (lantern_store_size.retireAdd _ _ h112.ready.agree h112.ready.board _ _ _) rfl 31 (by decide) (addr (node a y)) (by change cpuPut (cpuAdvance s112 4) 31 (s112.reg 31 + s112.reg 14) = _;rw [v108,((k108 14 (by decide)).trans arg3),BitVec.add_comm,addrPlus] <;> rfl) rfl
  obtain ⟨u120,s120,h120,p116,v116,k116,m116⟩ := loadInput ha he h116 (by decide) (by decide) 31 31 208 (by decide) (wide116 _) (decode116 _ _ h116.ready.board)
    (he.nodeWord hyLive (by simp)) (by rw [v112];exact addrPlus _ 208) (invalid m a y) (rfl)
  have hx : invalid m a y < cap := SeenSize.u64At_lt ..
  have hy : 1 < cap := by decide
  have hh : addr (invalid m a y) = addr (1) ↔ invalid m a y = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : invalid m a y = 1
  · simp only [ite_eq_left ok]
    have same : addr (invalid m a y) = addr (1) := hh.mpr ok
    obtain ⟨u248,s248,h248,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 31 28 128 .BEQ) (wide120 _) (decode120 _ _ h120.ready.board)
      (ProduceInSlashing.retireBeq _ _ h120.ready.agree h120.ready.board 31 28 (128) (by decide) (h120.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s120.reg 31 = s120.reg 28) then ({s120 with pc := s120.pc + (128 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_true (show s120.reg 31 = s120.reg 28 by rw [v116,((k116 28 (by decide)).trans ((k112 28 (by decide)).trans ((k108 28 (by decide)).trans arg10)))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h120.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k120 11).trans ((k116 11 (by decide)).trans ((k112 11 (by decide)).trans ((k108 11 (by decide)).trans arg0)))),
        ((k120 12).trans ((k116 12 (by decide)).trans ((k112 12 (by decide)).trans ((k108 12 (by decide)).trans arg1)))),
        ((k120 13).trans ((k116 13 (by decide)).trans ((k112 13 (by decide)).trans ((k108 13 (by decide)).trans arg2)))),
        ((k120 14).trans ((k116 14 (by decide)).trans ((k112 14 (by decide)).trans ((k108 14 (by decide)).trans arg3)))),
        ((k120 15).trans ((k116 15 (by decide)).trans ((k112 15 (by decide)).trans ((k108 15 (by decide)).trans arg4)))),
        ((k120 16).trans ((k116 16 (by decide)).trans ((k112 16 (by decide)).trans ((k108 16 (by decide)).trans arg5)))),
        ((k120 17).trans ((k116 17 (by decide)).trans ((k112 17 (by decide)).trans ((k108 17 (by decide)).trans arg6)))),
        ((k120 5).trans ((k116 5 (by decide)).trans ((k112 5 (by decide)).trans ((k108 5 (by decide)).trans arg7)))),
        ((k120 6).trans ((k116 6 (by decide)).trans ((k112 6 (by decide)).trans ((k108 6 (by decide)).trans arg8)))),
        ((k120 7).trans ((k116 7 (by decide)).trans ((k112 7 (by decide)).trans ((k108 7 (by decide)).trans arg9)))),
        ((k120 28).trans ((k116 28 (by decide)).trans ((k112 28 (by decide)).trans ((k108 28 (by decide)).trans arg10)))),
        ((k120 29).trans ((k116 29 (by decide)).trans ((k112 29 (by decide)).trans ((k108 29 (by decide)).trans arg11)))),
        ((m120.trans (m116.trans (m112.trans m108)))).trans mem⟩,
      (p108.join (p112.join (p116.join p120)))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (invalid m a y) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨u124,s124,h124,p120,k120,m120⟩ := jumpStep h120 (by decide) (by decide) (br 31 28 128 .BEQ) (wide120 _) (decode120 _ _ h120.ready.board)
      (ProduceInSlashing.retireBeq _ _ h120.ready.agree h120.ready.board 31 28 (128) (by decide) (h120.ready.even (by decide) (by decide))) 124 rfl (by
        change (if decide (s120.reg 31 = s120.reg 28) then ({s120 with pc := s120.pc + (128 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_false (show ¬s120.reg 31 = s120.reg 28 by rw [v116,((k116 28 (by decide)).trans ((k112 28 (by decide)).trans ((k108 28 (by decide)).trans arg10)))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s120.pc + 4#64 = e.base + addr 124 := advanceAt h120.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u124,s124⟩,⟨h124,
        ((k120 11).trans ((k116 11 (by decide)).trans ((k112 11 (by decide)).trans ((k108 11 (by decide)).trans arg0)))),
        ((k120 12).trans ((k116 12 (by decide)).trans ((k112 12 (by decide)).trans ((k108 12 (by decide)).trans arg1)))),
        ((k120 13).trans ((k116 13 (by decide)).trans ((k112 13 (by decide)).trans ((k108 13 (by decide)).trans arg2)))),
        ((k120 14).trans ((k116 14 (by decide)).trans ((k112 14 (by decide)).trans ((k108 14 (by decide)).trans arg3)))),
        ((k120 15).trans ((k116 15 (by decide)).trans ((k112 15 (by decide)).trans ((k108 15 (by decide)).trans arg4)))),
        ((k120 16).trans ((k116 16 (by decide)).trans ((k112 16 (by decide)).trans ((k108 16 (by decide)).trans arg5)))),
        ((k120 17).trans ((k116 17 (by decide)).trans ((k112 17 (by decide)).trans ((k108 17 (by decide)).trans arg6)))),
        ((k120 5).trans ((k116 5 (by decide)).trans ((k112 5 (by decide)).trans ((k108 5 (by decide)).trans arg7)))),
        ((k120 6).trans ((k116 6 (by decide)).trans ((k112 6 (by decide)).trans ((k108 6 (by decide)).trans arg8)))),
        ((k120 7).trans ((k116 7 (by decide)).trans ((k112 7 (by decide)).trans ((k108 7 (by decide)).trans arg9)))),
        ((k120 28).trans ((k116 28 (by decide)).trans ((k112 28 (by decide)).trans ((k108 28 (by decide)).trans arg10)))),
        ((k120 29).trans ((k116 29 (by decide)).trans ((k112 29 (by decide)).trans ((k108 29 (by decide)).trans arg11)))),
        ((k120 30).trans ((k116 30 (by decide)).trans ((k112 30 (by decide)).trans ((k108 30 (by decide)).trans arg12)))),
        ((m120.trans (m116.trans (m112.trans m108)))).trans mem⟩,
      (p108.join (p112.join (p116.join p120)))⟩

end Lantern.Proofs.RISCV64.AttestationScore
