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

theorem blockSelect (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).select i n w s →
    ∃ t, (if active m a i = 1 then (backend e m a).latestTest i n w t else (backend e m a).nextV i n w t) ∧ (backend e m a).segment s t (ticksSelect a i .riscv64) := by
  intro s i n w hi hs
  let s64 := s.cpu
  let u64 := s.sail
  obtain ⟨h64,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  have bits : addr (u64At m (member a i+24)) &&& addr 3 = addr (active m a i) := by rw [← BitVec.ofNat_and];rfl
  obtain ⟨u68,s68,h68,p64,v64,k64,m64⟩ := loadInput ha he h64 (by decide) (by decide) 30 13 24 (by decide) (wide64 _) (decode64 _ _ h64.ready.board)
    (he.memberWord (k:=24) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 24) (u64At m (member a i+24)) (rfl)
  obtain ⟨u72,s72,h72,p68,v68,k68,m68⟩ := writeReg h68 (by decide) (by decide) (.Make_instruction_I (.ITYPE (3,.Regidx 30,.Regidx 30,.ANDI))) (wide68 _) (decode68 _ _ h68.ready.board)
    (lantern_seen_size.retireAndi _ _ h68.ready.agree h68.ready.board 30 30 3) rfl 30 (by decide) (addr (active m a i)) (by change cpuPut (cpuAdvance s68 4) 30 (s68.reg 30 &&& addr 3) = _;rw [v64,bits]) rfl
  have hx : active m a i < cap := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hy : 1 < cap := by decide
  have hh : addr (active m a i) = addr (1) ↔ active m a i = 1 := by
    rw [← BitVec.toNat_inj,addrNat hx,addrNat hy]
  by_cases ok : active m a i = 1
  · simp only [ite_eq_left ok]
    have same : addr (active m a i) = addr (1) := hh.mpr ok
    obtain ⟨u76,s76,h76,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 30 28 176 .BNE) (wide72 _) (decode72 _ _ h72.ready.board)
      (lantern_store_size.retireBne _ _ h72.ready.agree h72.ready.board 30 28 (176) (by decide) (h72.ready.even (by decide) (by decide))) 76 rfl (by
        change (if decide (s72.reg 30 ≠ s72.reg 28) then ({s72 with pc := s72.pc + (176 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_false (show ¬s72.reg 30 ≠ s72.reg 28 by rw [v68,((k68 28 (by decide)).trans ((k64 28 (by decide)).trans arg10))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s72.pc + 4#64 = e.base + addr 76 := advanceAt h72.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u76,s76⟩,⟨h76,
        ((k72 11).trans ((k68 11 (by decide)).trans ((k64 11 (by decide)).trans arg0))),
        ((k72 12).trans ((k68 12 (by decide)).trans ((k64 12 (by decide)).trans arg1))),
        ((k72 13).trans ((k68 13 (by decide)).trans ((k64 13 (by decide)).trans arg2))),
        ((k72 14).trans ((k68 14 (by decide)).trans ((k64 14 (by decide)).trans arg3))),
        ((k72 15).trans ((k68 15 (by decide)).trans ((k64 15 (by decide)).trans arg4))),
        ((k72 16).trans ((k68 16 (by decide)).trans ((k64 16 (by decide)).trans arg5))),
        ((k72 17).trans ((k68 17 (by decide)).trans ((k64 17 (by decide)).trans arg6))),
        ((k72 5).trans ((k68 5 (by decide)).trans ((k64 5 (by decide)).trans arg7))),
        ((k72 6).trans ((k68 6 (by decide)).trans ((k64 6 (by decide)).trans arg8))),
        ((k72 7).trans ((k68 7 (by decide)).trans ((k64 7 (by decide)).trans arg9))),
        ((k72 28).trans ((k68 28 (by decide)).trans ((k64 28 (by decide)).trans arg10))),
        ((k72 29).trans ((k68 29 (by decide)).trans ((k64 29 (by decide)).trans arg11))),
        ((m72.trans (m68.trans m64))).trans mem⟩,
      (p64.join (p68.join p72))⟩
  · simp only [ite_eq_right ok]
    have same : ¬ addr (active m a i) = addr (1) := fun eq => ok (hh.mp eq)
    obtain ⟨u248,s248,h248,p72,k72,m72⟩ := jumpStep h72 (by decide) (by decide) (br 30 28 176 .BNE) (wide72 _) (decode72 _ _ h72.ready.board)
      (lantern_store_size.retireBne _ _ h72.ready.agree h72.ready.board 30 28 (176) (by decide) (h72.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide (s72.reg 30 ≠ s72.reg 28) then ({s72 with pc := s72.pc + (176 : Addr)} : CPU) else cpuAdvance s72 4) = _
        simp only [decide_eq_true (show s72.reg 30 ≠ s72.reg 28 by rw [v68,((k68 28 (by decide)).trans ((k64 28 (by decide)).trans arg10))];simp [same]),ite_true,ite_false,Bool.false_eq_true]
        rw [h72.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k72 11).trans ((k68 11 (by decide)).trans ((k64 11 (by decide)).trans arg0))),
        ((k72 12).trans ((k68 12 (by decide)).trans ((k64 12 (by decide)).trans arg1))),
        ((k72 13).trans ((k68 13 (by decide)).trans ((k64 13 (by decide)).trans arg2))),
        ((k72 14).trans ((k68 14 (by decide)).trans ((k64 14 (by decide)).trans arg3))),
        ((k72 15).trans ((k68 15 (by decide)).trans ((k64 15 (by decide)).trans arg4))),
        ((k72 16).trans ((k68 16 (by decide)).trans ((k64 16 (by decide)).trans arg5))),
        ((k72 17).trans ((k68 17 (by decide)).trans ((k64 17 (by decide)).trans arg6))),
        ((k72 5).trans ((k68 5 (by decide)).trans ((k64 5 (by decide)).trans arg7))),
        ((k72 6).trans ((k68 6 (by decide)).trans ((k64 6 (by decide)).trans arg8))),
        ((k72 7).trans ((k68 7 (by decide)).trans ((k64 7 (by decide)).trans arg9))),
        ((k72 28).trans ((k68 28 (by decide)).trans ((k64 28 (by decide)).trans arg10))),
        ((k72 29).trans ((k68 29 (by decide)).trans ((k64 29 (by decide)).trans arg11))),
        ((m72.trans (m68.trans m64))).trans mem⟩,
      (p64.join (p68.join p72))⟩

end Lantern.Proofs.RISCV64.AttestationScore
