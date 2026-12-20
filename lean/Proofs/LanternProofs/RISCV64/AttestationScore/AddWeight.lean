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

theorem blockAddWeight (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w}, i+n+1 = a.validators → (backend e m a).addWeight i n w s →
    ∃ t, (if subtotal w + balance m a i < cap then (backend e m a).nextV i n (w+balance m a i) t else (backend e m a).carry i n w t) ∧ (backend e m a).segment s t (ticksAddWeight a i .riscv64) := by
  intro s i n w hi hs
  let s232 := s.cpu
  let u232 := s.sail
  obtain ⟨h232,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs

  have hy : balance m a i < cap := SeenSize.u64At_lt ..
  have hw : subtotal w < cap := Nat.mod_lt _ (by decide)
  have sumEq : addr (subtotal w + balance m a i) = addr (subtotal (w+balance m a i)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [addr,BitVec.toNat_ofNat,subtotal,cap,Nat.mod_mod,Nat.mod_add_mod]
  have same (ok : subtotal w + balance m a i < cap) :
      packed (n+1) w = packed (n+1) (w+balance m a i) := by
    unfold packed
    by_cases h : w < cap
    · rw [show subtotal w = w from Nat.mod_eq_of_lt h] at ok
      rw [ite_eq_left h,ite_eq_left ok]
    · rw [ite_eq_right h,ite_eq_right (by omega)]
  obtain ⟨u236,s236,h236,p232,v232,k232,m232⟩ := loadInput ha he h232 (by decide) (by decide) 30 13 16 (by decide) (wide232 _) (decode232 _ _ h232.ready.board)
    (he.memberWord (k:=16) (by omega) (by simp)) (by rw [arg2];exact addrPlus _ 16) (balance m a i) (rfl)
  obtain ⟨u240,s240,h240,p236,v236,k236,m236⟩ := writeReg h236 (by decide) (by decide) (alu 17 17 30 .ADD) (wide236 _) (decode236 _ _ h236.ready.board)
    (lantern_store_size.retireAdd _ _ h236.ready.agree h236.ready.board _ _ _) rfl 17 (by decide) (addr (subtotal w+balance m a i)) (by change cpuPut (cpuAdvance s236 4) 17 (s236.reg 17 + s236.reg 30) = _;rw [((k232 17 (by decide)).trans arg6),v232,addrPlus] <;> rfl) rfl
  by_cases ok : subtotal w + balance m a i < cap
  · simp only [ite_eq_left ok]
    obtain ⟨u248,s248,h248,p240,k240,m240⟩ := jumpStep h240 (by decide) (by decide) (br 17 30 8 .BGEU) (wide240 _) (decode240 _ _ h240.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h240.ready.agree h240.ready.board 17 30 (8) (by decide) (h240.ready.even (by decide) (by decide))) 248 rfl (by
        change (if decide ((s240.reg 30).toNat ≤ (s240.reg 17).toNat) then ({s240 with pc := s240.pc + (8 : Addr)} : CPU) else cpuAdvance s240 4) = _
        simp only [decide_eq_true (show (s240.reg 30).toNat ≤ (s240.reg 17).toNat by rw [((k236 30 (by decide)).trans v232),v236,addrNat hy,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok];unfold cap at *;omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h240.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u248,s248⟩,⟨h248,
        ((k240 11).trans ((k236 11 (by decide)).trans ((k232 11 (by decide)).trans arg0))),
        ((k240 12).trans ((k236 12 (by decide)).trans ((k232 12 (by decide)).trans arg1))),
        ((k240 13).trans ((k236 13 (by decide)).trans ((k232 13 (by decide)).trans arg2))),
        ((k240 14).trans ((k236 14 (by decide)).trans ((k232 14 (by decide)).trans arg3))),
        ((k240 15).trans ((k236 15 (by decide)).trans ((k232 15 (by decide)).trans arg4))),
        (((k240 16).trans ((k236 16 (by decide)).trans ((k232 16 (by decide)).trans arg5))).trans (congrArg addr (same ok))),
        (((k240 17).trans v236).trans sumEq),
        ((k240 5).trans ((k236 5 (by decide)).trans ((k232 5 (by decide)).trans arg7))),
        ((k240 6).trans ((k236 6 (by decide)).trans ((k232 6 (by decide)).trans arg8))),
        ((k240 7).trans ((k236 7 (by decide)).trans ((k232 7 (by decide)).trans arg9))),
        ((k240 28).trans ((k236 28 (by decide)).trans ((k232 28 (by decide)).trans arg10))),
        ((k240 29).trans ((k236 29 (by decide)).trans ((k232 29 (by decide)).trans arg11))),
        ((m240.trans (m236.trans m232))).trans mem⟩,
      (p232.join (p236.join p240))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u244,s244,h244,p240,k240,m240⟩ := jumpStep h240 (by decide) (by decide) (br 17 30 8 .BGEU) (wide240 _) (decode240 _ _ h240.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h240.ready.agree h240.ready.board 17 30 (8) (by decide) (h240.ready.even (by decide) (by decide))) 244 rfl (by
        change (if decide ((s240.reg 30).toNat ≤ (s240.reg 17).toNat) then ({s240 with pc := s240.pc + (8 : Addr)} : CPU) else cpuAdvance s240 4) = _
        simp only [decide_eq_false (show ¬(s240.reg 30).toNat ≤ (s240.reg 17).toNat by rw [((k236 30 (by decide)).trans v232),v236,addrNat hy,BitVec.toNat_ofNat,Nat.mod_eq_sub_mod (Nat.le_of_not_lt ok),Nat.mod_eq_of_lt (by unfold cap at *;omega)];unfold cap at *;omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s240.pc + 4#64 = e.base + addr 244 := advanceAt h240.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u244,s244⟩,⟨h244,
        ((k240 11).trans ((k236 11 (by decide)).trans ((k232 11 (by decide)).trans arg0))),
        ((k240 12).trans ((k236 12 (by decide)).trans ((k232 12 (by decide)).trans arg1))),
        ((k240 13).trans ((k236 13 (by decide)).trans ((k232 13 (by decide)).trans arg2))),
        ((k240 14).trans ((k236 14 (by decide)).trans ((k232 14 (by decide)).trans arg3))),
        ((k240 15).trans ((k236 15 (by decide)).trans ((k232 15 (by decide)).trans arg4))),
        ((k240 16).trans ((k236 16 (by decide)).trans ((k232 16 (by decide)).trans arg5))),
        (((k240 17).trans v236).trans sumEq),
        ((k240 5).trans ((k236 5 (by decide)).trans ((k232 5 (by decide)).trans arg7))),
        ((k240 6).trans ((k236 6 (by decide)).trans ((k232 6 (by decide)).trans arg8))),
        ((k240 7).trans ((k236 7 (by decide)).trans ((k232 7 (by decide)).trans arg9))),
        ((k240 28).trans ((k236 28 (by decide)).trans ((k232 28 (by decide)).trans arg10))),
        ((k240 29).trans ((k236 29 (by decide)).trans ((k232 29 (by decide)).trans arg11))),
        ((m240.trans (m236.trans m232))).trans mem⟩,
      (p232.join (p236.join p240))⟩

end Lantern.Proofs.RISCV64.AttestationScore
