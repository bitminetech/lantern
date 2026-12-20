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

theorem blockSlotTest (ha : admitted e m a) (he : Entry m a) :
    ∀ {s i n w j}, i+n+1 = a.validators → j < a.nodes → (backend e m a).slotTest i n w j s →
    ∃ t, (if messageSlot m a i ≤ height m a j then (backend e m a).setPending i n w j t else (backend e m a).bitTest i n w j t) ∧ (backend e m a).segment s t (ticksSlotTest a i j .riscv64) := by
  intro s i n w j hi hj hs
  let s124 := s.cpu
  let u124 := s.sail
  obtain ⟨h124,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,arg12,mem⟩ := hs
  obtain ⟨u128,s128,h128,p124,v124,k124,m124⟩ := loadInput ha he h124 (by decide) (by decide) 31 30 64 (by decide) (wide124 _) (decode124 _ _ h124.ready.board)
    (he.nodeWord hj (by simp)) (by rw [arg12];exact addrPlus _ 64) (height m a j) (rfl)
  obtain ⟨u132,s132,h132,p128,v128,k128,m128⟩ := loadInput ha he h128 (by decide) (by decide) 10 13 0 (by decide) (wide128 _) (decode128 _ _ h128.ready.board)
    (he.memberWord (k:=0) (by omega) (by simp)) (by rw [((k124 13 (by decide)).trans arg2)];exact BitVec.add_zero _) (messageSlot m a i) (rfl)
  have hx : height m a j < cap := SeenSize.u64At_lt ..
  have hy : messageSlot m a i < cap := SeenSize.u64At_lt ..
  by_cases ok : messageSlot m a i ≤ height m a j
  · simp only [ite_eq_left ok]
    obtain ⟨u172,s172,h172,p132,k132,m132⟩ := jumpStep h132 (by decide) (by decide) (br 31 10 40 .BGEU) (wide132 _) (decode132 _ _ h132.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h132.ready.agree h132.ready.board 31 10 (40) (by decide) (h132.ready.even (by decide) (by decide))) 172 rfl (by
        change (if decide ((s132.reg 10).toNat ≤ (s132.reg 31).toNat) then ({s132 with pc := s132.pc + (40 : Addr)} : CPU) else cpuAdvance s132 4) = _
        simp only [decide_eq_true (show (s132.reg 10).toNat ≤ (s132.reg 31).toNat by rw [((k128 31 (by decide)).trans v124),v128,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        rw [h132.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u172,s172⟩,⟨h172,
        ((k132 11).trans ((k128 11 (by decide)).trans ((k124 11 (by decide)).trans arg0))),
        ((k132 12).trans ((k128 12 (by decide)).trans ((k124 12 (by decide)).trans arg1))),
        ((k132 13).trans ((k128 13 (by decide)).trans ((k124 13 (by decide)).trans arg2))),
        ((k132 14).trans ((k128 14 (by decide)).trans ((k124 14 (by decide)).trans arg3))),
        ((k132 15).trans ((k128 15 (by decide)).trans ((k124 15 (by decide)).trans arg4))),
        ((k132 16).trans ((k128 16 (by decide)).trans ((k124 16 (by decide)).trans arg5))),
        ((k132 17).trans ((k128 17 (by decide)).trans ((k124 17 (by decide)).trans arg6))),
        ((k132 5).trans ((k128 5 (by decide)).trans ((k124 5 (by decide)).trans arg7))),
        ((k132 6).trans ((k128 6 (by decide)).trans ((k124 6 (by decide)).trans arg8))),
        ((k132 7).trans ((k128 7 (by decide)).trans ((k124 7 (by decide)).trans arg9))),
        ((k132 28).trans ((k128 28 (by decide)).trans ((k124 28 (by decide)).trans arg10))),
        ((k132 29).trans ((k128 29 (by decide)).trans ((k124 29 (by decide)).trans arg11))),
        ((k132 30).trans ((k128 30 (by decide)).trans ((k124 30 (by decide)).trans arg12))),
        ((m132.trans (m128.trans m124))).trans mem⟩,
      (p124.join (p128.join p132))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨u136,s136,h136,p132,k132,m132⟩ := jumpStep h132 (by decide) (by decide) (br 31 10 40 .BGEU) (wide132 _) (decode132 _ _ h132.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h132.ready.agree h132.ready.board 31 10 (40) (by decide) (h132.ready.even (by decide) (by decide))) 136 rfl (by
        change (if decide ((s132.reg 10).toNat ≤ (s132.reg 31).toNat) then ({s132 with pc := s132.pc + (40 : Addr)} : CPU) else cpuAdvance s132 4) = _
        simp only [decide_eq_false (show ¬(s132.reg 10).toNat ≤ (s132.reg 31).toNat by rw [((k128 31 (by decide)).trans v124),v128,addrNat hx,addrNat hy];omega),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s132.pc + 4#64 = e.base + addr 136 := advanceAt h132.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u136,s136⟩,⟨h136,
        ((k132 11).trans ((k128 11 (by decide)).trans ((k124 11 (by decide)).trans arg0))),
        ((k132 12).trans ((k128 12 (by decide)).trans ((k124 12 (by decide)).trans arg1))),
        ((k132 13).trans ((k128 13 (by decide)).trans ((k124 13 (by decide)).trans arg2))),
        ((k132 14).trans ((k128 14 (by decide)).trans ((k124 14 (by decide)).trans arg3))),
        ((k132 15).trans ((k128 15 (by decide)).trans ((k124 15 (by decide)).trans arg4))),
        ((k132 16).trans ((k128 16 (by decide)).trans ((k124 16 (by decide)).trans arg5))),
        ((k132 17).trans ((k128 17 (by decide)).trans ((k124 17 (by decide)).trans arg6))),
        ((k132 5).trans ((k128 5 (by decide)).trans ((k124 5 (by decide)).trans arg7))),
        ((k132 6).trans ((k128 6 (by decide)).trans ((k124 6 (by decide)).trans arg8))),
        ((k132 7).trans ((k128 7 (by decide)).trans ((k124 7 (by decide)).trans arg9))),
        ((k132 28).trans ((k128 28 (by decide)).trans ((k124 28 (by decide)).trans arg10))),
        ((k132 29).trans ((k128 29 (by decide)).trans ((k124 29 (by decide)).trans arg11))),
        ((k132 30).trans ((k128 30 (by decide)).trans ((k124 30 (by decide)).trans arg12))),
        ((m132.trans (m128.trans m124))).trans mem⟩,
      (p124.join (p128.join p132))⟩

end Lantern.Proofs.RISCV64.AttestationScore
