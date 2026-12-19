import LanternProofs.RISCV64.UpgradeSize.Inspect

noncomputable section
namespace Lantern.Proofs.RISCV64.UpgradeSize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.UpgradeSize
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]

theorem inspectBuilder (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other = 0) (cr : (a.record i).credential = 176#8)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .riscv64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,cr]
  rw [ite_eq_left hz] at cur
  let s236 := s.cpu
  let u236 := s.sail
  have h236 := cur
  obtain ⟨u240,s240,h240,p236,k236,m236⟩ := jumpStep h236 (by decide) (by decide) (br 28 0 40 .BEQ) (tailWide (by decide) (by decide)) (decode236 _ _ h236.ready.board)
    (ProduceInSlashing.retireBeq _ _ h236.ready.agree h236.ready.board 28 0 (40) (by decide) (h236.ready.even (by decide) (by decide))) 240 rfl (by
      change (if decide (s236.reg 28 = s236.reg 0) then ({s236 with pc := s236.pc + (40 : Addr)} : CPU) else cpuAdvance s236 4) = _
      simp only [decide_eq_false (show ¬s236.reg 28 = s236.reg 0 by rw [show s236.reg 0 = (0 : Addr) from rfl];exact by rw [arg3];exact notZero (by omega) (boundedCount he total)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s236.pc + 4#64 = e.base + addr 240 := advanceAt h236.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u244,s244,h244,p240,v240,k240,m240⟩ := load240 ha h240 (he.source.credWord he lt) (by rw [((k236 29).trans arg2)];exact addrPlus _ 48)
  rw [(m236).trans mem,he.source.credential i lt] at v240
  obtain ⟨u248,s248,h248,p244,v244,k244,m244⟩ := writeReg h244 (by decide) (by decide) (addi 7 7 3920) (tailWide (by decide) (by decide)) (decode244 _ _ h244.ready.board)
    (lantern_store_size.retireAddi _ _ h244.ready.agree h244.ready.board _ _ _) rfl 7 (by decide) (((a.record i).credential.zeroExtend 64 - addr 176)) (by change cpuPut (cpuAdvance s244 4) 7 (s244.reg 7 + (-addr 176)) = _;rw [v240,← BitVec.sub_eq_add_neg]) rfl
  obtain ⟨u252,s252,h252,p248,k248,m248⟩ := jumpStep h248 (by decide) (by decide) (br 7 0 (16) .BNE) (tailWide (by decide) (by decide)) (decode248 _ _ h248.ready.board)
    (lantern_store_size.retireBne _ _ h248.ready.agree h248.ready.board 7 0 (16) (by decide) (h248.ready.even (by decide) (by decide))) 252 rfl (by
      change (if decide (s248.reg 7 ≠ s248.reg 0) then ({s248 with pc := s248.pc + (16 : Addr)} : CPU) else cpuAdvance s248 4) = _
      simp only [decide_eq_false (show ¬s248.reg 7 ≠ s248.reg 0 by rw [v244,show s248.reg 0 = (0 : Addr) from rfl,show addr 176 = (176#8).zeroExtend 64 from rfl];rw [subNeWord,byteNe];exact (fun h => h cr)),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s248.pc + 4#64 = e.base + addr 252 := advanceAt h248.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  exact ⟨⟨u252,s252⟩,⟨by rw [ite_eq_left hz];exact h252,
      ((k248 12).trans ((k244 12 (by decide)).trans ((k240 12 (by decide)).trans ((k236 12).trans arg0)))),
      ((k248 5).trans ((k244 5 (by decide)).trans ((k240 5 (by decide)).trans ((k236 5).trans arg1)))),
      ((k248 29).trans ((k244 29 (by decide)).trans ((k240 29 (by decide)).trans ((k236 29).trans arg2)))),
      ((k248 28).trans ((k244 28 (by decide)).trans ((k240 28 (by decide)).trans ((k236 28).trans arg3)))),
      (fun ne => False.elim (ne hz)),
      (fun ne => False.elim (ne hz)),
      ((m248.trans (m244.trans (m240.trans m236)))).trans mem⟩,
    (p236.join (p240.join (p244.join p248)))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
