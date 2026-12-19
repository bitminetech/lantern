import LanternProofs.RISCV64.BeaconStateCopy.Start

noncomputable section
namespace Lantern.Proofs.RISCV64.BeaconStateCopy

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)



variable {e : Env} {s t : Final} {m : Lantern.Reference.Memory} {a : Args}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


theorem blockMinimum (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.used+z.request < cap → (backend e m a).plus b h pos z s →
    ∃ t, (if z.allotted+7 < cap then (backend e m a).round b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (reserve a h z .riscv64) := by
  intro b s h pos z rs _stable cur small hs
  let s124 := s.cpu
  let u124 := s.sail
  obtain ⟨h124,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨u128,s128,h128,w124,v124,k124,m124⟩ := loadInput ha he h124
    (by decide) (by decide) 6 13 32 (by decide) (tailWide (by decide) (by decide)) (decode324 _ _ h124.ready.board)
    (cur.tableWord (i:=32) he.layout (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 32)) z.row.minimum cur.loaded.minimum
  have testMin : (s128.reg 6).toNat ≤ (s128.reg 7).toNat ↔ z.row.minimum ≤ z.used+z.request := by
    rw [v124,((k124 7 (by decide)).trans r8),addrNat (show z.row.minimum < cap from
      cur.loaded.minimum ▸ SaturatingSub.u64At_lt m (a.table+h+32)),addrNat small]
  have hm := allottedLt cur.loaded small
  have clip : ∀ {u : SailMachine} {s : CPU}, Live e m a 136 u s → s.reg 7 = addr z.allotted →
      ∃ v t, Live e m a 140 v t ∧ Segment e u s v t [quiet e 136] ∧ t.reg 6 = addr (z.allotted+7) ∧
        (∀ k, k ≠ 6 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
    intro u s hh reg
    exact writeReg hh (by decide) (by decide) (addi 6 7 7) (tailWide (by decide) (by decide))
      (decode336 _ _ hh.ready.board) (lantern_store_size.retireAddi _ _ hh.ready.agree hh.ready.board _ _ _)
      rfl _ (by decide) _ (by change cpuPut _ 6 (s.reg 7 + addr 7) = _;rw [reg,addrPlus]) rfl
  by_cases hz : z.used+z.request < z.row.minimum
  · rw [reserve,ite_eq_left hz]
    obtain ⟨u132,s132,h132,w128,k128,m128⟩ := jumpStep h128 (by decide) (by decide)
      (br 7 6 (8) .BGEU) (tailWide (by decide) (by decide)) (decode328 _ _ h128.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h128.ready.agree h128.ready.board 7 6 (8) (by decide) (h128.ready.even (by decide) (by decide))) 332 rfl (by
        change (if decide ((s128.reg 6).toNat ≤ (s128.reg 7).toNat) then ({s128 with pc := s128.pc + (8 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_false ((not_congr testMin).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s128.pc + 4#64 = e.base + addr 332 := advanceAt h128.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u136,s136,h136,w132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide)
      (addi 7 6 0) (tailWide (by decide) (by decide)) (decode332 _ _ h132.ready.board)
      (lantern_store_size.retireAddi _ _ h132.ready.agree h132.ready.board 7 6 (0)) rfl 7 (by decide) (addr z.row.minimum) (by
          change cpuPut (cpuAdvance s132 4) 7 (s132.reg 6 + addr 0) = _
          rw [((k128 6).trans v124),show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
    have atMin : s136.reg 7 = addr z.allotted := (v132).trans (by rw [Part.allotted,Nat.max_eq_right (Nat.le_of_lt hz)])
    obtain ⟨u140,s140,h140,w136,v136,k136,m136⟩ := clip h136 atMin
    have test : (s140.reg 6).toNat < (s140.reg 7).toNat ↔ cap ≤ z.allotted+7 := by
      rw [v136,k136 7 (by decide),atMin,← addrPlus,BitVec.add_comm,addrNat hm,Nat.add_comm z.allotted]
      exact sumOver _ _ (by decide) hm
    by_cases hz : z.allotted+7 < cap
    · simp only [ite_eq_left hz]
      obtain ⟨u144,s144,h144,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (52) .BLTU) (tailWide (by decide) (by decide)) (decode340 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (52) (by apply access0_of_mod2; change (s140.pc + addr 52).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 344 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (52 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s140.pc + 4#64 = e.base + addr 344 := advanceAt h140.ready.pc 4
          unfold cpuAdvance;rw [nxt]) rfl
      exact ⟨⟨u144,s144⟩,⟨h144,
        ((k140 10).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans r0))))),
        ((k140 11).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11).trans ((k124 11 (by decide)).trans r1))))),
        ((k140 12).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans r2))))),
        ((k140 13).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans ((k128 13).trans ((k124 13 (by decide)).trans r3))))),
        ((k140 5).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans r4))))),
        ((k140 6).trans v136),
        (((m140).trans ((m136).trans ((m132).trans ((m128).trans m124))))).trans mem⟩,
        ((w124).join ((w128).join ((w132).join ((w136).join w140))))⟩
    · simp only [ite_eq_right hz]
      have dest140 : s140.pc + (52 : Addr) = e.base + addr 392 := by rw [h140.ready.pc,BitVec.add_assoc];rfl
      obtain ⟨u180,s180,h180,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (52) .BLTU) (tailWide (by decide) (by decide)) (decode340 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (52) (by apply access0_of_mod2; change (s140.pc + addr 52).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 392 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (52 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
          rw [dest140]) rfl
      exact ⟨⟨u180,s180⟩,⟨h180,
        (((m140).trans ((m136).trans ((m132).trans ((m128).trans m124))))).trans mem⟩,
        ((w124).join ((w128).join ((w132).join ((w136).join w140))))⟩
  · rw [reserve,ite_eq_right hz]
    have dest128 : s128.pc + (8 : Addr) = e.base + addr 336 := by rw [h128.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u136,s136,h136,w128,k128,m128⟩ := jumpStep h128 (by decide) (by decide)
      (br 7 6 (8) .BGEU) (tailWide (by decide) (by decide)) (decode328 _ _ h128.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h128.ready.agree h128.ready.board 7 6 (8) (by decide) (h128.ready.even (by decide) (by decide))) 336 rfl (by
        change (if decide ((s128.reg 6).toNat ≤ (s128.reg 7).toNat) then ({s128 with pc := s128.pc + (8 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_true (testMin.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
        rw [dest128]) rfl
    have atMin : s136.reg 7 = addr z.allotted := (((k128 7).trans ((k124 7 (by decide)).trans r8))).trans (by rw [Part.allotted,Nat.max_eq_left (Nat.le_of_not_lt hz)])
    obtain ⟨u140,s140,h140,w136,v136,k136,m136⟩ := clip h136 atMin
    have test : (s140.reg 6).toNat < (s140.reg 7).toNat ↔ cap ≤ z.allotted+7 := by
      rw [v136,k136 7 (by decide),atMin,← addrPlus,BitVec.add_comm,addrNat hm,Nat.add_comm z.allotted]
      exact sumOver _ _ (by decide) hm
    by_cases hz : z.allotted+7 < cap
    · simp only [ite_eq_left hz]
      obtain ⟨u144,s144,h144,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (52) .BLTU) (tailWide (by decide) (by decide)) (decode340 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (52) (by apply access0_of_mod2; change (s140.pc + addr 52).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 344 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (52 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s140.pc + 4#64 = e.base + addr 344 := advanceAt h140.ready.pc 4
          unfold cpuAdvance;rw [nxt]) rfl
      exact ⟨⟨u144,s144⟩,⟨h144,
        ((k140 10).trans ((k136 10 (by decide)).trans ((k128 10).trans ((k124 10 (by decide)).trans r0)))),
        ((k140 11).trans ((k136 11 (by decide)).trans ((k128 11).trans ((k124 11 (by decide)).trans r1)))),
        ((k140 12).trans ((k136 12 (by decide)).trans ((k128 12).trans ((k124 12 (by decide)).trans r2)))),
        ((k140 13).trans ((k136 13 (by decide)).trans ((k128 13).trans ((k124 13 (by decide)).trans r3)))),
        ((k140 5).trans ((k136 5 (by decide)).trans ((k128 5).trans ((k124 5 (by decide)).trans r4)))),
        ((k140 6).trans v136),
        (((m140).trans ((m136).trans ((m128).trans m124)))).trans mem⟩,
        ((w124).join ((w128).join ((w136).join w140)))⟩
    · simp only [ite_eq_right hz]
      have dest140 : s140.pc + (52 : Addr) = e.base + addr 392 := by rw [h140.ready.pc,BitVec.add_assoc];rfl
      obtain ⟨u180,s180,h180,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (52) .BLTU) (tailWide (by decide) (by decide)) (decode340 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (52) (by apply access0_of_mod2; change (s140.pc + addr 52).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 392 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (52 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
          rw [dest140]) rfl
      exact ⟨⟨u180,s180⟩,⟨h180,
        (((m140).trans ((m136).trans ((m128).trans m124)))).trans mem⟩,
        ((w124).join ((w128).join ((w136).join w140)))⟩


end Lantern.Proofs.RISCV64.BeaconStateCopy
