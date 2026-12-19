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


theorem blockMultiply (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.extra ≤ z.row.limit → (backend e m a).check b h pos z s →
    ∃ t, (if z.used+z.request < cap then (backend e m a).plus b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (product a h .riscv64) := by
  intro b s h pos z rs _stable cur limit hs
  let s108 := s.cpu
  let u108 := s.sail
  obtain ⟨h108,r0,r1,r2,r3,r4,r8,r6,mem⟩ := hs
  obtain ⟨u112,s112,h112,w108,v108,k108,m108⟩ := loadInput ha he h108
    (by decide) (by decide) 29 13 24 (by decide) (tailWide (by decide) (by decide)) (decode308 _ _ h108.ready.board)
    (cur.tableWord (i:=24) he.layout (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 24)) z.row.width cur.loaded.width
  obtain ⟨u116,s116,h116,w112,v112,k112,m112⟩ := writeReg h112 (by decide) (by decide)
    (times) (tailWide (by decide) (by decide)) (decode312 _ _ h112.ready.board)
    (retireTimes h112.ready) rfl 16 (by decide) (addr z.request) (by
        change cpuPut (cpuAdvance s112 4) 16 (mult_to_bits_half (l := 64) .Signed .Signed (s112.reg 28) (s112.reg 29) .Low) = _
        rw [((k108 28 (by decide)).trans r6),v108,lowMul,addrMul,Part.request] <;> rfl) rfl
  obtain ⟨u120,s120,h120,w116,v116,k116,m116⟩ := writeReg h116 (by decide) (by decide)
    (alu 7 7 16 .ADD) (tailWide (by decide) (by decide)) (decode316 _ _ h116.ready.board)
    (lantern_store_size.retireAdd _ _ h116.ready.agree h116.ready.board 7 7 16) rfl 7 (by decide) (addr (z.used+z.request)) (by
        change cpuPut (cpuAdvance s116 4) 7 (s116.reg 7 + s116.reg 16) = _
        rw [((k112 7 (by decide)).trans ((k108 7 (by decide)).trans r8)),v112,addrPlus] <;> rfl) rfl
  have test : (s120.reg 7).toNat < (s120.reg 16).toNat ↔ cap ≤ z.used+z.request := by
    rw [v116,((k116 16 (by decide)).trans v112),← addrPlus,addrNat ((limitTest cur.valid).mp limit)]
    exact sumOver _ _ (cur.valid.usedLt he.layout) ((limitTest cur.valid).mp limit)
  by_cases hz : z.used+z.request < cap
  · simp only [ite_eq_left hz]
    obtain ⟨u124,s124,h124,w120,k120,m120⟩ := jumpStep h120 (by decide) (by decide)
      (br 7 16 (72) .BLTU) (tailWide (by decide) (by decide)) (decode320 _ _ h120.ready.board)
      (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 7 16 (72) (by apply access0_of_mod2; change (s120.pc + addr 72).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 324 rfl (by
        change (if decide ((s120.reg 7).toNat < (s120.reg 16).toNat) then ({s120 with pc := s120.pc + (72 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s120.pc + 4#64 = e.base + addr 324 := advanceAt h120.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u124,s124⟩,⟨h124,
      ((k120 10).trans ((k116 10 (by decide)).trans ((k112 10 (by decide)).trans ((k108 10 (by decide)).trans r0)))),
      ((k120 11).trans ((k116 11 (by decide)).trans ((k112 11 (by decide)).trans ((k108 11 (by decide)).trans r1)))),
      ((k120 12).trans ((k116 12 (by decide)).trans ((k112 12 (by decide)).trans ((k108 12 (by decide)).trans r2)))),
      ((k120 13).trans ((k116 13 (by decide)).trans ((k112 13 (by decide)).trans ((k108 13 (by decide)).trans r3)))),
      ((k120 5).trans ((k116 5 (by decide)).trans ((k112 5 (by decide)).trans ((k108 5 (by decide)).trans r4)))),
      ((k120 7).trans v116),
      (((m120).trans ((m116).trans ((m112).trans m108)))).trans mem⟩,
      ((w108).join ((w112).join ((w116).join w120)))⟩
  · simp only [ite_eq_right hz]
    have dest120 : s120.pc + (72 : Addr) = e.base + addr 392 := by rw [h120.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w120,k120,m120⟩ := jumpStep h120 (by decide) (by decide)
      (br 7 16 (72) .BLTU) (tailWide (by decide) (by decide)) (decode320 _ _ h120.ready.board)
      (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 7 16 (72) (by apply access0_of_mod2; change (s120.pc + addr 72).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 392 rfl (by
        change (if decide ((s120.reg 7).toNat < (s120.reg 16).toNat) then ({s120 with pc := s120.pc + (72 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
        rw [dest120]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m120).trans ((m116).trans ((m112).trans m108)))).trans mem⟩,
      ((w108).join ((w112).join ((w116).join w120)))⟩


end Lantern.Proofs.RISCV64.BeaconStateCopy
