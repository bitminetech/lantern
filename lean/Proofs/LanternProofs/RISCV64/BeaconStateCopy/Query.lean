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


theorem blockQuery (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → (backend e m a).ready b h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then (backend e m a).check b h pos z t else (backend e m a).failed b t) ∧
      (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.query a h z .riscv64) := by
  intro b s h pos z rs _stable cur hs
  let s88 := s.cpu
  let u88 := s.sail
  obtain ⟨h88,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨u92,s92,h92,w88,v88,k88,m88⟩ := loadInput ha he h88
    (by decide) (by decide) 6 13 16 (by decide) (tailWide (by decide) (by decide)) (decode288 _ _ h88.ready.board)
    (cur.tableWord (i:=16) he.layout (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 16)) z.row.room cur.loaded.room
  obtain ⟨u96,s96,h96,w92,v92,k92,m92⟩ := writeReg h92 (by decide) (by decide)
    (alu 6 11 6 .ADD) (tailWide (by decide) (by decide)) (decode292 _ _ h92.ready.board)
    (lantern_store_size.retireAdd _ _ h92.ready.agree h92.ready.board 6 11 6) rfl 6 (by decide) (addr (a.room+z.row.room)) (by
        change cpuPut (cpuAdvance s92 4) 6 (s92.reg 11 + s92.reg 6) = _
        rw [((k88 11 (by decide)).trans r1),v88,addrPlus] <;> rfl) rfl
  obtain ⟨u100,s100,h100,w96,v96,k96,m96⟩ := loadInput ha he h96
    (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode296 _ _ h96.ready.board)
    (cur.roomWord he.layout) (by rw [v92];exact BitVec.add_zero _) z.extra cur.valid.extraEq
  obtain ⟨u104,s104,h104,w100,v100,k100,m100⟩ := loadInput ha he h100
    (by decide) (by decide) 29 13 40 (by decide) (tailWide (by decide) (by decide)) (decode300 _ _ h100.ready.board)
    (cur.tableWord (i:=40) he.layout (by decide) (by decide)) (by rw [((k96 13 (by decide)).trans ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans r3)))];exact (addrPlus _ 40)) z.row.limit cur.loaded.limit
  have test : (s104.reg 29).toNat < (s104.reg 28).toNat ↔ ¬ z.extra ≤ z.row.limit := by
    rw [v100,((k100 28 (by decide)).trans v96),addrNat (show z.row.limit < cap from
      cur.loaded.limit ▸ SaturatingSub.u64At_lt m (a.table+h+40)),
      addrNat (show z.extra < cap from cur.valid.extraEq ▸ SaturatingSub.u64At_lt m (a.room+z.row.room))]
    omega
  by_cases hz : z.extra ≤ z.row.limit
  · simp only [ite_eq_left hz]
    obtain ⟨u108,s108,h108,w104,k104,m104⟩ := jumpStep h104 (by decide) (by decide)
      (br 29 28 (88) .BLTU) (tailWide (by decide) (by decide)) (decode304 _ _ h104.ready.board)
      (lantern_store_size.retireBltu _ _ h104.ready.agree h104.ready.board 29 28 (88) (by apply access0_of_mod2; change (s104.pc + addr 88).toNat%2 = 0;rw [h104.ready.pc,BitVec.add_assoc,addrPlus,pcNat h104.ready.code (by decide)];have := h104.ready.code.aligned;omega)) 308 rfl (by
        change (if decide ((s104.reg 29).toNat < (s104.reg 28).toNat) then ({s104 with pc := s104.pc + (88 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (fun hn => hn hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s104.pc + 4#64 = e.base + addr 308 := advanceAt h104.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u108,s108⟩,⟨h108,
      ((k104 10).trans ((k100 10 (by decide)).trans ((k96 10 (by decide)).trans ((k92 10 (by decide)).trans ((k88 10 (by decide)).trans r0))))),
      ((k104 11).trans ((k100 11 (by decide)).trans ((k96 11 (by decide)).trans ((k92 11 (by decide)).trans ((k88 11 (by decide)).trans r1))))),
      ((k104 12).trans ((k100 12 (by decide)).trans ((k96 12 (by decide)).trans ((k92 12 (by decide)).trans ((k88 12 (by decide)).trans r2))))),
      ((k104 13).trans ((k100 13 (by decide)).trans ((k96 13 (by decide)).trans ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans r3))))),
      ((k104 5).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans ((k92 5 (by decide)).trans ((k88 5 (by decide)).trans r4))))),
      ((k104 7).trans ((k100 7 (by decide)).trans ((k96 7 (by decide)).trans ((k92 7 (by decide)).trans ((k88 7 (by decide)).trans r8))))),
      ((k104 28).trans ((k100 28 (by decide)).trans v96)),
      (((m104).trans ((m100).trans ((m96).trans ((m92).trans m88))))).trans mem⟩,
      ((w88).join ((w92).join ((w96).join ((w100).join w104))))⟩
  · simp only [ite_eq_right hz]
    have dest104 : s104.pc + (88 : Addr) = e.base + addr 392 := by rw [h104.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w104,k104,m104⟩ := jumpStep h104 (by decide) (by decide)
      (br 29 28 (88) .BLTU) (tailWide (by decide) (by decide)) (decode304 _ _ h104.ready.board)
      (lantern_store_size.retireBltu _ _ h104.ready.agree h104.ready.board 29 28 (88) (by apply access0_of_mod2; change (s104.pc + addr 88).toNat%2 = 0;rw [h104.ready.pc,BitVec.add_assoc,addrPlus,pcNat h104.ready.code (by decide)];have := h104.ready.code.aligned;omega)) 392 rfl (by
        change (if decide ((s104.reg 29).toNat < (s104.reg 28).toNat) then ({s104 with pc := s104.pc + (88 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_true (test.mpr hz),ite_true,ite_false,Bool.false_eq_true]
        rw [dest104]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m104).trans ((m100).trans ((m96).trans ((m92).trans m88))))).trans mem⟩,
      ((w88).join ((w92).join ((w96).join ((w100).join w104))))⟩


end Lantern.Proofs.RISCV64.BeaconStateCopy
