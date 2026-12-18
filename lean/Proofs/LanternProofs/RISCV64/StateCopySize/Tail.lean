import LanternProofs.RISCV64.StateCopySize.Start

noncomputable section
namespace Lantern.Proofs.RISCV64.StateCopySize

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.StateCopySize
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


theorem blockQuery (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → (backend e m a).amount h pos z s →
    ∃ t, (if z.extra ≤ z.row.limit then (backend e m a).check h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (Lantern.Reference.StateCopySize.query a h z .riscv64) := by
  intro s h pos z rs cur hs
  let s88 := s.cpu
  let u88 := s.sail
  obtain ⟨h88,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨u92,s92,h92,w88,v88,k88,m88⟩ := loadInput ha he h88
    (by decide) (by decide) 6 13 16 (by decide) (tailWide (by decide) (by decide)) (decode88 _ _ h88.ready.board)
    (cur.tableWord (i:=16) he (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 16)) z.row.room cur.loaded.room
  obtain ⟨u96,s96,h96,w92,v92,k92,m92⟩ := writeReg h92 (by decide) (by decide)
    (alu 6 11 6 .ADD) (tailWide (by decide) (by decide)) (decode92 _ _ h92.ready.board)
    (lantern_store_size.retireAdd _ _ h92.ready.agree h92.ready.board 6 11 6) rfl 6 (by decide) (addr (a.room+z.row.room)) (by
        change cpuPut (cpuAdvance s92 4) 6 (s92.reg 11 + s92.reg 6) = _
        rw [((k88 11 (by decide)).trans r1),v88,addrPlus] <;> rfl) rfl
  obtain ⟨u100,s100,h100,w96,v96,k96,m96⟩ := loadInput ha he h96
    (by decide) (by decide) 28 6 0 (by decide) (tailWide (by decide) (by decide)) (decode96 _ _ h96.ready.board)
    (cur.roomWord he) (by rw [v92];exact BitVec.add_zero _) z.extra cur.valid.extraEq
  obtain ⟨u104,s104,h104,w100,v100,k100,m100⟩ := loadInput ha he h100
    (by decide) (by decide) 29 13 40 (by decide) (tailWide (by decide) (by decide)) (decode100 _ _ h100.ready.board)
    (cur.tableWord (i:=40) he (by decide) (by decide)) (by rw [((k96 13 (by decide)).trans ((k92 13 (by decide)).trans ((k88 13 (by decide)).trans r3)))];exact (addrPlus _ 40)) z.row.limit cur.loaded.limit
  have test : (s104.reg 29).toNat < (s104.reg 28).toNat ↔ ¬ z.extra ≤ z.row.limit := by
    rw [v100,((k100 28 (by decide)).trans v96),addrNat (show z.row.limit < cap from
      cur.loaded.limit ▸ SaturatingSub.u64At_lt m (a.table+h+40)),
      addrNat (show z.extra < cap from cur.valid.extraEq ▸ SaturatingSub.u64At_lt m (a.room+z.row.room))]
    omega
  by_cases hz : z.extra ≤ z.row.limit
  · simp only [ite_eq_left hz]
    obtain ⟨u108,s108,h108,w104,k104,m104⟩ := jumpStep h104 (by decide) (by decide)
      (br 29 28 (76) .BLTU) (tailWide (by decide) (by decide)) (decode104 _ _ h104.ready.board)
      (lantern_store_size.retireBltu _ _ h104.ready.agree h104.ready.board 29 28 (76) (by apply access0_of_mod2; change (s104.pc + addr 76).toNat%2 = 0;rw [h104.ready.pc,BitVec.add_assoc,addrPlus,pcNat h104.ready.code (by decide)];have := h104.ready.code.aligned;omega)) 108 rfl (by
        change (if decide ((s104.reg 29).toNat < (s104.reg 28).toNat) then ({s104 with pc := s104.pc + (76 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (fun hn => hn hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s104.pc + 4#64 = e.base + addr 108 := advanceAt h104.ready.pc 4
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
    have dest104 : s104.pc + (76 : Addr) = e.base + addr 180 := by rw [h104.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w104,k104,m104⟩ := jumpStep h104 (by decide) (by decide)
      (br 29 28 (76) .BLTU) (tailWide (by decide) (by decide)) (decode104 _ _ h104.ready.board)
      (lantern_store_size.retireBltu _ _ h104.ready.agree h104.ready.board 29 28 (76) (by apply access0_of_mod2; change (s104.pc + addr 76).toNat%2 = 0;rw [h104.ready.pc,BitVec.add_assoc,addrPlus,pcNat h104.ready.code (by decide)];have := h104.ready.code.aligned;omega)) 180 rfl (by
        change (if decide ((s104.reg 29).toNat < (s104.reg 28).toNat) then ({s104 with pc := s104.pc + (76 : Addr)} : CPU) else cpuAdvance s104 4) = _
        simp only [decide_eq_true (test.mpr hz),ite_true,ite_false,Bool.false_eq_true]
        rw [dest104]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m104).trans ((m100).trans ((m96).trans ((m92).trans m88))))).trans mem⟩,
      ((w88).join ((w92).join ((w96).join ((w100).join w104))))⟩

theorem blockMultiply (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.extra ≤ z.row.limit → (backend e m a).check h pos z s →
    ∃ t, (if z.used+z.request < cap then (backend e m a).plus h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (product a h .riscv64) := by
  intro s h pos z rs cur limit hs
  let s108 := s.cpu
  let u108 := s.sail
  obtain ⟨h108,r0,r1,r2,r3,r4,r8,r6,mem⟩ := hs
  obtain ⟨u112,s112,h112,w108,v108,k108,m108⟩ := loadInput ha he h108
    (by decide) (by decide) 29 13 24 (by decide) (tailWide (by decide) (by decide)) (decode108 _ _ h108.ready.board)
    (cur.tableWord (i:=24) he (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 24)) z.row.width cur.loaded.width
  obtain ⟨u116,s116,h116,w112,v112,k112,m112⟩ := writeReg h112 (by decide) (by decide)
    (times) (tailWide (by decide) (by decide)) (decode112 _ _ h112.ready.board)
    (retireTimes h112.ready) rfl 16 (by decide) (addr z.request) (by
        change cpuPut (cpuAdvance s112 4) 16 (mult_to_bits_half (l := 64) .Signed .Signed (s112.reg 28) (s112.reg 29) .Low) = _
        rw [((k108 28 (by decide)).trans r6),v108,lowMul,addrMul,Part.request] <;> rfl) rfl
  obtain ⟨u120,s120,h120,w116,v116,k116,m116⟩ := writeReg h116 (by decide) (by decide)
    (alu 7 7 16 .ADD) (tailWide (by decide) (by decide)) (decode116 _ _ h116.ready.board)
    (lantern_store_size.retireAdd _ _ h116.ready.agree h116.ready.board 7 7 16) rfl 7 (by decide) (addr (z.used+z.request)) (by
        change cpuPut (cpuAdvance s116 4) 7 (s116.reg 7 + s116.reg 16) = _
        rw [((k112 7 (by decide)).trans ((k108 7 (by decide)).trans r8)),v112,addrPlus] <;> rfl) rfl
  have test : (s120.reg 7).toNat < (s120.reg 16).toNat ↔ cap ≤ z.used+z.request := by
    rw [v116,((k116 16 (by decide)).trans v112),← addrPlus,addrNat ((limitTest cur.valid).mp limit)]
    exact sumOver _ _ (cur.valid.usedLt he) ((limitTest cur.valid).mp limit)
  by_cases hz : z.used+z.request < cap
  · simp only [ite_eq_left hz]
    obtain ⟨u124,s124,h124,w120,k120,m120⟩ := jumpStep h120 (by decide) (by decide)
      (br 7 16 (60) .BLTU) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
      (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 7 16 (60) (by apply access0_of_mod2; change (s120.pc + addr 60).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 124 rfl (by
        change (if decide ((s120.reg 7).toNat < (s120.reg 16).toNat) then ({s120 with pc := s120.pc + (60 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s120.pc + 4#64 = e.base + addr 124 := advanceAt h120.ready.pc 4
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
    have dest120 : s120.pc + (60 : Addr) = e.base + addr 180 := by rw [h120.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w120,k120,m120⟩ := jumpStep h120 (by decide) (by decide)
      (br 7 16 (60) .BLTU) (tailWide (by decide) (by decide)) (decode120 _ _ h120.ready.board)
      (lantern_store_size.retireBltu _ _ h120.ready.agree h120.ready.board 7 16 (60) (by apply access0_of_mod2; change (s120.pc + addr 60).toNat%2 = 0;rw [h120.ready.pc,BitVec.add_assoc,addrPlus,pcNat h120.ready.code (by decide)];have := h120.ready.code.aligned;omega)) 180 rfl (by
        change (if decide ((s120.reg 7).toNat < (s120.reg 16).toNat) then ({s120 with pc := s120.pc + (60 : Addr)} : CPU) else cpuAdvance s120 4) = _
        simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
        rw [dest120]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m120).trans ((m116).trans ((m112).trans m108)))).trans mem⟩,
      ((w108).join ((w112).join ((w116).join w120)))⟩

theorem blockMinimum (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → z.used+z.request < cap → (backend e m a).plus h pos z s →
    ∃ t, (if z.allotted+7 < cap then (backend e m a).round h pos z t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (reserve a h z .riscv64) := by
  intro s h pos z rs cur small hs
  let s124 := s.cpu
  let u124 := s.sail
  obtain ⟨h124,r0,r1,r2,r3,r4,r8,mem⟩ := hs
  obtain ⟨u128,s128,h128,w124,v124,k124,m124⟩ := loadInput ha he h124
    (by decide) (by decide) 6 13 32 (by decide) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
    (cur.tableWord (i:=32) he (by decide) (by decide)) (by rw [r3];exact (addrPlus _ 32)) z.row.minimum cur.loaded.minimum
  have testMin : (s128.reg 6).toNat ≤ (s128.reg 7).toNat ↔ z.row.minimum ≤ z.used+z.request := by
    rw [v124,((k124 7 (by decide)).trans r8),addrNat (show z.row.minimum < cap from
      cur.loaded.minimum ▸ SaturatingSub.u64At_lt m (a.table+h+32)),addrNat small]
  have hm := allottedLt cur.loaded small
  have clip : ∀ {u : SailMachine} {s : CPU}, Live e m a 136 u s → s.reg 7 = addr z.allotted →
      ∃ v t, Live e m a 140 v t ∧ Segment e u s v t [quiet e 136] ∧ t.reg 6 = addr (z.allotted+7) ∧
        (∀ k, k ≠ 6 → t.reg k = s.reg k) ∧ t.mem = s.mem := by
    intro u s hh reg
    exact writeReg hh (by decide) (by decide) (addi 6 7 7) (tailWide (by decide) (by decide))
      (decode136 _ _ hh.ready.board) (lantern_store_size.retireAddi _ _ hh.ready.agree hh.ready.board _ _ _)
      rfl _ (by decide) _ (by change cpuPut _ 6 (s.reg 7 + addr 7) = _;rw [reg,addrPlus]) rfl
  by_cases hz : z.used+z.request < z.row.minimum
  · rw [reserve,ite_eq_left hz]
    obtain ⟨u132,s132,h132,w128,k128,m128⟩ := jumpStep h128 (by decide) (by decide)
      (br 7 6 (8) .BGEU) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h128.ready.agree h128.ready.board 7 6 (8) (by decide) (h128.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide ((s128.reg 6).toNat ≤ (s128.reg 7).toNat) then ({s128 with pc := s128.pc + (8 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_false ((not_congr testMin).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s128.pc + 4#64 = e.base + addr 132 := advanceAt h128.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u136,s136,h136,w132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide)
      (addi 7 6 0) (tailWide (by decide) (by decide)) (decode132 _ _ h132.ready.board)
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
        (br 6 7 (40) .BLTU) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (40) (by apply access0_of_mod2; change (s140.pc + addr 40).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 144 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (40 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s140.pc + 4#64 = e.base + addr 144 := advanceAt h140.ready.pc 4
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
      have dest140 : s140.pc + (40 : Addr) = e.base + addr 180 := by rw [h140.ready.pc,BitVec.add_assoc];rfl
      obtain ⟨u180,s180,h180,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (40) .BLTU) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (40) (by apply access0_of_mod2; change (s140.pc + addr 40).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 180 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (40 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
          rw [dest140]) rfl
      exact ⟨⟨u180,s180⟩,⟨h180,
        (((m140).trans ((m136).trans ((m132).trans ((m128).trans m124))))).trans mem⟩,
        ((w124).join ((w128).join ((w132).join ((w136).join w140))))⟩
  · rw [reserve,ite_eq_right hz]
    have dest128 : s128.pc + (8 : Addr) = e.base + addr 136 := by rw [h128.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u136,s136,h136,w128,k128,m128⟩ := jumpStep h128 (by decide) (by decide)
      (br 7 6 (8) .BGEU) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h128.ready.agree h128.ready.board 7 6 (8) (by decide) (h128.ready.even (by decide) (by decide))) 136 rfl (by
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
        (br 6 7 (40) .BLTU) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (40) (by apply access0_of_mod2; change (s140.pc + addr 40).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 144 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (40 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
          have nxt : s140.pc + 4#64 = e.base + addr 144 := advanceAt h140.ready.pc 4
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
      have dest140 : s140.pc + (40 : Addr) = e.base + addr 180 := by rw [h140.ready.pc,BitVec.add_assoc];rfl
      obtain ⟨u180,s180,h180,w140,k140,m140⟩ := jumpStep h140 (by decide) (by decide)
        (br 6 7 (40) .BLTU) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
        (lantern_store_size.retireBltu _ _ h140.ready.agree h140.ready.board 6 7 (40) (by apply access0_of_mod2; change (s140.pc + addr 40).toNat%2 = 0;rw [h140.ready.pc,BitVec.add_assoc,addrPlus,pcNat h140.ready.code (by decide)];have := h140.ready.code.aligned;omega)) 180 rfl (by
          change (if decide ((s140.reg 6).toNat < (s140.reg 7).toNat) then ({s140 with pc := s140.pc + (40 : Addr)} : CPU) else cpuAdvance s140 4) = _
          simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
          rw [dest140]) rfl
      exact ⟨⟨u180,s180⟩,⟨h180,
        (((m140).trans ((m136).trans ((m128).trans m124)))).trans mem⟩,
        ((w124).join ((w128).join ((w136).join w140)))⟩

theorem blockAdd (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos} {z : Part}, pos < cap → z.allotted+7 < cap → (backend e m a).round h pos z s →
    ∃ t, (if pos+z.space < cap then (backend e m a).turnAt h (pos+z.space) t else (backend e m a).failed t) ∧
      (backend e m a).segment s t (advance .riscv64) := by
  intro s h pos z hp good hs
  let s144 := s.cpu
  let u144 := s.sail
  obtain ⟨h144,r0,r1,r2,r3,r4,r5,mem⟩ := hs
  obtain ⟨u148,s148,h148,w144,v144,k144,m144⟩ := writeReg h144 (by decide) (by decide)
    (shift 6 6 3 .SRLI) (tailWide (by decide) (by decide)) (decode144 _ _ h144.ready.board)
    (lantern_store_size.retireSrl _ _ h144.ready.agree h144.ready.board 6 6 3) rfl 6 (by decide) (addr (z.allotted+7) >>> 3) (by
        change cpuPut (cpuAdvance s144 4) 6 (s144.reg 6 >>> 3) = _
        rw [r5] <;> rfl) rfl
  obtain ⟨u152,s152,h152,w148,v148,k148,m148⟩ := writeReg h148 (by decide) (by decide)
    (shift 6 6 3 .SLLI) (tailWide (by decide) (by decide)) (decode148 _ _ h148.ready.board)
    (lantern_store_size.retireSll _ _ h148.ready.agree h148.ready.board 6 6 3) rfl 6 (by decide) (addr z.space) (by
        change cpuPut (cpuAdvance s148 4) 6 (s148.reg 6 <<< 3) = _
        rw [v144,rounded _ good] <;> rfl) rfl
  obtain ⟨u156,s156,h156,w152,v152,k152,m152⟩ := writeReg h152 (by decide) (by decide)
    (alu 5 5 6 .ADD) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
    (lantern_store_size.retireAdd _ _ h152.ready.agree h152.ready.board 5 5 6) rfl 5 (by decide) (addr (pos+z.space)) (by
        change cpuPut (cpuAdvance s152 4) 5 (s152.reg 5 + s152.reg 6) = _
        rw [((k148 5 (by decide)).trans ((k144 5 (by decide)).trans r4)),v148,addrPlus] <;> rfl) rfl
  have test : (s156.reg 5).toNat < (s156.reg 6).toNat ↔ cap ≤ pos+z.space := by
    rw [v152,((k152 6 (by decide)).trans v148),← addrPlus,addrNat (spaceLt good)]
    exact sumOver _ _ hp (spaceLt good)
  by_cases hz : pos+z.space < cap
  · simp only [ite_eq_left hz]
    obtain ⟨u160,s160,h160,w156,k156,m156⟩ := jumpStep h156 (by decide) (by decide)
      (br 5 6 (24) .BLTU) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
      (lantern_store_size.retireBltu _ _ h156.ready.agree h156.ready.board 5 6 (24) (by apply access0_of_mod2; change (s156.pc + addr 24).toNat%2 = 0;rw [h156.ready.pc,BitVec.add_assoc,addrPlus,pcNat h156.ready.code (by decide)];have := h156.ready.code.aligned;omega)) 160 rfl (by
        change (if decide ((s156.reg 5).toNat < (s156.reg 6).toNat) then ({s156 with pc := s156.pc + (24 : Addr)} : CPU) else cpuAdvance s156 4) = _
        simp only [decide_eq_false ((not_congr test).mpr (Nat.not_le.mpr hz)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s156.pc + 4#64 = e.base + addr 160 := advanceAt h156.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u160,s160⟩,⟨h160,
      ((k156 10).trans ((k152 10 (by decide)).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans r0)))),
      ((k156 11).trans ((k152 11 (by decide)).trans ((k148 11 (by decide)).trans ((k144 11 (by decide)).trans r1)))),
      ((k156 12).trans ((k152 12 (by decide)).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans r2)))),
      ((k156 13).trans ((k152 13 (by decide)).trans ((k148 13 (by decide)).trans ((k144 13 (by decide)).trans r3)))),
      ((k156 5).trans v152),
      (((m156).trans ((m152).trans ((m148).trans m144)))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩
  · simp only [ite_eq_right hz]
    have dest156 : s156.pc + (24 : Addr) = e.base + addr 180 := by rw [h156.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u180,s180,h180,w156,k156,m156⟩ := jumpStep h156 (by decide) (by decide)
      (br 5 6 (24) .BLTU) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
      (lantern_store_size.retireBltu _ _ h156.ready.agree h156.ready.board 5 6 (24) (by apply access0_of_mod2; change (s156.pc + addr 24).toNat%2 = 0;rw [h156.ready.pc,BitVec.add_assoc,addrPlus,pcNat h156.ready.code (by decide)];have := h156.ready.code.aligned;omega)) 180 rfl (by
        change (if decide ((s156.reg 5).toNat < (s156.reg 6).toNat) then ({s156 with pc := s156.pc + (24 : Addr)} : CPU) else cpuAdvance s156 4) = _
        simp only [decide_eq_true (test.mpr (Nat.le_of_not_lt hz)),ite_true,ite_false,Bool.false_eq_true]
        rw [dest156]) rfl
    exact ⟨⟨u180,s180⟩,⟨h180,
      (((m156).trans ((m152).trans ((m148).trans m144)))).trans mem⟩,
      ((w144).join ((w148).join ((w152).join w156)))⟩

theorem blockTurn (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos}, (backend e m a).turnAt h pos s → ∃ t, (backend e m a).row (h+48) pos t ∧ (backend e m a).segment s t (Lantern.Reference.StateCopySize.turn .riscv64) := by
  intro s h pos hs
  let s160 := s.cpu
  let u160 := s.sail
  obtain ⟨h160,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u164,s164,h164,w160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide)
    (addi 13 13 48) (tailWide (by decide) (by decide)) (decode160 _ _ h160.ready.board)
    (lantern_store_size.retireAddi _ _ h160.ready.agree h160.ready.board 13 13 (48)) rfl 13 (by decide) (addr (a.table+(h+48))) (by
        change cpuPut (cpuAdvance s160 4) 13 (s160.reg 13 + addr 48) = _
        rw [r3,addrPlus,Nat.add_assoc] <;> rfl) rfl
  have dest164 : s164.pc + (-148 : Addr) = e.base + addr 16 := by rw [h164.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u16,s16,h16,w164,k164,m164⟩ := jumpStep h164 (by decide) (by decide)
    (jump (-148)) (tailWide (by decide) (by decide)) (decode164 _ _ h164.ready.board)
    (ProduceInSlashing.retireJump _ _ h164.ready.agree h164.ready.board (-148) (by decide) (h164.ready.even (by decide) (by decide))) 16 rfl (by
      change ({s164 with pc := s164.pc + (-148 : Addr)} : CPU) = _; rw [dest164]) rfl
  exact ⟨⟨u16,s16⟩,⟨h16,
    ((k164 10).trans ((k160 10 (by decide)).trans r0)),
    ((k164 11).trans ((k160 11 (by decide)).trans r1)),
    ((k164 12).trans ((k160 12 (by decide)).trans r2)),
    ((k164 13).trans v160),
    ((k164 5).trans ((k160 5 (by decide)).trans r4)),
    (((m164).trans m160)).trans mem⟩,
    ((w160).join w164)⟩

theorem blockReport (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → pos < cap → (backend e m a).row h pos s →
    ∃ t, (backend e m a).done Status.OK t ∧ Output m a pos ((backend e m a).mem t) ∧
      (backend e m a).segment s t (Lantern.Reference.StateCopySize.fetch a h .riscv64 ++ Lantern.Reference.StateCopySize.publish a .riscv64 ++ ok .riscv64) := by
  intro s h pos cur hp hs
  let s16 := s.cpu
  let u16 := s.sail
  obtain ⟨h16,r0,r1,r2,r3,r4,mem⟩ := hs
  obtain ⟨u20,s20,h20,w16,v16,k16,m16⟩ := loadInput ha he h16
    (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
    (cur.firstWord he) (by rw [r3];exact BitVec.add_zero _) 0 cur.stop
  have dest20 : s20.pc + (148 : Addr) = e.base + addr 168 := by rw [h20.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u168,s168,h168,w20,k20,m20⟩ := jumpStep h20 (by decide) (by decide)
    (br 6 0 (148) .BEQ) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
    (ProduceInSlashing.retireBeq _ _ h20.ready.agree h20.ready.board 6 0 (148) (by decide) (h20.ready.even (by decide) (by decide))) 168 rfl (by
      change (if decide (s20.reg 6 = s20.reg 0) then ({s20 with pc := s20.pc + (148 : Addr)} : CPU) else cpuAdvance s20 4) = _
      simp only [v16,show s20.reg 0 = (0 : Addr) from rfl,decide_eq_true (show addr 0 = 0 from rfl),ite_true,ite_false,Bool.false_eq_true]
      rw [dest20]) rfl
  obtain ⟨u172,s172,h172,w168,k168,stored⟩ := storeData ha h168 (by decide) (by decide)
    5 12 0 (tailWide (by decide) (by decide)) (decode168 _ _ h168.ready.board) he.sizeWord
    (by rw [((k20 12).trans ((k16 12 (by decide)).trans r2))];exact BitVec.add_zero _) pos hp (((k20 5).trans ((k16 5 (by decide)).trans r4)))
  obtain ⟨u176,s176,h176,w172,v172,k172,m172⟩ := writeReg h172 (by decide) (by decide)
    (addi 10 0 0) (tailWide (by decide) (by decide)) (decode172 _ _ h172.ready.board)
    (lantern_store_size.retireAddi _ _ h172.ready.agree h172.ready.board 10 0 (0)) rfl 10 (by decide) (addr 0) (rfl) rfl
  have published : HoldsU64 s176.mem a.size pos := by rw [m172];exact stored
  have out : Output m a pos s176.mem := by rw [Output,ite_eq_left hp];exact ⟨published,h176.memory⟩
  exact ⟨⟨u176,s176⟩,⟨h176,
    v172⟩,
    out,((w16).join ((w20).join ((w168).join w172)))⟩

theorem blockError (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s}, (backend e m a).failed s → ∃ t, (backend e m a).done Status.INVALID_OVERFLOW t ∧ (backend e m a).mem t = m ∧ (backend e m a).segment s t (overflow .riscv64) := by
  intro s hs
  let s180 := s.cpu
  let u180 := s.sail
  obtain ⟨h180,mem⟩ := hs
  obtain ⟨u184,s184,h184,w180,v180,k180,m180⟩ := writeReg h180 (by decide) (by decide)
    (addi 10 0 4) (tailWide (by decide) (by decide)) (decode180 _ _ h180.ready.board)
    (lantern_store_size.retireAddi _ _ h180.ready.agree h180.ready.board 10 0 (4)) rfl 10 (by decide) (addr 4) (rfl) rfl
  exact ⟨⟨u184,s184⟩,⟨h184,
    v180⟩,
    m180.trans mem,w180⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockInit ha he,
    blockLoad ha he,
    blockSimple ha he,
    blockBeginscan ha he,
    blockMore ha he,
    blockLast ha he,
    blockQuery ha he,
    blockMultiply ha he,
    blockMinimum ha he,
    blockAdd ha he,
    blockTurn ha he,
    blockReport ha he,
    blockError ha he⟩

end Lantern.Proofs.RISCV64.StateCopySize
