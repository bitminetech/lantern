import LanternProofs.RISCV64.UpgradeSize.Report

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

theorem blockSelectList (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → (backend e m a).row h pos s →
    ∃ t, (if a.field = 0 then (backend e m a).publishAt pos t else (backend e m a).choose h pos t) ∧
      (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .riscv64 ++ Lantern.Reference.UpgradeSize.selectList a h .riscv64) := by
  intro s h pos cur hs
  let s16 := s.cpu
  let u16 := s.sail
  obtain ⟨h16,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  obtain ⟨u20,s20,h20,p16,v16,k16,m16⟩ := loadInput ha he h16 (by decide) (by decide) 6 13 0 (by decide) (tailWide (by decide) (by decide)) (decode16 _ _ h16.ready.board)
    (cur.firstWord he) (by rw [arg3];exact BitVec.add_zero _) (0) cur.stop
  obtain ⟨u124,s124,h124,p20,k20,m20⟩ := jumpStep h20 (by decide) (by decide) (br 6 0 104 .BEQ) (tailWide (by decide) (by decide)) (decode20 _ _ h20.ready.board)
    (ProduceInSlashing.retireBeq _ _ h20.ready.agree h20.ready.board 6 0 (104) (by decide) (h20.ready.even (by decide) (by decide))) 124 rfl (by
      change (if decide (s20.reg 6 = s20.reg 0) then ({s20 with pc := s20.pc + (104 : Addr)} : CPU) else cpuAdvance s20 4) = _
      simp only [decide_eq_true (show s20.reg 6 = s20.reg 0 by rw [show s20.reg 0 = (0 : Addr) from rfl];exact by rw [v16];rfl),ite_true,ite_false,Bool.false_eq_true]
      rw [h20.ready.pc,BitVec.add_assoc];rfl) rfl
  obtain ⟨u128,s128,h128,p124,v124,k124,m124⟩ := loadInput ha he h124 (by decide) (by decide) 6 13 8 (by decide) (tailWide (by decide) (by decide)) (decode124 _ _ h124.ready.board)
    (cur.endWord (i:=8) he (by decide) (by decide)) (by rw [((k20 13).trans ((k16 13 (by decide)).trans arg3))];exact addrPlus _ 8) (a.field) cur.trailer.field
  by_cases hz : a.field = 0
  · simp only [ite_eq_left hz]
    obtain ⟨u276,s276,h276,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 6 0 148 .BEQ) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBeq _ _ h128.ready.agree h128.ready.board 6 0 (148) (by decide) (h128.ready.even (by decide) (by decide))) 276 rfl (by
        change (if decide (s128.reg 6 = s128.reg 0) then ({s128 with pc := s128.pc + (148 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_true (show s128.reg 6 = s128.reg 0 by rw [show s128.reg 0 = (0 : Addr) from rfl];exact by rw [v124,hz];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h128.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u276,s276⟩,⟨h276,
        ((k128 12).trans ((k124 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans arg2)))),
        ((k128 5).trans ((k124 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans arg4)))),
        ((m128.trans (m124.trans (m20.trans m16)))).trans mem⟩,
      (p16.join (p20.join (p124.join p128)))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨u132,s132,h132,p128,k128,m128⟩ := jumpStep h128 (by decide) (by decide) (br 6 0 148 .BEQ) (tailWide (by decide) (by decide)) (decode128 _ _ h128.ready.board)
      (ProduceInSlashing.retireBeq _ _ h128.ready.agree h128.ready.board 6 0 (148) (by decide) (h128.ready.even (by decide) (by decide))) 132 rfl (by
        change (if decide (s128.reg 6 = s128.reg 0) then ({s128 with pc := s128.pc + (148 : Addr)} : CPU) else cpuAdvance s128 4) = _
        simp only [decide_eq_false (show ¬s128.reg 6 = s128.reg 0 by rw [show s128.reg 0 = (0 : Addr) from rfl];exact by rw [v124];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.field ▸ SaturatingSub.u64At_lt m _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s128.pc + 4#64 = e.base + addr 132 := advanceAt h128.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u132,s132⟩,⟨h132,
        ((k128 12).trans ((k124 12 (by decide)).trans ((k20 12).trans ((k16 12 (by decide)).trans arg2)))),
        ((k128 5).trans ((k124 5 (by decide)).trans ((k20 5).trans ((k16 5 (by decide)).trans arg4)))),
        ((k128 10).trans ((k124 10 (by decide)).trans ((k20 10).trans ((k16 10 (by decide)).trans arg0)))),
        ((k128 13).trans ((k124 13 (by decide)).trans ((k20 13).trans ((k16 13 (by decide)).trans arg3)))),
        ((k128 6).trans v124),
        ((m128.trans (m124.trans (m20.trans m16)))).trans mem⟩,
      (p16.join (p20.join (p124.join p128)))⟩

theorem blockBeginScan (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos}, Cursor m a h [] → a.field ≠ 0 → (backend e m a).choose h pos s →
    ∃ t, (backend e m a).scan pos 0 a.count t ∧ (backend e m a).segment s t
      (source a h .riscv64 ++ if a.other = 0 then [] else balances a h .riscv64) := by
  intro s h pos cur ne hs
  let s132 := s.cpu
  let u132 := s.sail
  obtain ⟨h132,arg0,arg1,arg2,arg3,arg4,mem⟩ := hs
  have := he.stateAligned
  have := he.source.fit
  have := he.source.aligned
  have := he.source.otherFit
  have := he.source.otherAligned
  have ptr := he.stateWord (p:=a.state+a.field) (by omega) (by omega) (by omega)
  have len := he.stateWord (p:=a.state+a.field+8) (by omega) (by omega) (by omega)
  have funds := he.stateWord (p:=a.state+a.other) (by omega) (by omega) (by omega)
  obtain ⟨u136,s136,h136,p132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide) (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode132 _ _ h132.ready.board)
    (lantern_store_size.retireAdd _ _ h132.ready.agree h132.ready.board _ _ _) rfl 6 (by decide) (addr (a.state+a.field)) (by change cpuPut (cpuAdvance s132 4) 6 (s132.reg 10 + s132.reg 6) = _;rw [arg2,arg4,addrPlus] <;> rfl) rfl
  obtain ⟨u140,s140,h140,p136,v136,k136,m136⟩ := loadInput ha he h136 (by decide) (by decide) 28 6 8 (by decide) (tailWide (by decide) (by decide)) (decode136 _ _ h136.ready.board)
    (len) (by rw [v132];exact addrPlus _ 8) (a.count) (he.source.length ne)
  obtain ⟨u144,s144,h144,p140,v140,k140,m140⟩ := loadInput ha he h140 (by decide) (by decide) 29 6 0 (by decide) (tailWide (by decide) (by decide)) (decode140 _ _ h140.ready.board)
    (ptr) (by rw [((k136 6 (by decide)).trans v132)];exact BitVec.add_zero _) (a.offset) (he.source.pointer ne)
  obtain ⟨u148,s148,h148,p144,v144,k144,m144⟩ := writeReg h144 (by decide) (by decide) (alu 29 10 29 .ADD) (tailWide (by decide) (by decide)) (decode144 _ _ h144.ready.board)
    (lantern_store_size.retireAdd _ _ h144.ready.agree h144.ready.board _ _ _) rfl 29 (by decide) (addr (a.state+a.offset)) (by change cpuPut (cpuAdvance s144 4) 29 (s144.reg 10 + s144.reg 29) = _;rw [((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans arg2))),v140,addrPlus] <;> rfl) rfl
  obtain ⟨u152,s152,h152,p148,v148,k148,m148⟩ := loadInput ha he h148 (by decide) (by decide) 6 13 16 (by decide) (tailWide (by decide) (by decide)) (decode148 _ _ h148.ready.board)
    (cur.endWord (i:=16) he (by decide) (by decide)) (by rw [((k144 13 (by decide)).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans arg3))))];exact addrPlus _ 16) (a.other) cur.trailer.other
  by_cases hz : a.other = 0
  · simp only [ite_eq_left hz]
    obtain ⟨u236,s236,h236,p152,k152,m152⟩ := jumpStep h152 (by decide) (by decide) (br 6 0 84 .BEQ) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 6 0 (84) (by decide) (h152.ready.even (by decide) (by decide))) 236 rfl (by
        change (if decide (s152.reg 6 = s152.reg 0) then ({s152 with pc := s152.pc + (84 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [decide_eq_true (show s152.reg 6 = s152.reg 0 by rw [show s152.reg 0 = (0 : Addr) from rfl];exact by rw [v148,hz];rfl),ite_true,ite_false,Bool.false_eq_true]
        rw [h152.ready.pc,BitVec.add_assoc];rfl) rfl
    exact ⟨⟨u236,s236⟩,⟨by rw [ite_eq_left hz];exact h236,
        ((k152 12).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans arg0)))))),
        ((k152 5).trans ((k148 5 (by decide)).trans ((k144 5 (by decide)).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans arg1)))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((k152 29).trans ((k148 29 (by decide)).trans v144))),
        ((k152 28).trans ((k148 28 (by decide)).trans ((k144 28 (by decide)).trans ((k140 28 (by decide)).trans v136)))),
        (fun ne => False.elim (ne hz)),
        (fun ne => False.elim (ne hz)),
        ((m152.trans (m148.trans (m144.trans (m140.trans (m136.trans m132)))))).trans mem⟩,
      (p132.join (p136.join (p140.join (p144.join (p148.join p152)))))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨u156,s156,h156,p152,k152,m152⟩ := jumpStep h152 (by decide) (by decide) (br 6 0 84 .BEQ) (tailWide (by decide) (by decide)) (decode152 _ _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 6 0 (84) (by decide) (h152.ready.even (by decide) (by decide))) 156 rfl (by
        change (if decide (s152.reg 6 = s152.reg 0) then ({s152 with pc := s152.pc + (84 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [decide_eq_false (show ¬s152.reg 6 = s152.reg 0 by rw [show s152.reg 0 = (0 : Addr) from rfl];exact by rw [v148];exact notZero (Nat.pos_of_ne_zero hz) (cur.trailer.other ▸ SaturatingSub.u64At_lt m _)),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s152.pc + 4#64 = e.base + addr 156 := advanceAt h152.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u160,s160,h160,p156,v156,k156,m156⟩ := writeReg h156 (by decide) (by decide) (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode156 _ _ h156.ready.board)
      (lantern_store_size.retireAdd _ _ h156.ready.agree h156.ready.board _ _ _) rfl 6 (by decide) (addr (a.state+a.other)) (by change cpuPut (cpuAdvance s156 4) 6 (s156.reg 10 + s156.reg 6) = _;rw [((k152 10).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans arg2)))))),((k152 6).trans v148),addrPlus] <;> rfl) rfl
    obtain ⟨u164,s164,h164,p160,v160,k160,m160⟩ := loadInput ha he h160 (by decide) (by decide) 6 6 0 (by decide) (tailWide (by decide) (by decide)) (decode160 _ _ h160.ready.board)
      (funds) (by rw [v156];exact BitVec.add_zero _) (a.balances) (he.source.funds hz)
    obtain ⟨u168,s168,h168,p164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide) (alu 6 10 6 .ADD) (tailWide (by decide) (by decide)) (decode164 _ _ h164.ready.board)
      (lantern_store_size.retireAdd _ _ h164.ready.agree h164.ready.board _ _ _) rfl 6 (by decide) (addr (a.state+a.balances)) (by change cpuPut (cpuAdvance s164 4) 6 (s164.reg 10 + s164.reg 6) = _;rw [((k160 10 (by decide)).trans ((k156 10 (by decide)).trans ((k152 10).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans arg2)))))))),v160,addrPlus] <;> rfl) rfl
    obtain ⟨u172,s172,h172,p168,v168,k168,m168⟩ := loadInput ha he h168 (by decide) (by decide) 16 13 24 (by decide) (tailWide (by decide) (by decide)) (decode168 _ _ h168.ready.board)
      (cur.endWord (i:=24) he (by decide) (by decide)) (by rw [((k164 13 (by decide)).trans ((k160 13 (by decide)).trans ((k156 13 (by decide)).trans ((k152 13).trans ((k148 13 (by decide)).trans ((k144 13 (by decide)).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans arg3)))))))))];exact addrPlus _ 24) (a.threshold) cur.trailer.threshold
    exact ⟨⟨u172,s172⟩,⟨by rw [ite_eq_right hz];exact h172,
        ((k168 12 (by decide)).trans ((k164 12 (by decide)).trans ((k160 12 (by decide)).trans ((k156 12 (by decide)).trans ((k152 12).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans arg0)))))))))),
        ((k168 5 (by decide)).trans ((k164 5 (by decide)).trans ((k160 5 (by decide)).trans ((k156 5 (by decide)).trans ((k152 5).trans ((k148 5 (by decide)).trans ((k144 5 (by decide)).trans ((k140 5 (by decide)).trans ((k136 5 (by decide)).trans ((k132 5 (by decide)).trans arg1)))))))))),
        (by rw [Args.item,Nat.zero_mul,Nat.add_zero];exact ((k168 29 (by decide)).trans ((k164 29 (by decide)).trans ((k160 29 (by decide)).trans ((k156 29 (by decide)).trans ((k152 29).trans ((k148 29 (by decide)).trans v144))))))),
        ((k168 28 (by decide)).trans ((k164 28 (by decide)).trans ((k160 28 (by decide)).trans ((k156 28 (by decide)).trans ((k152 28).trans ((k148 28 (by decide)).trans ((k144 28 (by decide)).trans ((k140 28 (by decide)).trans v136)))))))),
        (fun _ => ((k168 6 (by decide)).trans v164)),
        (fun _ => v168),
        ((m168.trans (m164.trans (m160.trans (m156.trans (m152.trans (m148.trans (m144.trans (m140.trans (m136.trans m132)))))))))).trans mem⟩,
      (p132.join (p136.join (p140.join (p144.join (p148.join (p152.join (p156.join (p160.join (p164.join p168)))))))))⟩

end Lantern.Proofs.RISCV64.UpgradeSize
