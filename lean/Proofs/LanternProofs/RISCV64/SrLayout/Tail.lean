import LanternProofs.RISCV64.SrLayout.Level

noncomputable section
namespace Lantern.Proofs.RISCV64.SrLayout

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SrLayout
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Row} {rs : List Row}

theorem blockSkip (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees = 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (selectOut .riscv64) := by
  intro s h pos z rs cur nz hs
  let s168 := s.cpu
  let u168 := s.sail
  obtain ⟨h168,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  have zero : addr (a.dest h) = 0 := by rw [Args.dest,ite_eq_left nz];rfl
  have dest168 : s168.pc + (56 : Addr) = e.base + addr 224 := by rw [h168.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u224,s224,h224,w168,k168,m168⟩ := jumpStep h168 (by decide) (by decide)
    (br 13 0 (56) .BEQ) (by decide) (decode168 _ h168.ready.board)
    (ProduceInSlashing.retireBeq _ _ h168.ready.agree h168.ready.board 13 0 (56) (by decide) (h168.ready.even (by decide) (by decide))) 224 rfl (by
      change (if decide (s168.reg 13 = s168.reg 0) then ({s168 with pc := s168.pc + (56 : Addr)} : CPU) else cpuAdvance s168 4) = _
      rw [r3]; simp only [show s168.reg 0 = (0 : Addr) from rfl,decide_eq_true zero,ite_true,ite_false,Bool.false_eq_true]
      rw [dest168]) rfl
  exact ⟨⟨u224,s224⟩,⟨h224,
    ((k168 10).trans r0),
    ((k168 11).trans r1),
    ((k168 12).trans r2),
    (k168 13).trans (r3.trans (by rw [Args.dest,Args.dest,ite_eq_left nz,ite_eq_left nz])),
    ((k168 5).trans r4),
    ((k168 6).trans r5),
    ((k168 7).trans r6)⟩,
    m168,
    w168⟩

theorem blockHeader (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees ≠ 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).bits h pos z 0 (levels (z.cap a.count)).2 t ∧
      Fill a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+h) (z.fields a.count pos) ∧
      (backend e m a).segment s t (selectOut .riscv64 ++ writeRow a h .riscv64) := by
  intro s h pos z rs cur nz hs
  let s168 := s.cpu
  let u168 := s.sail
  obtain ⟨h168,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  have small := (needBounds a).2
  obtain ⟨_,p1,p2,p3⟩ := cur.bitsBounds
  have hcap := cur.good.cap a.count
  have hw := cur.good.2.2.1
  have hc : z.copies a.count pos < 2^64 := by
    unfold Row.copies Row.afterBits;split <;> omega
  obtain ⟨u172,s172,h172,w168,k168,m168⟩ := jumpStep h168 (by decide) (by decide)
    (br 13 0 (56) .BEQ) (by decide) (decode168 _ h168.ready.board)
    (ProduceInSlashing.retireBeq _ _ h168.ready.agree h168.ready.board 13 0 (56) (by decide) (h168.ready.even (by decide) (by decide))) 172 rfl (by
      change (if decide (s168.reg 13 = s168.reg 0) then ({s168 with pc := s168.pc + (56 : Addr)} : CPU) else cpuAdvance s168 4) = _
      rw [r3]; simp only [show s168.reg 0 = (0 : Addr) from rfl,decide_eq_false (cur.destNe he nz),ite_true,ite_false,Bool.false_eq_true]
      have nxt : s168.pc + 4#64 = e.base + addr 172 := advanceAt h168.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u176,s176,h176,w172,k172,put172⟩ := storeData ha h172
    (by decide) (by decide) 28 13 0 (by decide) (decode172 _ h172.ready.board)
    (cur.headerWord (i:=0) he nz (by decide) (by decide)) (by rw [((k168 13).trans r3)];exact destCell h nz 0) (z.cap a.count) (by omega) (((k168 28).trans r7))
  obtain ⟨u180,s180,h180,w176,k176,put176⟩ := storeData ha h176
    (by decide) (by decide) 0 13 8 (by decide) (decode176 _ h176.ready.board)
    (cur.headerWord (i:=8) he nz (by decide) (by decide)) (by rw [((k172 13).trans ((k168 13).trans r3))];exact destCell h nz 8) 0 (by omega) (rfl)
  obtain ⟨u184,s184,h184,w180,k180,put180⟩ := storeData ha h180
    (by decide) (by decide) 30 13 16 (by decide) (decode180 _ h180.ready.board)
    (cur.headerWord (i:=16) he nz (by decide) (by decide)) (by rw [((k176 13).trans ((k172 13).trans ((k168 13).trans r3)))];exact destCell h nz 16) pos (by omega) (((k176 30).trans ((k172 30).trans ((k168 30).trans r9))))
  obtain ⟨u188,s188,h188,w184,k184,put184⟩ := storeData ha h184
    (by decide) (by decide) 31 13 24 (by decide) (decode184 _ h184.ready.board)
    (cur.headerWord (i:=24) he nz (by decide) (by decide)) (by rw [((k180 13).trans ((k176 13).trans ((k172 13).trans ((k168 13).trans r3))))];exact destCell h nz 24) (z.dirty a.count pos) (by omega) (((k180 31).trans ((k176 31).trans ((k172 31).trans ((k168 31).trans r10)))))
  obtain ⟨u192,s192,h192,w188,k188,put188⟩ := storeData ha h188
    (by decide) (by decide) 15 13 32 (by decide) (decode188 _ h188.ready.board)
    (cur.headerWord (i:=32) he nz (by decide) (by decide)) (by rw [((k184 13).trans ((k180 13).trans ((k176 13).trans ((k172 13).trans ((k168 13).trans r3)))))];exact destCell h nz 32) (z.copies a.count pos) (by omega) (((k184 15).trans ((k180 15).trans ((k176 15).trans ((k172 15).trans ((k168 15).trans r12))))))
  obtain ⟨u196,s196,h196,w192,k192,put192⟩ := storeData ha h192
    (by decide) (by decide) 29 13 40 (by decide) (decode192 _ h192.ready.board)
    (cur.headerWord (i:=40) he nz (by decide) (by decide)) (by rw [((k188 13).trans ((k184 13).trans ((k180 13).trans ((k176 13).trans ((k172 13).trans ((k168 13).trans r3))))))];exact destCell h nz 40) z.width (by omega) (((k188 29).trans ((k184 29).trans ((k180 29).trans ((k176 29).trans ((k172 29).trans ((k168 29).trans r8)))))))
  obtain ⟨u200,s200,h200,w196,v196,k196,m196⟩ := writeReg h196 (by decide) (by decide)
    (addi 13 13 48) (by decide) (decode196 _ h196.ready.board)
    (lantern_store_size.retireAddi _ _ h196.ready.agree h196.ready.board 13 13 (48)) rfl 13 (by decide) (addr (a.dest (h+48))) (by
        change cpuPut (cpuAdvance s196 4) 13 (s196.reg 13 + addr 48) = _
        rw [((k192 13).trans ((k188 13).trans ((k184 13).trans ((k180 13).trans ((k176 13).trans ((k172 13).trans ((k168 13).trans r3))))))),destCell h nz,Args.dest,ite_eq_right nz,Nat.add_assoc] <;> rfl) rfl
  obtain ⟨u204,s204,h204,w200,v200,k200,m200⟩ := writeReg h200 (by decide) (by decide)
    (alu 15 7 31 .ADD) (by decide) (decode200 _ h200.ready.board)
    (lantern_store_size.retireAdd _ _ h200.ready.agree h200.ready.board 15 7 31) rfl 15 (by decide) (addr (a.base+z.dirty a.count pos+8*0)) (by
        change cpuPut (cpuAdvance s200 4) 15 (s200.reg 7 + s200.reg 31) = _
        rw [((k196 7 (by decide)).trans ((k192 7).trans ((k188 7).trans ((k184 7).trans ((k180 7).trans ((k176 7).trans ((k172 7).trans ((k168 7).trans r6)))))))),((k196 31 (by decide)).trans ((k192 31).trans ((k188 31).trans ((k184 31).trans ((k180 31).trans ((k176 31).trans ((k172 31).trans ((k168 31).trans r10)))))))),he.baseWord nz,addrPlus,Nat.mul_zero,Nat.add_zero] <;> rfl) rfl
  have filled : Fill a s168.mem s204.mem (a.base+h) (z.fields a.count pos) := by
    rw [m200,m196,← m168]
    exact put172.cons (put176.cons (put180.cons (put184.cons (put188.cons (put192.cons (Fill.nil ..))))))
  exact ⟨⟨u204,s204⟩,⟨h204,
    ((k200 10 (by decide)).trans ((k196 10 (by decide)).trans ((k192 10).trans ((k188 10).trans ((k184 10).trans ((k180 10).trans ((k176 10).trans ((k172 10).trans ((k168 10).trans r0))))))))),
    ((k200 11 (by decide)).trans ((k196 11 (by decide)).trans ((k192 11).trans ((k188 11).trans ((k184 11).trans ((k180 11).trans ((k176 11).trans ((k172 11).trans ((k168 11).trans r1))))))))),
    ((k200 12 (by decide)).trans ((k196 12 (by decide)).trans ((k192 12).trans ((k188 12).trans ((k184 12).trans ((k180 12).trans ((k176 12).trans ((k172 12).trans ((k168 12).trans r2))))))))),
    ((k200 13 (by decide)).trans v196),
    ((k200 5 (by decide)).trans ((k196 5 (by decide)).trans ((k192 5).trans ((k188 5).trans ((k184 5).trans ((k180 5).trans ((k176 5).trans ((k172 5).trans ((k168 5).trans r4))))))))),
    ((k200 6 (by decide)).trans ((k196 6 (by decide)).trans ((k192 6).trans ((k188 6).trans ((k184 6).trans ((k180 6).trans ((k176 6).trans ((k172 6).trans ((k168 6).trans r5))))))))),
    ((k200 7 (by decide)).trans ((k196 7 (by decide)).trans ((k192 7).trans ((k188 7).trans ((k184 7).trans ((k180 7).trans ((k176 7).trans ((k172 7).trans ((k168 7).trans r6))))))))),
    ((k200 14 (by decide)).trans ((k196 14 (by decide)).trans ((k192 14).trans ((k188 14).trans ((k184 14).trans ((k180 14).trans ((k176 14).trans ((k172 14).trans ((k168 14).trans r11))))))))),
    v200⟩,
    filled,
    ((w168).join ((w172).join ((w176).join ((w180).join ((w184).join ((w188).join ((w192).join ((w196).join w200))))))))⟩

theorem blockCleared (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs i}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i 0 s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (clearTest .riscv64) := by
  intro s h pos z rs i cur nz eq hs
  let s204 := s.cpu
  let u204 := s.sail
  obtain ⟨h204,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  have dest204 : s204.pc + (20 : Addr) = e.base + addr 224 := by rw [h204.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u224,s224,h224,w204,k204,m204⟩ := jumpStep h204 (by decide) (by decide)
    (br 14 0 (20) .BEQ) (by decide) (decode204 _ h204.ready.board)
    (ProduceInSlashing.retireBeq _ _ h204.ready.agree h204.ready.board 14 0 (20) (by decide) (h204.ready.even (by decide) (by decide))) 224 rfl (by
      change (if decide (s204.reg 14 = s204.reg 0) then ({s204 with pc := s204.pc + (20 : Addr)} : CPU) else cpuAdvance s204 4) = _
      rw [r11]; simp only [show s204.reg 0 = (0 : Addr) from rfl,decide_eq_true (show addr 0 = 0 from rfl),ite_true,ite_false,Bool.false_eq_true]
      rw [dest204]) rfl
  exact ⟨⟨u224,s224⟩,⟨h224,
    ((k204 10).trans r0),
    ((k204 11).trans r1),
    ((k204 12).trans r2),
    ((k204 13).trans r3),
    ((k204 5).trans r4),
    ((k204 6).trans r5),
    ((k204 7).trans r6)⟩,
    m204,
    w204⟩

theorem blockClear (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs i n}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i+(n+1) = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i (n+1) s →
    ∃ t, (backend e m a).bits h pos z (i+1) n t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+z.dirty a.count pos+8 * i) 0 ∧
      (backend e m a).segment s t (clearTest .riscv64 ++ clearWord (a.base+z.dirty a.count pos+8 * i) .riscv64) := by
  intro s h pos z rs i n cur nz eq hs
  let s204 := s.cpu
  let u204 := s.sail
  obtain ⟨h204,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  have b := levelBounds (z.cap a.count)
  have c := cur.good.cap a.count
  have ne : addr (n+1) ≠ 0 := notZero (by omega) (by omega)
  obtain ⟨u208,s208,h208,w204,k204,m204⟩ := jumpStep h204 (by decide) (by decide)
    (br 14 0 (20) .BEQ) (by decide) (decode204 _ h204.ready.board)
    (ProduceInSlashing.retireBeq _ _ h204.ready.agree h204.ready.board 14 0 (20) (by decide) (h204.ready.even (by decide) (by decide))) 208 rfl (by
      change (if decide (s204.reg 14 = s204.reg 0) then ({s204 with pc := s204.pc + (20 : Addr)} : CPU) else cpuAdvance s204 4) = _
      rw [r11]; simp only [show s204.reg 0 = (0 : Addr) from rfl,decide_eq_false ne,ite_true,ite_false,Bool.false_eq_true]
      have nxt : s204.pc + 4#64 = e.base + addr 208 := advanceAt h204.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u212,s212,h212,w208,k208,put208⟩ := storeData ha h208
    (by decide) (by decide) 0 15 0 (by decide) (decode208 _ h208.ready.board)
    (cur.dirtyWord (i:=i) he nz (by omega)) (by rw [((k204 15).trans r12)];exact BitVec.add_zero _) 0 (by decide) (rfl)
  obtain ⟨u216,s216,h216,w212,v212,k212,m212⟩ := writeReg h212 (by decide) (by decide)
    (addi 15 15 8) (by decide) (decode212 _ h212.ready.board)
    (lantern_store_size.retireAddi _ _ h212.ready.agree h212.ready.board 15 15 (8)) rfl 15 (by decide) (addr (a.base+z.dirty a.count pos+8*(i+1))) (by
        change cpuPut (cpuAdvance s212 4) 15 (s212.reg 15 + addr 8) = _
        rw [((k208 15).trans ((k204 15).trans r12)),addrPlus,show a.base+z.dirty a.count pos+8 * i+8 = a.base+z.dirty a.count pos+8*(i+1) by omega] <;> rfl) rfl
  obtain ⟨u220,s220,h220,w216,v216,k216,m216⟩ := writeReg h216 (by decide) (by decide)
    (addi 14 14 (-1)) (by decide) (decode216 _ h216.ready.board)
    (lantern_store_size.retireAddi _ _ h216.ready.agree h216.ready.board 14 14 (-1)) rfl 14 (by decide) (addr n) (by
        change cpuPut (cpuAdvance s216 4) 14 (s216.reg 14 + (-1 : Addr)) = _
        rw [((k212 14 (by decide)).trans ((k208 14).trans ((k204 14).trans r11))),addr,BitVec.ofNat_add,show BitVec.ofNat 64 1 = 1 from rfl,BitVec.add_assoc,show (1 : Addr) + -1 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
  have dest220 : s220.pc + (-16 : Addr) = e.base + addr 204 := by rw [h220.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u204,s204,h204,w220,k220,m220⟩ := jumpStep h220 (by decide) (by decide)
    (jump (-16)) (by decide) (decode220 _ h220.ready.board)
    (ProduceInSlashing.retireJump _ _ h220.ready.agree h220.ready.board (-16) (by decide) (h220.ready.even (by decide) (by decide))) 204 rfl (by
      change ({s220 with pc := s220.pc + (-16 : Addr)} : CPU) = _; rw [dest220]) rfl
  have cleared : Put a s.cpu.mem s204.mem (a.base+z.dirty a.count pos+8 * i) 0 := by rw [m220,m216,m212,← m204];exact put208
  exact ⟨⟨u204,s204⟩,⟨h204,
    ((k220 10).trans ((k216 10 (by decide)).trans ((k212 10 (by decide)).trans ((k208 10).trans ((k204 10).trans r0))))),
    ((k220 11).trans ((k216 11 (by decide)).trans ((k212 11 (by decide)).trans ((k208 11).trans ((k204 11).trans r1))))),
    ((k220 12).trans ((k216 12 (by decide)).trans ((k212 12 (by decide)).trans ((k208 12).trans ((k204 12).trans r2))))),
    ((k220 13).trans ((k216 13 (by decide)).trans ((k212 13 (by decide)).trans ((k208 13).trans ((k204 13).trans r3))))),
    ((k220 5).trans ((k216 5 (by decide)).trans ((k212 5 (by decide)).trans ((k208 5).trans ((k204 5).trans r4))))),
    ((k220 6).trans ((k216 6 (by decide)).trans ((k212 6 (by decide)).trans ((k208 6).trans ((k204 6).trans r5))))),
    ((k220 7).trans ((k216 7 (by decide)).trans ((k212 7 (by decide)).trans ((k208 7).trans ((k204 7).trans r6))))),
    ((k220 14).trans v216),
    ((k220 15).trans ((k216 15 (by decide)).trans v212))⟩,
    cleared,
    ((w204).join ((w208).join ((w212).join ((w216).join w220))))⟩

theorem blockTurn (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).turnAt h (z.next a.count pos) s →
    ∃ t, (backend e m a).atRows (h+48) (z.next a.count pos) rs t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (turn .riscv64) := by
  intro s h pos z rs cur hs
  let s224 := s.cpu
  let u224 := s.sail
  obtain ⟨h224,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨u228,s228,h228,w224,v224,k224,m224⟩ := writeReg h224 (by decide) (by decide)
    (addi 11 11 48) (by decide) (decode224 _ h224.ready.board)
    (lantern_store_size.retireAddi _ _ h224.ready.agree h224.ready.board 11 11 (48)) rfl 11 (by decide) (addr (a.table+h+48)) (by
        change cpuPut (cpuAdvance s224 4) 11 (s224.reg 11 + addr 48) = _
        rw [r1,addrPlus] <;> rfl) rfl
  unfold Backend.atRows
  by_cases hz : rs = []
  · simp only [ite_eq_left hz]
    have need : z.next a.count pos = a.need := by have t := cur.next.endEq;rw [hz,finish] at t;exact t
    obtain ⟨u232,s232,h232,w228,k228,m228⟩ := jumpStep h228 (by decide) (by decide)
      (br 11 6 (-208) .BNE) (by decide) (decode228 _ h228.ready.board)
      (lantern_store_size.retireBne _ _ h228.ready.agree h228.ready.board 11 6 (-208) (by decide) (h228.ready.even (by decide) (by decide))) 232 rfl (by
        change (if decide (s228.reg 11 ≠ s228.reg 6) then ({s228 with pc := s228.pc + (-208 : Addr)} : CPU) else cpuAdvance s228 4) = _
        simp only [v224,((k224 6 (by decide)).trans r5),cur.last.mpr hz,ne_eq,not_true_eq_false,decide_false,ite_false,Bool.false_eq_true]
        have nxt : s228.pc + 4#64 = e.base + addr 232 := advanceAt h228.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    exact ⟨⟨u232,s232⟩,⟨h232,
      ((k228 12).trans ((k224 12 (by decide)).trans r2)),
      (((k228 5).trans ((k224 5 (by decide)).trans r4))).trans (congrArg addr need)⟩,
      ((m228).trans m224),
      ((w224).join w228)⟩
  · simp only [ite_eq_right hz]
    have dest228 : s228.pc + (-208 : Addr) = e.base + addr 20 := by rw [h228.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u20,s20,h20,w228,k228,m228⟩ := jumpStep h228 (by decide) (by decide)
      (br 11 6 (-208) .BNE) (by decide) (decode228 _ h228.ready.board)
      (lantern_store_size.retireBne _ _ h228.ready.agree h228.ready.board 11 6 (-208) (by decide) (h228.ready.even (by decide) (by decide))) 20 rfl (by
        change (if decide (s228.reg 11 ≠ s228.reg 6) then ({s228 with pc := s228.pc + (-208 : Addr)} : CPU) else cpuAdvance s228 4) = _
        simp only [v224,((k224 6 (by decide)).trans r5),decide_eq_true (mt cur.last.mp hz),ite_true]
        rw [dest228]) rfl
    exact ⟨⟨u20,s20⟩,⟨h20,
      ((k228 10).trans ((k224 10 (by decide)).trans r0)),
      (((k228 11).trans v224)).trans (congrArg addr (Nat.add_assoc ..)),
      ((k228 12).trans ((k224 12 (by decide)).trans r2)),
      ((k228 13).trans ((k224 13 (by decide)).trans r3)),
      ((k228 5).trans ((k224 5 (by decide)).trans r4)),
      ((k228 6).trans ((k224 6 (by decide)).trans r5)),
      ((k228 7).trans ((k224 7 (by decide)).trans r6))⟩,
      ((m228).trans m224),
      ((w224).join w228)⟩

theorem blockFinal (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).reportAt s →
    ∃ t, (backend e m a).done t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) a.size a.need ∧ (backend e m a).segment s t (report a .riscv64) := by
  intro s hs
  let s232 := s.cpu
  let u232 := s.sail
  obtain ⟨h232,r2,r4⟩ := hs
  obtain ⟨u236,s236,h236,w232,k232,put232⟩ := storeData ha h232
    (by decide) (by decide) 5 12 0 (by decide) (decode232 _ h232.ready.board)
    (he.sizeWord) (by rw [r2];exact BitVec.add_zero _) a.need (Nat.lt_trans (needBounds a).2 (by decide)) (r4)
  exact ⟨⟨u236,s236⟩,h236,
    put232,
    w232⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .riscv64 (backend e m a) :=
  ⟨blockInit ha he,
    blockPrepare ha he,
    blockMore ha he,
    blockLast ha he,
    blockPosition ha he,
    blockSkip ha he,
    blockHeader ha he,
    blockClear ha he,
    blockCleared ha he,
    blockTurn ha he,
    blockFinal ha he⟩

end Lantern.Proofs.RISCV64.SrLayout
