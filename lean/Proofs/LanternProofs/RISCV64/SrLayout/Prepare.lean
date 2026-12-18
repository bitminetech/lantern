import LanternProofs.RISCV64.SrLayout.Start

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

variable {e : Env} {s t r : Final} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Row} {rs : List Row}

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]


def roundedAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (z : Row) (s : Final) :=
    Live e m a 44 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 28 = addr (z.leaves a.count)

def lessAt (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (z : Row) (s : Final) :=
    Live e m a 64 s.sail s.cpu ∧
    s.cpu.reg 10 = addr a.count ∧
    s.cpu.reg 11 = addr (a.table+h) ∧
    s.cpu.reg 12 = addr a.size ∧
    s.cpu.reg 13 = addr (a.dest h) ∧
    s.cpu.reg 5 = addr pos ∧
    s.cpu.reg 6 = addr (a.table+header a.rows) ∧
    s.cpu.reg 7 = addr a.trees - 24 ∧
    s.cpu.reg 28 = addr (z.leaves a.count-z.prior)

theorem loadLeaves (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : (backend e m a).row h pos s) :
    ∃ t, roundedAt e m a h pos z t ∧ t.cpu.mem = s.cpu.mem ∧
      Prefix e s t (Lantern.Reference.SrLayout.fetch a h .riscv64 ++ if z.fixed = 0 then rounding a h .riscv64 else []) := by
  let s20 := s.cpu
  let u20 := s.sail
  obtain ⟨h20,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨u24,s24,h24,w20,v20,k20,m20⟩ := loadInput ha he h20
    (by decide) (by decide) 28 11 16 (by decide) (by decide) (decode20 _ h20.ready.board)
    (cur.tableWord (i:=16) he (by decide) (by decide)) (by rw [r1];exact (addrPlus _ 16)) z.fixed cur.head.2.2.1
  by_cases hz : z.fixed = 0
  · rw [ite_eq_left hz]
    have z0 : addr z.fixed = 0 := by rw [hz];rfl
    obtain ⟨u28,s28,h28,w24,k24,m24⟩ := jumpStep h24 (by decide) (by decide)
      (br 28 0 (20) .BNE) (by decide) (decode24 _ h24.ready.board)
      (lantern_store_size.retireBne _ _ h24.ready.agree h24.ready.board 28 0 (20) (by decide) (h24.ready.even (by decide) (by decide))) 28 rfl (by
        change (if decide (s24.reg 28 ≠ s24.reg 0) then ({s24 with pc := s24.pc + (20 : Addr)} : CPU) else cpuAdvance s24 4) = _
        simp only [v20,show s24.reg 0 = (0 : Addr) from rfl,decide_eq_false (fun f : addr z.fixed ≠ 0 => f z0),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s24.pc + 4#64 = e.base + addr 28 := advanceAt h24.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u32,s32,h32,w28,v28,k28,m28⟩ := loadInput ha he h28
      (by decide) (by decide) 29 11 0 (by decide) (by decide) (decode28 _ h28.ready.board)
      (cur.tableWord (i:=0) he (by decide) (by decide)) (by rw [((k24 11).trans ((k20 11 (by decide)).trans r1))];exact (addrPlus _ 0)) z.bias cur.head.1
    obtain ⟨u36,s36,h36,w32,v32,k32,m32⟩ := writeReg h32 (by decide) (by decide)
      (alu 28 10 29 .ADD) (by decide) (decode32 _ h32.ready.board)
      (lantern_store_size.retireAdd _ _ h32.ready.agree h32.ready.board 28 10 29) rfl 28 (by decide) (addr a.count + addr z.bias) (by
          change cpuPut (cpuAdvance s32 4) 28 (s32.reg 10 + s32.reg 29) = _
          rw [((k28 10 (by decide)).trans ((k24 10).trans ((k20 10 (by decide)).trans r0))),v28] <;> rfl) rfl
    obtain ⟨u40,s40,h40,w36,v36,k36,m36⟩ := loadInput ha he h36
      (by decide) (by decide) 29 11 8 (by decide) (by decide) (decode36 _ h36.ready.board)
      (cur.tableWord (i:=8) he (by decide) (by decide)) (by rw [((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11).trans ((k20 11 (by decide)).trans r1))))];exact (addrPlus _ 8)) z.shift cur.head.2.1
    have shift := cur.good.1
    have shiftVal : (addr z.shift).toNat % 64 = z.shift := by rw [addrNat (by omega),Nat.mod_eq_of_lt (by omega)]
    obtain ⟨u44,s44,h44,w40,v40,k40,m40⟩ := writeReg h40 (by decide) (by decide)
      (alu 28 28 29 .SRL) (by decide) (decode40 _ h40.ready.board)
      (lantern_validator_room.retireRight _ _ h40.ready.agree h40.ready.board 28 28 29) rfl 28 (by decide) (addr (z.leaves a.count)) (by
          change cpuPut (cpuAdvance s40 4) 28 (s40.reg 28 >>> ((s40.reg 29).toNat % 64)) = _
          rw [((k36 28 (by decide)).trans v32),v36,shiftVal,rounded cur.good he hz] <;> rfl) rfl
    exact ⟨⟨u44,s44⟩,⟨h44,
      ((k40 10 (by decide)).trans ((k36 10 (by decide)).trans ((k32 10 (by decide)).trans ((k28 10 (by decide)).trans ((k24 10).trans ((k20 10 (by decide)).trans r0)))))),
      ((k40 11 (by decide)).trans ((k36 11 (by decide)).trans ((k32 11 (by decide)).trans ((k28 11 (by decide)).trans ((k24 11).trans ((k20 11 (by decide)).trans r1)))))),
      ((k40 12 (by decide)).trans ((k36 12 (by decide)).trans ((k32 12 (by decide)).trans ((k28 12 (by decide)).trans ((k24 12).trans ((k20 12 (by decide)).trans r2)))))),
      ((k40 13 (by decide)).trans ((k36 13 (by decide)).trans ((k32 13 (by decide)).trans ((k28 13 (by decide)).trans ((k24 13).trans ((k20 13 (by decide)).trans r3)))))),
      ((k40 5 (by decide)).trans ((k36 5 (by decide)).trans ((k32 5 (by decide)).trans ((k28 5 (by decide)).trans ((k24 5).trans ((k20 5 (by decide)).trans r4)))))),
      ((k40 6 (by decide)).trans ((k36 6 (by decide)).trans ((k32 6 (by decide)).trans ((k28 6 (by decide)).trans ((k24 6).trans ((k20 6 (by decide)).trans r5)))))),
      ((k40 7 (by decide)).trans ((k36 7 (by decide)).trans ((k32 7 (by decide)).trans ((k28 7 (by decide)).trans ((k24 7).trans ((k20 7 (by decide)).trans r6)))))),
      v40⟩,
      ((m40).trans ((m36).trans ((m32).trans ((m28).trans ((m24).trans m20))))),
      ((w20).join ((w24).join ((w28).join ((w32).join ((w36).join w40)))))⟩
  · rw [ite_eq_right hz]
    have hn : addr z.fixed ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.1 (by decide))
    have dest24 : s24.pc + (20 : Addr) = e.base + addr 44 := by rw [h24.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u44,s44,h44,w24,k24,m24⟩ := jumpStep h24 (by decide) (by decide)
      (br 28 0 (20) .BNE) (by decide) (decode24 _ h24.ready.board)
      (lantern_store_size.retireBne _ _ h24.ready.agree h24.ready.board 28 0 (20) (by decide) (h24.ready.even (by decide) (by decide))) 44 rfl (by
        change (if decide (s24.reg 28 ≠ s24.reg 0) then ({s24 with pc := s24.pc + (20 : Addr)} : CPU) else cpuAdvance s24 4) = _
        simp only [v20,show s24.reg 0 = (0 : Addr) from rfl,decide_eq_true hn,ite_true,ite_false,Bool.false_eq_true]
        rw [dest24]) rfl
    exact ⟨⟨u44,s44⟩,⟨h44,
      ((k24 10).trans ((k20 10 (by decide)).trans r0)),
      ((k24 11).trans ((k20 11 (by decide)).trans r1)),
      ((k24 12).trans ((k20 12 (by decide)).trans r2)),
      ((k24 13).trans ((k20 13 (by decide)).trans r3)),
      ((k24 5).trans ((k20 5 (by decide)).trans r4)),
      ((k24 6).trans ((k20 6 (by decide)).trans r5)),
      ((k24 7).trans ((k20 7 (by decide)).trans r6)),
      (((k24 28).trans v20)).trans (fixedLeaves _ hz)⟩,
      ((m24).trans m20),
      ((w20).join w24)⟩

theorem clipStart (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : roundedAt e m a h pos z s) :
    ∃ t, lessAt e m a h pos z t ∧ t.cpu.mem = s.cpu.mem ∧
      Prefix e s t ([(44,.read (a.table+h+32)),(48,.none)] ++ if z.leaves a.count < z.prior then [(52,.none),(56,.none)] else [(60,.none)]) := by
  let s44 := s.cpu
  let u44 := s.sail
  obtain ⟨h44,r0,r1,r2,r3,r4,r5,r6,r7⟩ := hs
  obtain ⟨u48,s48,h48,w44,v44,k44,m44⟩ := loadInput ha he h44
    (by decide) (by decide) 29 11 32 (by decide) (by decide) (decode44 _ h44.ready.board)
    (cur.tableWord (i:=32) he (by decide) (by decide)) (by rw [r1];exact (addrPlus _ 32)) z.prior cur.head.2.2.2.2.1
  have b := cur.good.leaves he.countBound
  have c := cur.good.2.2.2.2.1
  by_cases hz : z.leaves a.count < z.prior
  · rw [ite_eq_left hz]
    obtain ⟨u52,s52,h52,w48,k48,m48⟩ := jumpStep h48 (by decide) (by decide)
      (br 28 29 (12) .BGEU) (by decide) (decode48 _ h48.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h48.ready.agree h48.ready.board 28 29 (12) (by decide) (h48.ready.even (by decide) (by decide))) 52 rfl (by
        change (if decide ((s48.reg 29).toNat ≤ (s48.reg 28).toNat) then ({s48 with pc := s48.pc + (12 : Addr)} : CPU) else cpuAdvance s48 4) = _
        simp only [((k44 28 (by decide)).trans r7),v44,addrNat (show z.prior < 2^64 by omega),addrNat (show z.leaves a.count < 2^64 by omega),decide_eq_false (Nat.not_le.mpr hz),ite_true,ite_false,Bool.false_eq_true]
        have nxt : s48.pc + 4#64 = e.base + addr 52 := advanceAt h48.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u56,s56,h56,w52,v52,k52,m52⟩ := writeReg h52 (by decide) (by decide)
      (addi 28 0 0) (by decide) (decode52 _ h52.ready.board)
      (lantern_store_size.retireAddi _ _ h52.ready.agree h52.ready.board 28 0 (0)) rfl 28 (by decide) (addr 0) (rfl) rfl
    have dest56 : s56.pc + (8 : Addr) = e.base + addr 64 := by rw [h56.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u64,s64,h64,w56,k56,m56⟩ := jumpStep h56 (by decide) (by decide)
      (jump (8)) (by decide) (decode56 _ h56.ready.board)
      (ProduceInSlashing.retireJump _ _ h56.ready.agree h56.ready.board (8) (by decide) (h56.ready.even (by decide) (by decide))) 64 rfl (by
        change ({s56 with pc := s56.pc + (8 : Addr)} : CPU) = _; rw [dest56]) rfl
    exact ⟨⟨u64,s64⟩,⟨h64,
      ((k56 10).trans ((k52 10 (by decide)).trans ((k48 10).trans ((k44 10 (by decide)).trans r0)))),
      ((k56 11).trans ((k52 11 (by decide)).trans ((k48 11).trans ((k44 11 (by decide)).trans r1)))),
      ((k56 12).trans ((k52 12 (by decide)).trans ((k48 12).trans ((k44 12 (by decide)).trans r2)))),
      ((k56 13).trans ((k52 13 (by decide)).trans ((k48 13).trans ((k44 13 (by decide)).trans r3)))),
      ((k56 5).trans ((k52 5 (by decide)).trans ((k48 5).trans ((k44 5 (by decide)).trans r4)))),
      ((k56 6).trans ((k52 6 (by decide)).trans ((k48 6).trans ((k44 6 (by decide)).trans r5)))),
      ((k56 7).trans ((k52 7 (by decide)).trans ((k48 7).trans ((k44 7 (by decide)).trans r6)))),
      (((k56 28).trans v52)).trans (by rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hz)])⟩,
      ((m56).trans ((m52).trans ((m48).trans m44))),
      ((w44).join ((w48).join ((w52).join w56)))⟩
  · rw [ite_eq_right hz]
    have dest48 : s48.pc + (12 : Addr) = e.base + addr 60 := by rw [h48.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u60,s60,h60,w48,k48,m48⟩ := jumpStep h48 (by decide) (by decide)
      (br 28 29 (12) .BGEU) (by decide) (decode48 _ h48.ready.board)
      (ProduceInSlashing.retireBgeu _ _ h48.ready.agree h48.ready.board 28 29 (12) (by decide) (h48.ready.even (by decide) (by decide))) 60 rfl (by
        change (if decide ((s48.reg 29).toNat ≤ (s48.reg 28).toNat) then ({s48 with pc := s48.pc + (12 : Addr)} : CPU) else cpuAdvance s48 4) = _
        simp only [((k44 28 (by decide)).trans r7),v44,addrNat (show z.prior < 2^64 by omega),addrNat (show z.leaves a.count < 2^64 by omega),decide_eq_true (Nat.le_of_not_lt hz),ite_true,ite_false,Bool.false_eq_true]
        rw [dest48]) rfl
    obtain ⟨u64,s64,h64,w60,v60,k60,m60⟩ := writeReg h60 (by decide) (by decide)
      (alu 28 28 29 .SUB) (by decide) (decode60 _ h60.ready.board)
      (lantern_validator_room.retireSub _ _ h60.ready.agree h60.ready.board 28 28 29) rfl 28 (by decide) (addr (z.leaves a.count-z.prior)) (by
          change cpuPut (cpuAdvance s60 4) 28 (s60.reg 28 - s60.reg 29) = _
          rw [((k48 28).trans ((k44 28 (by decide)).trans r7)),((k48 29).trans v44),addrMinus (Nat.le_of_not_lt hz)] <;> rfl) rfl
    exact ⟨⟨u64,s64⟩,⟨h64,
      ((k60 10 (by decide)).trans ((k48 10).trans ((k44 10 (by decide)).trans r0))),
      ((k60 11 (by decide)).trans ((k48 11).trans ((k44 11 (by decide)).trans r1))),
      ((k60 12 (by decide)).trans ((k48 12).trans ((k44 12 (by decide)).trans r2))),
      ((k60 13 (by decide)).trans ((k48 13).trans ((k44 13 (by decide)).trans r3))),
      ((k60 5 (by decide)).trans ((k48 5).trans ((k44 5 (by decide)).trans r4))),
      ((k60 6 (by decide)).trans ((k48 6).trans ((k44 6 (by decide)).trans r5))),
      ((k60 7 (by decide)).trans ((k48 7).trans ((k44 7 (by decide)).trans r6))),
      v60⟩,
      ((m60).trans ((m48).trans m44)),
      ((w44).join ((w48).join w60))⟩

theorem clipFinish (ha : admitted e m a) (he : Entry m a)
    (cur : Cursor m a h pos (z::rs)) (hs : lessAt e m a h pos z s) :
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ t.cpu.mem = s.cpu.mem ∧
      Prefix e s t ([(64,.read (a.table+h+40)),(68,.none)] ++ (if z.leaves a.count-z.prior < z.limit then [] else [(72,.none)]) ++ [(76,.read (a.table+h+24)),(80,.none),(84,.none),(88,.none)]) := by
  let s64 := s.cpu
  let u64 := s.sail
  obtain ⟨h64,r0,r1,r2,r3,r4,r5,r6,r7⟩ := hs
  obtain ⟨u68,s68,h68,w64,v64,k64,m64⟩ := loadInput ha he h64
    (by decide) (by decide) 29 11 40 (by decide) (by decide) (decode64 _ h64.ready.board)
    (cur.tableWord (i:=40) he (by decide) (by decide)) (by rw [r1];exact (addrPlus _ 40)) z.limit cur.head.2.2.2.2.2
  have b := cur.good.leaves he.countBound
  have c := cur.good.2.2.2.2.2
  by_cases hz : z.leaves a.count-z.prior < z.limit
  · rw [ite_eq_left hz]
    have dest68 : s68.pc + (8 : Addr) = e.base + addr 76 := by rw [h68.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u76,s76,h76,w68,k68,m68⟩ := jumpStep h68 (by decide) (by decide)
      (br 28 29 (8) .BLTU) (by decide) (decode68 _ h68.ready.board)
      (lantern_store_size.retireBltu _ _ h68.ready.agree h68.ready.board 28 29 (8) (by apply access0_of_mod2; change (s68.pc + addr 8).toNat % 2 = 0; rw [h68.ready.pc,BitVec.add_assoc,addrPlus,pcNat h68.ready.code (by decide)];have := h68.ready.code.aligned;omega)) 76 rfl (by
        change (if decide ((s68.reg 28).toNat < (s68.reg 29).toNat) then ({s68 with pc := s68.pc + (8 : Addr)} : CPU) else cpuAdvance s68 4) = _
        simp only [((k64 28 (by decide)).trans r7),v64,addrNat (show z.limit < 2^64 by omega),addrNat (show z.leaves a.count-z.prior < 2^64 by omega),decide_eq_true hz,ite_true,ite_false,Bool.false_eq_true]
        rw [dest68]) rfl
    have got : s76.reg 28 = addr (z.cap a.count) := (((k68 28).trans ((k64 28 (by decide)).trans r7))).trans (by rw [Row.cap,Nat.min_eq_left (Nat.le_of_lt hz)])
    obtain ⟨u80,s80,h80,w76,v76,k76,m76⟩ := loadInput ha he h76
      (by decide) (by decide) 29 11 24 (by decide) (by decide) (decode76 _ h76.ready.board)
      (cur.tableWord (i:=24) he (by decide) (by decide)) (by rw [((k68 11).trans ((k64 11 (by decide)).trans r1))];exact (addrPlus _ 24)) z.width cur.head.2.2.2.1
    have at80 := (k76 28 (by decide)).trans got
    obtain ⟨u84,s84,h84,w80,v80,k80,m80⟩ := writeReg h80 (by decide) (by decide)
      (addi 30 28 0) (by decide) (decode80 _ h80.ready.board)
      (lantern_store_size.retireAddi _ _ h80.ready.agree h80.ready.board 30 28 (0)) rfl 30 (by decide) (addr (z.cap a.count)) (by
          change cpuPut (cpuAdvance s80 4) 30 (s80.reg 28 + addr 0) = _
          rw [at80,show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
    obtain ⟨u88,s88,h88,w84,v84,k84,m84⟩ := writeReg h84 (by decide) (by decide)
      (addi 31 0 0) (by decide) (decode84 _ h84.ready.board)
      (lantern_store_size.retireAddi _ _ h84.ready.agree h84.ready.board 31 0 (0)) rfl 31 (by decide) (addr 0) (rfl) rfl
    obtain ⟨u92,s92,h92,w88,v88,k88,m88⟩ := writeReg h88 (by decide) (by decide)
      (addi 14 0 0) (by decide) (decode88 _ h88.ready.board)
      (lantern_store_size.retireAddi _ _ h88.ready.agree h88.ready.board 14 0 (0)) rfl 14 (by decide) (addr 0) (rfl) rfl
    exact ⟨⟨u92,s92⟩,⟨h92,
      ((k88 10 (by decide)).trans ((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans ((k68 10).trans ((k64 10 (by decide)).trans r0)))))),
      ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans ((k80 11 (by decide)).trans ((k76 11 (by decide)).trans ((k68 11).trans ((k64 11 (by decide)).trans r1)))))),
      ((k88 12 (by decide)).trans ((k84 12 (by decide)).trans ((k80 12 (by decide)).trans ((k76 12 (by decide)).trans ((k68 12).trans ((k64 12 (by decide)).trans r2)))))),
      ((k88 13 (by decide)).trans ((k84 13 (by decide)).trans ((k80 13 (by decide)).trans ((k76 13 (by decide)).trans ((k68 13).trans ((k64 13 (by decide)).trans r3)))))),
      ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans ((k80 5 (by decide)).trans ((k76 5 (by decide)).trans ((k68 5).trans ((k64 5 (by decide)).trans r4)))))),
      ((k88 6 (by decide)).trans ((k84 6 (by decide)).trans ((k80 6 (by decide)).trans ((k76 6 (by decide)).trans ((k68 6).trans ((k64 6 (by decide)).trans r5)))))),
      ((k88 7 (by decide)).trans ((k84 7 (by decide)).trans ((k80 7 (by decide)).trans ((k76 7 (by decide)).trans ((k68 7).trans ((k64 7 (by decide)).trans r6)))))),
      ((k88 28 (by decide)).trans ((k84 28 (by decide)).trans ((k80 28 (by decide)).trans at80))),
      ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans ((k80 29 (by decide)).trans v76))),
      ((k88 30 (by decide)).trans ((k84 30 (by decide)).trans v80)),
      ((k88 31 (by decide)).trans v84),
      v88⟩,
      ((m88).trans ((m84).trans ((m80).trans ((m76).trans ((m68).trans m64))))),
      ((w64).join ((w68).join ((w76).join ((w80).join ((w84).join w88)))))⟩
  · rw [ite_eq_right hz]
    obtain ⟨u72,s72,h72,w68,k68,m68⟩ := jumpStep h68 (by decide) (by decide)
      (br 28 29 (8) .BLTU) (by decide) (decode68 _ h68.ready.board)
      (lantern_store_size.retireBltu _ _ h68.ready.agree h68.ready.board 28 29 (8) (by apply access0_of_mod2; change (s68.pc + addr 8).toNat % 2 = 0; rw [h68.ready.pc,BitVec.add_assoc,addrPlus,pcNat h68.ready.code (by decide)];have := h68.ready.code.aligned;omega)) 72 rfl (by
        change (if decide ((s68.reg 28).toNat < (s68.reg 29).toNat) then ({s68 with pc := s68.pc + (8 : Addr)} : CPU) else cpuAdvance s68 4) = _
        simp only [((k64 28 (by decide)).trans r7),v64,addrNat (show z.limit < 2^64 by omega),addrNat (show z.leaves a.count-z.prior < 2^64 by omega),decide_eq_false hz,ite_true,ite_false,Bool.false_eq_true]
        have nxt : s68.pc + 4#64 = e.base + addr 72 := advanceAt h68.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u76,s76,h76,w72,v72,k72,m72⟩ := writeReg h72 (by decide) (by decide)
      (addi 28 29 0) (by decide) (decode72 _ h72.ready.board)
      (lantern_store_size.retireAddi _ _ h72.ready.agree h72.ready.board 28 29 (0)) rfl 28 (by decide) (addr z.limit) (by
          change cpuPut (cpuAdvance s72 4) 28 (s72.reg 29 + addr 0) = _
          rw [((k68 29).trans v64),show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
    have got : s76.reg 28 = addr (z.cap a.count) := (v72).trans (by rw [Row.cap,Nat.min_eq_right (Nat.le_of_not_lt hz)])
    obtain ⟨u80,s80,h80,w76,v76,k76,m76⟩ := loadInput ha he h76
      (by decide) (by decide) 29 11 24 (by decide) (by decide) (decode76 _ h76.ready.board)
      (cur.tableWord (i:=24) he (by decide) (by decide)) (by rw [((k72 11 (by decide)).trans ((k68 11).trans ((k64 11 (by decide)).trans r1)))];exact (addrPlus _ 24)) z.width cur.head.2.2.2.1
    have at80 := (k76 28 (by decide)).trans got
    obtain ⟨u84,s84,h84,w80,v80,k80,m80⟩ := writeReg h80 (by decide) (by decide)
      (addi 30 28 0) (by decide) (decode80 _ h80.ready.board)
      (lantern_store_size.retireAddi _ _ h80.ready.agree h80.ready.board 30 28 (0)) rfl 30 (by decide) (addr (z.cap a.count)) (by
          change cpuPut (cpuAdvance s80 4) 30 (s80.reg 28 + addr 0) = _
          rw [at80,show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
    obtain ⟨u88,s88,h88,w84,v84,k84,m84⟩ := writeReg h84 (by decide) (by decide)
      (addi 31 0 0) (by decide) (decode84 _ h84.ready.board)
      (lantern_store_size.retireAddi _ _ h84.ready.agree h84.ready.board 31 0 (0)) rfl 31 (by decide) (addr 0) (rfl) rfl
    obtain ⟨u92,s92,h92,w88,v88,k88,m88⟩ := writeReg h88 (by decide) (by decide)
      (addi 14 0 0) (by decide) (decode88 _ h88.ready.board)
      (lantern_store_size.retireAddi _ _ h88.ready.agree h88.ready.board 14 0 (0)) rfl 14 (by decide) (addr 0) (rfl) rfl
    exact ⟨⟨u92,s92⟩,⟨h92,
      ((k88 10 (by decide)).trans ((k84 10 (by decide)).trans ((k80 10 (by decide)).trans ((k76 10 (by decide)).trans ((k72 10 (by decide)).trans ((k68 10).trans ((k64 10 (by decide)).trans r0))))))),
      ((k88 11 (by decide)).trans ((k84 11 (by decide)).trans ((k80 11 (by decide)).trans ((k76 11 (by decide)).trans ((k72 11 (by decide)).trans ((k68 11).trans ((k64 11 (by decide)).trans r1))))))),
      ((k88 12 (by decide)).trans ((k84 12 (by decide)).trans ((k80 12 (by decide)).trans ((k76 12 (by decide)).trans ((k72 12 (by decide)).trans ((k68 12).trans ((k64 12 (by decide)).trans r2))))))),
      ((k88 13 (by decide)).trans ((k84 13 (by decide)).trans ((k80 13 (by decide)).trans ((k76 13 (by decide)).trans ((k72 13 (by decide)).trans ((k68 13).trans ((k64 13 (by decide)).trans r3))))))),
      ((k88 5 (by decide)).trans ((k84 5 (by decide)).trans ((k80 5 (by decide)).trans ((k76 5 (by decide)).trans ((k72 5 (by decide)).trans ((k68 5).trans ((k64 5 (by decide)).trans r4))))))),
      ((k88 6 (by decide)).trans ((k84 6 (by decide)).trans ((k80 6 (by decide)).trans ((k76 6 (by decide)).trans ((k72 6 (by decide)).trans ((k68 6).trans ((k64 6 (by decide)).trans r5))))))),
      ((k88 7 (by decide)).trans ((k84 7 (by decide)).trans ((k80 7 (by decide)).trans ((k76 7 (by decide)).trans ((k72 7 (by decide)).trans ((k68 7).trans ((k64 7 (by decide)).trans r6))))))),
      ((k88 28 (by decide)).trans ((k84 28 (by decide)).trans ((k80 28 (by decide)).trans at80))),
      ((k88 29 (by decide)).trans ((k84 29 (by decide)).trans ((k80 29 (by decide)).trans v76))),
      ((k88 30 (by decide)).trans ((k84 30 (by decide)).trans v80)),
      ((k88 31 (by decide)).trans v84),
      v88⟩,
      ((m88).trans ((m84).trans ((m80).trans ((m76).trans ((m72).trans ((m68).trans m64)))))),
      ((w64).join ((w68).join ((w72).join ((w76).join ((w80).join ((w84).join w88))))))⟩

theorem blockPrepare (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).level h pos z (z.cap a.count) 0 0 t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (prepare a h z .riscv64) := by
  intro s h pos z rs cur hs
  obtain ⟨u,hu,mu,wu⟩ := loadLeaves ha he cur hs
  obtain ⟨v,hv,mv,wv⟩ := clipStart ha he cur hu
  obtain ⟨t,ht,mt,wt⟩ := clipFinish ha he cur hv
  refine ⟨t,ht,mt.trans (mv.trans mu),?_⟩
  change Prefix e s t _
  rw [prepare,clipping]
  simp only [List.append_assoc] at *
  exact wu.join (wv.join wt)

end Lantern.Proofs.RISCV64.SrLayout
