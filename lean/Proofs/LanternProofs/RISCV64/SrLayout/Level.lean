import LanternProofs.RISCV64.SrLayout.Prepare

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

theorem blockLast (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).total h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (levelSum .riscv64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s92 := s.cpu
  let u92 := s.sail
  obtain ⟨h92,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨u96,s96,h96,w92,v92,k92,m92⟩ := writeReg h92 (by decide) (by decide)
    (alu 31 31 30 .ADD) (by decide) (decode92 _ h92.ready.board)
    (lantern_store_size.retireAdd _ _ h92.ready.agree h92.ready.board 31 31 30) rfl 31 (by decide) (addr (x+n)) (by
        change cpuPut (cpuAdvance s92 4) 31 (s92.reg 31 + s92.reg 30) = _
        rw [r10,r9,addrPlus] <;> rfl) rfl
  obtain ⟨u100,s100,h100,w96,v96,k96,m96⟩ := writeReg h96 (by decide) (by decide)
    (addi 15 30 63) (by decide) (decode96 _ h96.ready.board)
    (lantern_store_size.retireAddi _ _ h96.ready.agree h96.ready.board 15 30 (63)) rfl 15 (by decide) (addr (n+63)) (by
        change cpuPut (cpuAdvance s96 4) 15 (s96.reg 30 + addr 63) = _
        rw [((k92 30 (by decide)).trans r9),addrPlus] <;> rfl) rfl
  obtain ⟨u104,s104,h104,w100,v100,k100,m100⟩ := writeReg h100 (by decide) (by decide)
    (shift 15 15 6 .SRLI) (by decide) (decode100 _ h100.ready.board)
    (lantern_store_size.retireSrl _ _ h100.ready.agree h100.ready.board 15 15 6) rfl 15 (by decide) (addr ((n+63)/64)) (by
        change cpuPut (cpuAdvance s100 4) 15 (s100.reg 15 >>> 6) = _
        rw [v96,rightShift _ _ (by omega)] <;> rfl) rfl
  obtain ⟨u108,s108,h108,w104,v104,k104,m104⟩ := writeReg h104 (by decide) (by decide)
    (alu 14 14 15 .ADD) (by decide) (decode104 _ h104.ready.board)
    (lantern_store_size.retireAdd _ _ h104.ready.agree h104.ready.board 14 14 15) rfl 14 (by decide) (addr (y+(n+63)/64)) (by
        change cpuPut (cpuAdvance s104 4) 14 (s104.reg 14 + s104.reg 15) = _
        rw [((k100 14 (by decide)).trans ((k96 14 (by decide)).trans ((k92 14 (by decide)).trans r11))),v100,addrPlus] <;> rfl) rfl
  obtain ⟨u112,s112,h112,w108,v108,k108,m108⟩ := writeReg h108 (by decide) (by decide)
    (addi 15 0 1) (by decide) (decode108 _ h108.ready.board)
    (lantern_store_size.retireAddi _ _ h108.ready.agree h108.ready.board 15 0 (1)) rfl 15 (by decide) (addr 1) (rfl) rfl
  have dest112 : s112.pc + (16 : Addr) = e.base + addr 128 := by rw [h112.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u128,s128,h128,w112,k112,m112⟩ := jumpStep h112 (by decide) (by decide)
    (br 15 30 (16) .BGEU) (by decide) (decode112 _ h112.ready.board)
    (ProduceInSlashing.retireBgeu _ _ h112.ready.agree h112.ready.board 15 30 (16) (by decide) (h112.ready.even (by decide) (by decide))) 128 rfl (by
      change (if decide ((s112.reg 30).toNat ≤ (s112.reg 15).toNat) then ({s112 with pc := s112.pc + (16 : Addr)} : CPU) else cpuAdvance s112 4) = _
      simp only [((k108 30 (by decide)).trans ((k104 30 (by decide)).trans ((k100 30 (by decide)).trans ((k96 30 (by decide)).trans ((k92 30 (by decide)).trans r9))))),v108,addrNat (show n < 2^64 by omega),addrNat (show 1 < 2^64 by decide),decide_eq_true hn,ite_true,ite_false,Bool.false_eq_true]
      rw [dest112]) rfl
  exact ⟨⟨u128,s128⟩,⟨h128,
    ((k112 10).trans ((k108 10 (by decide)).trans ((k104 10 (by decide)).trans ((k100 10 (by decide)).trans ((k96 10 (by decide)).trans ((k92 10 (by decide)).trans r0)))))),
    ((k112 11).trans ((k108 11 (by decide)).trans ((k104 11 (by decide)).trans ((k100 11 (by decide)).trans ((k96 11 (by decide)).trans ((k92 11 (by decide)).trans r1)))))),
    ((k112 12).trans ((k108 12 (by decide)).trans ((k104 12 (by decide)).trans ((k100 12 (by decide)).trans ((k96 12 (by decide)).trans ((k92 12 (by decide)).trans r2)))))),
    ((k112 13).trans ((k108 13 (by decide)).trans ((k104 13 (by decide)).trans ((k100 13 (by decide)).trans ((k96 13 (by decide)).trans ((k92 13 (by decide)).trans r3)))))),
    ((k112 5).trans ((k108 5 (by decide)).trans ((k104 5 (by decide)).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans ((k92 5 (by decide)).trans r4)))))),
    ((k112 6).trans ((k108 6 (by decide)).trans ((k104 6 (by decide)).trans ((k100 6 (by decide)).trans ((k96 6 (by decide)).trans ((k92 6 (by decide)).trans r5)))))),
    ((k112 7).trans ((k108 7 (by decide)).trans ((k104 7 (by decide)).trans ((k100 7 (by decide)).trans ((k96 7 (by decide)).trans ((k92 7 (by decide)).trans r6)))))),
    ((k112 28).trans ((k108 28 (by decide)).trans ((k104 28 (by decide)).trans ((k100 28 (by decide)).trans ((k96 28 (by decide)).trans ((k92 28 (by decide)).trans r7)))))),
    ((k112 29).trans ((k108 29 (by decide)).trans ((k104 29 (by decide)).trans ((k100 29 (by decide)).trans ((k96 29 (by decide)).trans ((k92 29 (by decide)).trans r8)))))),
    (((k112 31).trans ((k108 31 (by decide)).trans ((k104 31 (by decide)).trans ((k100 31 (by decide)).trans ((k96 31 (by decide)).trans v92)))))).trans (congrArg addr (acc.last hn).1),
    (((k112 14).trans ((k108 14 (by decide)).trans v104))).trans (congrArg addr (acc.last hn).2)⟩,
    ((m112).trans ((m108).trans ((m104).trans ((m100).trans ((m96).trans m92))))),
    ((w92).join ((w96).join ((w100).join ((w104).join ((w108).join w112)))))⟩

theorem blockMore (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → ¬n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).level h pos z ((n+1)/2) (x+n) (y+(n+63)/64) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (levelSum .riscv64 ++ halve .riscv64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s92 := s.cpu
  let u92 := s.sail
  obtain ⟨h92,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨u96,s96,h96,w92,v92,k92,m92⟩ := writeReg h92 (by decide) (by decide)
    (alu 31 31 30 .ADD) (by decide) (decode92 _ h92.ready.board)
    (lantern_store_size.retireAdd _ _ h92.ready.agree h92.ready.board 31 31 30) rfl 31 (by decide) (addr (x+n)) (by
        change cpuPut (cpuAdvance s92 4) 31 (s92.reg 31 + s92.reg 30) = _
        rw [r10,r9,addrPlus] <;> rfl) rfl
  obtain ⟨u100,s100,h100,w96,v96,k96,m96⟩ := writeReg h96 (by decide) (by decide)
    (addi 15 30 63) (by decide) (decode96 _ h96.ready.board)
    (lantern_store_size.retireAddi _ _ h96.ready.agree h96.ready.board 15 30 (63)) rfl 15 (by decide) (addr (n+63)) (by
        change cpuPut (cpuAdvance s96 4) 15 (s96.reg 30 + addr 63) = _
        rw [((k92 30 (by decide)).trans r9),addrPlus] <;> rfl) rfl
  obtain ⟨u104,s104,h104,w100,v100,k100,m100⟩ := writeReg h100 (by decide) (by decide)
    (shift 15 15 6 .SRLI) (by decide) (decode100 _ h100.ready.board)
    (lantern_store_size.retireSrl _ _ h100.ready.agree h100.ready.board 15 15 6) rfl 15 (by decide) (addr ((n+63)/64)) (by
        change cpuPut (cpuAdvance s100 4) 15 (s100.reg 15 >>> 6) = _
        rw [v96,rightShift _ _ (by omega)] <;> rfl) rfl
  obtain ⟨u108,s108,h108,w104,v104,k104,m104⟩ := writeReg h104 (by decide) (by decide)
    (alu 14 14 15 .ADD) (by decide) (decode104 _ h104.ready.board)
    (lantern_store_size.retireAdd _ _ h104.ready.agree h104.ready.board 14 14 15) rfl 14 (by decide) (addr (y+(n+63)/64)) (by
        change cpuPut (cpuAdvance s104 4) 14 (s104.reg 14 + s104.reg 15) = _
        rw [((k100 14 (by decide)).trans ((k96 14 (by decide)).trans ((k92 14 (by decide)).trans r11))),v100,addrPlus] <;> rfl) rfl
  obtain ⟨u112,s112,h112,w108,v108,k108,m108⟩ := writeReg h108 (by decide) (by decide)
    (addi 15 0 1) (by decide) (decode108 _ h108.ready.board)
    (lantern_store_size.retireAddi _ _ h108.ready.agree h108.ready.board 15 0 (1)) rfl 15 (by decide) (addr 1) (rfl) rfl
  obtain ⟨u116,s116,h116,w112,k112,m112⟩ := jumpStep h112 (by decide) (by decide)
    (br 15 30 (16) .BGEU) (by decide) (decode112 _ h112.ready.board)
    (ProduceInSlashing.retireBgeu _ _ h112.ready.agree h112.ready.board 15 30 (16) (by decide) (h112.ready.even (by decide) (by decide))) 116 rfl (by
      change (if decide ((s112.reg 30).toNat ≤ (s112.reg 15).toNat) then ({s112 with pc := s112.pc + (16 : Addr)} : CPU) else cpuAdvance s112 4) = _
      simp only [((k108 30 (by decide)).trans ((k104 30 (by decide)).trans ((k100 30 (by decide)).trans ((k96 30 (by decide)).trans ((k92 30 (by decide)).trans r9))))),v108,addrNat (show n < 2^64 by omega),addrNat (show 1 < 2^64 by decide),decide_eq_false hn,ite_true,ite_false,Bool.false_eq_true]
      have nxt : s112.pc + 4#64 = e.base + addr 116 := advanceAt h112.ready.pc 4
      unfold cpuAdvance;rw [nxt]) rfl
  obtain ⟨u120,s120,h120,w116,v116,k116,m116⟩ := writeReg h116 (by decide) (by decide)
    (addi 30 30 1) (by decide) (decode116 _ h116.ready.board)
    (lantern_store_size.retireAddi _ _ h116.ready.agree h116.ready.board 30 30 (1)) rfl 30 (by decide) (addr (n+1)) (by
        change cpuPut (cpuAdvance s116 4) 30 (s116.reg 30 + addr 1) = _
        rw [((k112 30).trans ((k108 30 (by decide)).trans ((k104 30 (by decide)).trans ((k100 30 (by decide)).trans ((k96 30 (by decide)).trans ((k92 30 (by decide)).trans r9)))))),addrPlus] <;> rfl) rfl
  obtain ⟨u124,s124,h124,w120,v120,k120,m120⟩ := writeReg h120 (by decide) (by decide)
    (shift 30 30 1 .SRLI) (by decide) (decode120 _ h120.ready.board)
    (lantern_store_size.retireSrl _ _ h120.ready.agree h120.ready.board 30 30 1) rfl 30 (by decide) (addr ((n+1)/2)) (by
        change cpuPut (cpuAdvance s120 4) 30 (s120.reg 30 >>> 1) = _
        rw [v116,rightShift _ _ (by omega)] <;> rfl) rfl
  have dest124 : s124.pc + (-32 : Addr) = e.base + addr 92 := by rw [h124.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u92,s92,h92,w124,k124,m124⟩ := jumpStep h124 (by decide) (by decide)
    (jump (-32)) (by decide) (decode124 _ h124.ready.board)
    (ProduceInSlashing.retireJump _ _ h124.ready.agree h124.ready.board (-32) (by decide) (h124.ready.even (by decide) (by decide))) 92 rfl (by
      change ({s124 with pc := s124.pc + (-32 : Addr)} : CPU) = _; rw [dest124]) rfl
  exact ⟨⟨u92,s92⟩,⟨h92,
    ((k124 10).trans ((k120 10 (by decide)).trans ((k116 10 (by decide)).trans ((k112 10).trans ((k108 10 (by decide)).trans ((k104 10 (by decide)).trans ((k100 10 (by decide)).trans ((k96 10 (by decide)).trans ((k92 10 (by decide)).trans r0))))))))),
    ((k124 11).trans ((k120 11 (by decide)).trans ((k116 11 (by decide)).trans ((k112 11).trans ((k108 11 (by decide)).trans ((k104 11 (by decide)).trans ((k100 11 (by decide)).trans ((k96 11 (by decide)).trans ((k92 11 (by decide)).trans r1))))))))),
    ((k124 12).trans ((k120 12 (by decide)).trans ((k116 12 (by decide)).trans ((k112 12).trans ((k108 12 (by decide)).trans ((k104 12 (by decide)).trans ((k100 12 (by decide)).trans ((k96 12 (by decide)).trans ((k92 12 (by decide)).trans r2))))))))),
    ((k124 13).trans ((k120 13 (by decide)).trans ((k116 13 (by decide)).trans ((k112 13).trans ((k108 13 (by decide)).trans ((k104 13 (by decide)).trans ((k100 13 (by decide)).trans ((k96 13 (by decide)).trans ((k92 13 (by decide)).trans r3))))))))),
    ((k124 5).trans ((k120 5 (by decide)).trans ((k116 5 (by decide)).trans ((k112 5).trans ((k108 5 (by decide)).trans ((k104 5 (by decide)).trans ((k100 5 (by decide)).trans ((k96 5 (by decide)).trans ((k92 5 (by decide)).trans r4))))))))),
    ((k124 6).trans ((k120 6 (by decide)).trans ((k116 6 (by decide)).trans ((k112 6).trans ((k108 6 (by decide)).trans ((k104 6 (by decide)).trans ((k100 6 (by decide)).trans ((k96 6 (by decide)).trans ((k92 6 (by decide)).trans r5))))))))),
    ((k124 7).trans ((k120 7 (by decide)).trans ((k116 7 (by decide)).trans ((k112 7).trans ((k108 7 (by decide)).trans ((k104 7 (by decide)).trans ((k100 7 (by decide)).trans ((k96 7 (by decide)).trans ((k92 7 (by decide)).trans r6))))))))),
    ((k124 28).trans ((k120 28 (by decide)).trans ((k116 28 (by decide)).trans ((k112 28).trans ((k108 28 (by decide)).trans ((k104 28 (by decide)).trans ((k100 28 (by decide)).trans ((k96 28 (by decide)).trans ((k92 28 (by decide)).trans r7))))))))),
    ((k124 29).trans ((k120 29 (by decide)).trans ((k116 29 (by decide)).trans ((k112 29).trans ((k108 29 (by decide)).trans ((k104 29 (by decide)).trans ((k100 29 (by decide)).trans ((k96 29 (by decide)).trans ((k92 29 (by decide)).trans r8))))))))),
    ((k124 30).trans v120),
    ((k124 31).trans ((k120 31 (by decide)).trans ((k116 31 (by decide)).trans ((k112 31).trans ((k108 31 (by decide)).trans ((k104 31 (by decide)).trans ((k100 31 (by decide)).trans ((k96 31 (by decide)).trans v92)))))))),
    ((k124 14).trans ((k120 14 (by decide)).trans ((k116 14 (by decide)).trans ((k112 14).trans ((k108 14 (by decide)).trans v104)))))⟩,
    ((m124).trans ((m120).trans ((m116).trans ((m112).trans ((m108).trans ((m104).trans ((m100).trans ((m96).trans m92)))))))),
    ((w92).join ((w96).join ((w100).join ((w104).join ((w108).join ((w112).join ((w116).join ((w120).join w124))))))))⟩

theorem blockPosition (_ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).total h pos z s →
    ∃ t, (backend e m a).mode h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (position z .riscv64) := by
  intro s h pos z rs cur hs
  let s128 := s.cpu
  let u128 := s.sail
  obtain ⟨h128,r0,r1,r2,r3,r4,r5,r6,r7,r8,r10,r11⟩ := hs
  obtain ⟨u132,s132,h132,w128,v128,k128,m128⟩ := writeReg h128 (by decide) (by decide)
    (addi 30 5 0) (by decide) (decode128 _ h128.ready.board)
    (lantern_store_size.retireAddi _ _ h128.ready.agree h128.ready.board 30 5 (0)) rfl 30 (by decide) (addr pos) (by
        change cpuPut (cpuAdvance s128 4) 30 (s128.reg 5 + addr 0) = _
        rw [r4,show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
  obtain ⟨u136,s136,h136,w132,v132,k132,m132⟩ := writeReg h132 (by decide) (by decide)
    (shift 31 31 5 .SLLI) (by decide) (decode132 _ h132.ready.board)
    (lantern_store_size.retireSll _ _ h132.ready.agree h132.ready.board 31 31 5) rfl 31 (by decide) (addr (32*(levels (z.cap a.count)).1)) (by
        change cpuPut (cpuAdvance s132 4) 31 (s132.reg 31 <<< 5) = _
        rw [((k128 31 (by decide)).trans r10),leftShift] <;> rfl) rfl
  obtain ⟨u140,s140,h140,w136,v136,k136,m136⟩ := writeReg h136 (by decide) (by decide)
    (alu 31 5 31 .ADD) (by decide) (decode136 _ h136.ready.board)
    (lantern_store_size.retireAdd _ _ h136.ready.agree h136.ready.board 31 5 31) rfl 31 (by decide) (addr (z.dirty a.count pos)) (by
        change cpuPut (cpuAdvance s136 4) 31 (s136.reg 5 + s136.reg 31) = _
        rw [((k132 5 (by decide)).trans ((k128 5 (by decide)).trans r4)),v132,addrPlus] <;> rfl) rfl
  obtain ⟨u144,s144,h144,w140,v140,k140,m140⟩ := writeReg h140 (by decide) (by decide)
    (shift 15 14 3 .SLLI) (by decide) (decode140 _ h140.ready.board)
    (lantern_store_size.retireSll _ _ h140.ready.agree h140.ready.board 15 14 3) rfl 15 (by decide) (addr (8*(levels (z.cap a.count)).2)) (by
        change cpuPut (cpuAdvance s140 4) 15 (s140.reg 14 <<< 3) = _
        rw [((k136 14 (by decide)).trans ((k132 14 (by decide)).trans ((k128 14 (by decide)).trans r11))),leftShift] <;> rfl) rfl
  obtain ⟨u148,s148,h148,w144,v144,k144,m144⟩ := writeReg h144 (by decide) (by decide)
    (alu 5 31 15 .ADD) (by decide) (decode144 _ h144.ready.board)
    (lantern_store_size.retireAdd _ _ h144.ready.agree h144.ready.board 5 31 15) rfl 5 (by decide) (addr (z.afterBits a.count pos)) (by
        change cpuPut (cpuAdvance s144 4) 5 (s144.reg 31 + s144.reg 15) = _
        rw [((k140 31 (by decide)).trans v136),v140,addrPlus] <;> rfl) rfl
  obtain ⟨u152,s152,h152,w148,v148,k148,m148⟩ := writeReg h148 (by decide) (by decide)
    (addi 15 0 0) (by decide) (decode148 _ h148.ready.board)
    (lantern_store_size.retireAddi _ _ h148.ready.agree h148.ready.board 15 0 (0)) rfl 15 (by decide) (addr 0) (rfl) rfl
  rw [position]
  by_cases hz : z.width = 0
  · rw [ite_eq_left hz]
    have z0 : addr z.width = 0 := by rw [hz];rfl
    have dest152 : s152.pc + (16 : Addr) = e.base + addr 168 := by rw [h152.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u168,s168,h168,w152,k152,m152⟩ := jumpStep h152 (by decide) (by decide)
      (br 29 0 (16) .BEQ) (by decide) (decode152 _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 29 0 (16) (by decide) (h152.ready.even (by decide) (by decide))) 168 rfl (by
        change (if decide (s152.reg 29 = s152.reg 0) then ({s152 with pc := s152.pc + (16 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [((k148 29 (by decide)).trans ((k144 29 (by decide)).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans r8)))))),show s152.reg 0 = (0 : Addr) from rfl,decide_eq_true z0,ite_true,ite_false,Bool.false_eq_true]
        rw [dest152]) rfl
    exact ⟨⟨u168,s168⟩,⟨h168,
      ((k152 10).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10 (by decide)).trans r0))))))),
      ((k152 11).trans ((k148 11 (by decide)).trans ((k144 11 (by decide)).trans ((k140 11 (by decide)).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11 (by decide)).trans r1))))))),
      ((k152 12).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12 (by decide)).trans r2))))))),
      ((k152 13).trans ((k148 13 (by decide)).trans ((k144 13 (by decide)).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans ((k128 13 (by decide)).trans r3))))))),
      (((k152 5).trans ((k148 5 (by decide)).trans v144))).trans (by rw [Row.next,hz,Nat.mul_zero,Nat.add_zero]),
      ((k152 6).trans ((k148 6 (by decide)).trans ((k144 6 (by decide)).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans ((k132 6 (by decide)).trans ((k128 6 (by decide)).trans r5))))))),
      ((k152 7).trans ((k148 7 (by decide)).trans ((k144 7 (by decide)).trans ((k140 7 (by decide)).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7 (by decide)).trans r6))))))),
      ((k152 28).trans ((k148 28 (by decide)).trans ((k144 28 (by decide)).trans ((k140 28 (by decide)).trans ((k136 28 (by decide)).trans ((k132 28 (by decide)).trans ((k128 28 (by decide)).trans r7))))))),
      ((k152 29).trans ((k148 29 (by decide)).trans ((k144 29 (by decide)).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans r8))))))),
      ((k152 30).trans ((k148 30 (by decide)).trans ((k144 30 (by decide)).trans ((k140 30 (by decide)).trans ((k136 30 (by decide)).trans ((k132 30 (by decide)).trans v128)))))),
      ((k152 31).trans ((k148 31 (by decide)).trans ((k144 31 (by decide)).trans ((k140 31 (by decide)).trans v136)))),
      ((k152 14).trans ((k148 14 (by decide)).trans ((k144 14 (by decide)).trans ((k140 14 (by decide)).trans ((k136 14 (by decide)).trans ((k132 14 (by decide)).trans ((k128 14 (by decide)).trans r11))))))),
      (((k152 15).trans v148)).trans (by rw [Row.copies,ite_eq_left hz])⟩,
      ((m152).trans ((m148).trans ((m144).trans ((m140).trans ((m136).trans ((m132).trans m128)))))),
      ((w128).join ((w132).join ((w136).join ((w140).join ((w144).join ((w148).join w152))))))⟩
  · rw [ite_eq_right hz]
    have nz : addr z.width ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.2.1 (by decide))
    obtain ⟨u156,s156,h156,w152,k152,m152⟩ := jumpStep h152 (by decide) (by decide)
      (br 29 0 (16) .BEQ) (by decide) (decode152 _ h152.ready.board)
      (ProduceInSlashing.retireBeq _ _ h152.ready.agree h152.ready.board 29 0 (16) (by decide) (h152.ready.even (by decide) (by decide))) 156 rfl (by
        change (if decide (s152.reg 29 = s152.reg 0) then ({s152 with pc := s152.pc + (16 : Addr)} : CPU) else cpuAdvance s152 4) = _
        simp only [((k148 29 (by decide)).trans ((k144 29 (by decide)).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans r8)))))),show s152.reg 0 = (0 : Addr) from rfl,decide_eq_false nz,ite_true,ite_false,Bool.false_eq_true]
        have nxt : s152.pc + 4#64 = e.base + addr 156 := advanceAt h152.ready.pc 4
        unfold cpuAdvance;rw [nxt]) rfl
    obtain ⟨u160,s160,h160,w156,v156,k156,m156⟩ := writeReg h156 (by decide) (by decide)
      (addi 15 5 0) (by decide) (decode156 _ h156.ready.board)
      (lantern_store_size.retireAddi _ _ h156.ready.agree h156.ready.board 15 5 (0)) rfl 15 (by decide) (addr (z.afterBits a.count pos)) (by
          change cpuPut (cpuAdvance s156 4) 15 (s156.reg 5 + addr 0) = _
          rw [((k152 5).trans ((k148 5 (by decide)).trans v144)),show addr 0 = 0#64 from rfl,BitVec.add_zero] <;> rfl) rfl
    obtain ⟨u164,s164,h164,w160,v160,k160,m160⟩ := writeReg h160 (by decide) (by decide)
      (times) (by decide) (decode160 _ h160.ready.board)
      (retireTimes h160.ready) rfl 16 (by decide) (addr (z.cap a.count*z.width)) (by
          change cpuPut (cpuAdvance s160 4) 16 (mult_to_bits_half (l := 64) .Signed .Signed (s160.reg 28) (s160.reg 29) .Low) = _
          rw [((k156 28 (by decide)).trans ((k152 28).trans ((k148 28 (by decide)).trans ((k144 28 (by decide)).trans ((k140 28 (by decide)).trans ((k136 28 (by decide)).trans ((k132 28 (by decide)).trans ((k128 28 (by decide)).trans r7)))))))),((k156 29 (by decide)).trans ((k152 29).trans ((k148 29 (by decide)).trans ((k144 29 (by decide)).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans r8)))))))),lowMul,addrMul] <;> rfl) rfl
    obtain ⟨u168,s168,h168,w164,v164,k164,m164⟩ := writeReg h164 (by decide) (by decide)
      (alu 5 5 16 .ADD) (by decide) (decode164 _ h164.ready.board)
      (lantern_store_size.retireAdd _ _ h164.ready.agree h164.ready.board 5 5 16) rfl 5 (by decide) (addr (z.next a.count pos)) (by
          change cpuPut (cpuAdvance s164 4) 5 (s164.reg 5 + s164.reg 16) = _
          rw [((k160 5 (by decide)).trans ((k156 5 (by decide)).trans ((k152 5).trans ((k148 5 (by decide)).trans v144)))),v160,addrPlus] <;> rfl) rfl
    exact ⟨⟨u168,s168⟩,⟨h168,
      ((k164 10 (by decide)).trans ((k160 10 (by decide)).trans ((k156 10 (by decide)).trans ((k152 10).trans ((k148 10 (by decide)).trans ((k144 10 (by decide)).trans ((k140 10 (by decide)).trans ((k136 10 (by decide)).trans ((k132 10 (by decide)).trans ((k128 10 (by decide)).trans r0)))))))))),
      ((k164 11 (by decide)).trans ((k160 11 (by decide)).trans ((k156 11 (by decide)).trans ((k152 11).trans ((k148 11 (by decide)).trans ((k144 11 (by decide)).trans ((k140 11 (by decide)).trans ((k136 11 (by decide)).trans ((k132 11 (by decide)).trans ((k128 11 (by decide)).trans r1)))))))))),
      ((k164 12 (by decide)).trans ((k160 12 (by decide)).trans ((k156 12 (by decide)).trans ((k152 12).trans ((k148 12 (by decide)).trans ((k144 12 (by decide)).trans ((k140 12 (by decide)).trans ((k136 12 (by decide)).trans ((k132 12 (by decide)).trans ((k128 12 (by decide)).trans r2)))))))))),
      ((k164 13 (by decide)).trans ((k160 13 (by decide)).trans ((k156 13 (by decide)).trans ((k152 13).trans ((k148 13 (by decide)).trans ((k144 13 (by decide)).trans ((k140 13 (by decide)).trans ((k136 13 (by decide)).trans ((k132 13 (by decide)).trans ((k128 13 (by decide)).trans r3)))))))))),
      v164,
      ((k164 6 (by decide)).trans ((k160 6 (by decide)).trans ((k156 6 (by decide)).trans ((k152 6).trans ((k148 6 (by decide)).trans ((k144 6 (by decide)).trans ((k140 6 (by decide)).trans ((k136 6 (by decide)).trans ((k132 6 (by decide)).trans ((k128 6 (by decide)).trans r5)))))))))),
      ((k164 7 (by decide)).trans ((k160 7 (by decide)).trans ((k156 7 (by decide)).trans ((k152 7).trans ((k148 7 (by decide)).trans ((k144 7 (by decide)).trans ((k140 7 (by decide)).trans ((k136 7 (by decide)).trans ((k132 7 (by decide)).trans ((k128 7 (by decide)).trans r6)))))))))),
      ((k164 28 (by decide)).trans ((k160 28 (by decide)).trans ((k156 28 (by decide)).trans ((k152 28).trans ((k148 28 (by decide)).trans ((k144 28 (by decide)).trans ((k140 28 (by decide)).trans ((k136 28 (by decide)).trans ((k132 28 (by decide)).trans ((k128 28 (by decide)).trans r7)))))))))),
      ((k164 29 (by decide)).trans ((k160 29 (by decide)).trans ((k156 29 (by decide)).trans ((k152 29).trans ((k148 29 (by decide)).trans ((k144 29 (by decide)).trans ((k140 29 (by decide)).trans ((k136 29 (by decide)).trans ((k132 29 (by decide)).trans ((k128 29 (by decide)).trans r8)))))))))),
      ((k164 30 (by decide)).trans ((k160 30 (by decide)).trans ((k156 30 (by decide)).trans ((k152 30).trans ((k148 30 (by decide)).trans ((k144 30 (by decide)).trans ((k140 30 (by decide)).trans ((k136 30 (by decide)).trans ((k132 30 (by decide)).trans v128))))))))),
      ((k164 31 (by decide)).trans ((k160 31 (by decide)).trans ((k156 31 (by decide)).trans ((k152 31).trans ((k148 31 (by decide)).trans ((k144 31 (by decide)).trans ((k140 31 (by decide)).trans v136))))))),
      ((k164 14 (by decide)).trans ((k160 14 (by decide)).trans ((k156 14 (by decide)).trans ((k152 14).trans ((k148 14 (by decide)).trans ((k144 14 (by decide)).trans ((k140 14 (by decide)).trans ((k136 14 (by decide)).trans ((k132 14 (by decide)).trans ((k128 14 (by decide)).trans r11)))))))))),
      (((k164 15 (by decide)).trans ((k160 15 (by decide)).trans v156))).trans (by rw [Row.copies,ite_eq_right hz])⟩,
      ((m164).trans ((m160).trans ((m156).trans ((m152).trans ((m148).trans ((m144).trans ((m140).trans ((m136).trans ((m132).trans m128))))))))),
      ((w128).join ((w132).join ((w136).join ((w140).join ((w144).join ((w148).join ((w152).join ((w156).join ((w160).join w164)))))))))⟩

end Lantern.Proofs.RISCV64.SrLayout
