import LanternProofs.RISCV64.ProduceSlashed.Start

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

def propEvents (e : Env) (a : Args) (p : Nat) (z : Record) :=
  [rd e 80 a.index,rd e 84 (p+24),quiet e 88] ++
    if hit a.key z then [] else [quiet e 92]

def attEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  [quiet e 104,quiet e 108,quiet e 112,quiet e 116] ++ (callEvent e :: nestedLog e m a p z) ++
    [rd e 124 a.out,quiet e 128]

def testEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  [quiet e 64,rd e 68 p,quiet e 72,quiet e 76] ++
    if z.kind = 5 then propEvents e a p z else
      [quiet e 96,quiet e 100] ++ if z.kind = 6 then attEvents e m a p z else []

def Decided (e : Env) (a : Args) (u : SailMachine) (s : CPU)
    (p : Nat) (z : Record) (rs : List Record) (evs : List Event) :=
  ∃ v t, Live e a (if hit a.key z then 164 else 132) v t ∧ Core t a p (z::rs) ∧ Segment e u s v t evs

theorem Decided.prepend {xs ys : List Event} (w : Segment e u s v t xs)
    (tail : Decided e a v t p z rs ys) : Decided e a u s p z rs (xs++ys) := by
  obtain ⟨_,_,h,c,v⟩ := tail
  exact ⟨_,_,h,c,w.join v⟩

theorem proposer (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h80 : Live e a 80 u s) (c : Core s a p (z::rs)) (hk : z.kind = 5) :
    Decided e a u s p z rs (propEvents e a p z) := by
  let s80 := s
  obtain ⟨u84,s84,h84,w80,v84,k84,_⟩ := loadInput ha he h80
    (by decide) (by decide) 5 9 0 (by decide) (by decide) (decode80 _ h80.ready.board)
    (he.index) (by rw [c.idx];exact BitVec.add_zero _) (a.key.toNat) (he.indexEq)
  obtain ⟨u88,s88,h88,w84,v88,k88,_⟩ := loadInput ha he h84
    (by decide) (by decide) 6 18 24 (by decide) (by decide) (decode84 _ h84.ready.board)
    (cur.proposer he hk) (by rw [k84 18 (by decide),c.ptr];exact (BitVec.ofNat_add p 24).symm) (z.proposer.toNat) ((cur.head.proposer hk).2)
  have eq : addr z.proposer.toNat = addr a.key.toNat ↔ z.proposer = a.key := by
    rw [wordEq z.proposer.toNat_lt a.key.toNat_lt,UInt64.toNat_inj]
  unfold Decided propEvents
  by_cases b : z.proposer = a.key
  · have ht : hit a.key z = true := by simp [hit,hk,b]
    simp only [ht,Bool.false_eq_true,↓reduceIte]
    have dest88 : s88.pc + (76 : Addr) = e.base + addr 164 := by rw [h88.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u164,s164,h164,w88,k164,_⟩ := jumpStep h88 (by decide) (by decide)
      (br 6 5 76 .BEQ) (by decide) (decode88 _ h88.ready.board)
      (ProduceInSlashing.retireBeq _ _ h88.ready.agree h88.ready.board 6 5 (76) (by decide) (h88.ready.even (by decide) (by decide)))
      164 rfl rfl (by
        change (if decide (s88.reg 6 = s88.reg 5) then ({s88 with pc := s88.pc + (76 : Addr)} : CPU) else cpuAdvance s88 4) = _
        simp only [decide_eq_true_eq,v88,k88 5 (by decide),v84,eq,b,↓reduceIte]
        rw [dest88]) rfl
    exact ⟨_,_,h164,⟨(by rw [k164 9,k88 9 (by decide),k84 9 (by decide),c.idx]),
      (by rw [k164 18,k88 18 (by decide),k84 18 (by decide),c.ptr]),
      (by rw [k164 19,k88 19 (by decide),k84 19 (by decide),c.rem]),
      (by rw [k164 20,k88 20 (by decide),k84 20 (by decide),c.out])⟩,((w80.join w84).join w88)⟩
  · have ht : hit a.key z = false := by simp [hit,hk,b]
    simp only [ht,Bool.false_eq_true,↓reduceIte]
    obtain ⟨u92,s92,h92,w88,k92,_⟩ := jumpStep h88 (by decide) (by decide)
      (br 6 5 76 .BEQ) (by decide) (decode88 _ h88.ready.board)
      (ProduceInSlashing.retireBeq _ _ h88.ready.agree h88.ready.board 6 5 (76) (by decide) (h88.ready.even (by decide) (by decide)))
      92 rfl rfl (by
        change (if decide (s88.reg 6 = s88.reg 5) then ({s88 with pc := s88.pc + (76 : Addr)} : CPU) else cpuAdvance s88 4) = _
        simp only [decide_eq_true_eq,v88,k88 5 (by decide),v84,eq,b,↓reduceIte]
        change cpuAdvance s88 4 = _
        have next : s88.pc + 4#64 = e.base + addr 92 := advanceAt h88.ready.pc 4
        unfold cpuAdvance;rw [next]) rfl
    have dest92 : s92.pc + (40 : Addr) = e.base + addr 132 := by rw [h92.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u132,s132,h132,w92,k132,_⟩ := jumpStep h92 (by decide) (by decide)
      (jump (40)) (by decide) (decode92 _ h92.ready.board)
      (ProduceInSlashing.retireJump _ _ h92.ready.agree h92.ready.board (40) (by decide) (h92.ready.even (by decide) (by decide)))
      132 rfl rfl (by
        change ({s92 with pc := s92.pc + (40 : Addr)} : CPU) = _
        rw [dest92]) rfl
    exact ⟨_,_,h132,⟨(by rw [k132 9,k92 9,k88 9 (by decide),k84 9 (by decide),c.idx]),
      (by rw [k132 18,k92 18,k88 18 (by decide),k84 18 (by decide),c.ptr]),
      (by rw [k132 19,k92 19,k88 19 (by decide),k84 19 (by decide),c.rem]),
      (by rw [k132 20,k92 20,k88 20 (by decide),k84 20 (by decide),c.out])⟩,(((w80.join w84).join w88).join w92)⟩

theorem attester (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h104 : Live e a 104 u s) (c : Core s a p (z::rs)) (hk : z.kind = 6) :
    Decided e a u s p z rs (attEvents e m a p z) := by
  let s104 := s
  obtain ⟨u108,s108,h108,w104,v108,k108,_⟩ := writeReg h104 (by decide) (by decide)
    (addi 10 9 0) (by decide) (decode104 _ h104.ready.board)
    (lantern_store_size.retireAddi _ _ h104.ready.agree h104.ready.board 10 9 0)
    rfl rfl 10 (by decide) (addr a.index) (by
      change cpuPut (cpuAdvance s104 4) 10 (s104.reg 9 + 0#64) = _
      rw [BitVec.add_zero,c.idx]) rfl
  obtain ⟨u112,s112,h112,w108,v112,k112,_⟩ := writeReg h108 (by decide) (by decide)
    (addi 11 18 0) (by decide) (decode108 _ h108.ready.board)
    (lantern_store_size.retireAddi _ _ h108.ready.agree h108.ready.board 11 18 0)
    rfl rfl 11 (by decide) (addr p) (by
      change cpuPut (cpuAdvance s108 4) 11 (s108.reg 18 + 0#64) = _
      rw [BitVec.add_zero,k108 18 (by decide),c.ptr]) rfl
  obtain ⟨u116,s116,h116,w112,v116,k116,_⟩ := writeReg h112 (by decide) (by decide)
    (addi 12 20 0) (by decide) (decode112 _ h112.ready.board)
    (lantern_store_size.retireAddi _ _ h112.ready.agree h112.ready.board 12 20 0)
    rfl rfl 12 (by decide) (addr a.out) (by
      change cpuPut (cpuAdvance s112 4) 12 (s112.reg 20 + 0#64) = _
      rw [BitVec.add_zero,k112 20 (by decide),k108 20 (by decide),c.out]) rfl
  obtain ⟨u120,s120,h120,w116,v120,k120,_⟩ := writeReg h116 (by decide) (by decide)
    (auipc) (by decide) (decode116 _ h116.ready.board)
    (lantern_zero_deltas.retireAuipc _ _ h116.ready.agree h116.ready.board 0)
    rfl rfl 1 (by decide) (e.base + addr 116) (by
      change cpuPut (cpuAdvance s116 4) 1 (s116.pc + 0#64) = _
      rw [BitVec.add_zero,h116.ready.pc]) rfl
  have c120 : Core s120 a p (z::rs) := ⟨(by rw [k120 9 (by decide),k116 9 (by decide),k112 9 (by decide),k108 9 (by decide),c.idx]),
    (by rw [k120 18 (by decide),k116 18 (by decide),k112 18 (by decide),k108 18 (by decide),c.ptr]),
    (by rw [k120 19 (by decide),k116 19 (by decide),k112 19 (by decide),k108 19 (by decide),c.rem]),
    (by rw [k120 20 (by decide),k116 20 (by decide),k112 20 (by decide),k108 20 (by decide),c.out])⟩
  obtain ⟨u124,s124,h124,c124,res,w120⟩ := invoke ha he cur hk h120 c120 v120
    (by rw [k120 10 (by decide),k116 10 (by decide),k112 10 (by decide),v108]) (by rw [k120 11 (by decide),k116 11 (by decide),v112]) (by rw [k120 12 (by decide),v116])
  have can (j : Nat) (hj : j < 8) :=
    (ha.2.1.writePerm _ (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj)).1
  obtain ⟨u128,s128,h128,w124,v128,k128,_⟩ := loadWord h124
    (by decide) (by decide) 5 20 0 (by decide) (by decide) (decode124 _ h124.ready.board)
    (p := a.out) (by rw [c124.out];exact BitVec.add_zero _) ha.2.2.2.2.2.2
    (addrAligned he.outFit he.outAligned) (bytePermissions can) _ res
  unfold Decided attEvents
  cases ht : hit a.key z with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte]
    obtain ⟨u132,s132,h132,w128,k132,_⟩ := jumpStep h128 (by decide) (by decide)
      (br 5 0 36 .BNE) (by decide) (decode128 _ h128.ready.board)
      (lantern_store_size.retireBne _ _ h128.ready.agree h128.ready.board 5 0 (36) (by decide) (h128.ready.even (by decide) (by decide)))
      132 rfl rfl (by
        change (if decide (s128.reg 5 ≠ s128.reg 0) then ({s128 with pc := s128.pc + (36 : Addr)} : CPU) else cpuAdvance s128 4) = _
        rw [v128,ht,zeroReg]
        rw [ite_eq_right (by decide)]
        change cpuAdvance s128 4 = _
        have next : s128.pc + 4#64 = e.base + addr 132 := advanceAt h128.ready.pc 4
        unfold cpuAdvance;rw [next]) rfl
    exact ⟨_,_,h132,⟨(by rw [k132 9,k128 9 (by decide),c124.idx]),
      (by rw [k132 18,k128 18 (by decide),c124.ptr]),
      (by rw [k132 19,k128 19 (by decide),c124.rem]),
      (by rw [k132 20,k128 20 (by decide),c124.out])⟩,((((w104.join w108).join w112).join w116).join w120).join (w124.join w128)⟩
  | true =>
    simp only [Bool.false_eq_true,↓reduceIte]
    have dest128 : s128.pc + (36 : Addr) = e.base + addr 164 := by rw [h128.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u164,s164,h164,w128,k164,_⟩ := jumpStep h128 (by decide) (by decide)
      (br 5 0 36 .BNE) (by decide) (decode128 _ h128.ready.board)
      (lantern_store_size.retireBne _ _ h128.ready.agree h128.ready.board 5 0 (36) (by decide) (h128.ready.even (by decide) (by decide)))
      164 rfl rfl (by
        change (if decide (s128.reg 5 ≠ s128.reg 0) then ({s128 with pc := s128.pc + (36 : Addr)} : CPU) else cpuAdvance s128 4) = _
        rw [v128,ht,zeroReg]
        rw [ite_eq_left (by decide)]
        rw [dest128]) rfl
    exact ⟨_,_,h164,⟨(by rw [k164 9,k128 9 (by decide),c124.idx]),
      (by rw [k164 18,k128 18 (by decide),c124.ptr]),
      (by rw [k164 19,k128 19 (by decide),c124.rem]),
      (by rw [k164 20,k128 20 (by decide),c124.out])⟩,((((w104.join w108).join w112).join w116).join w120).join (w124.join w128)⟩

end Lantern.Proofs.RISCV64.ProduceSlashed
