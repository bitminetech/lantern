import LanternProofs.RISCV64.ProduceSlashed.Tests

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

theorem testOne (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h64 : Live e a 64 u s) (c : Core s a p (z::rs)) :
    Decided e a u s p z rs (testEvents e m a p z) := by
  let s64 := s
  have ne : s64.reg 19 ≠ 0 := by
    rw [c.rem]
    have b := cur.small he
    have := cur.positive
    exact mt (wordEq (n := used (z::rs)) (v := 0) (by omega) (by decide)).mp (by omega)
  obtain ⟨u68,s68,h68,w64,k68,_⟩ := jumpStep h64 (by decide) (by decide)
    (br 19 0 92 .BEQ) (by decide) (decode64 _ h64.ready.board)
    (ProduceInSlashing.retireBeq _ _ h64.ready.agree h64.ready.board 19 0 (92) (by decide) (h64.ready.even (by decide) (by decide)))
    68 rfl rfl (by
      change (if decide (s64.reg 19 = s64.reg 0) then ({s64 with pc := s64.pc + (92 : Addr)} : CPU) else cpuAdvance s64 4) = _
      simp only [decide_eq_true_eq,zeroReg,ne,↓reduceIte]
      change cpuAdvance s64 4 = _
      have next : s64.pc + 4#64 = e.base + addr 68 := advanceAt h64.ready.pc 4
      unfold cpuAdvance;rw [next]) rfl
  obtain ⟨u72,s72,h72,w68,v72,k72,_⟩ := loadInput ha he h68
    (by decide) (by decide) 5 18 0 (by decide) (by decide) (decode68 _ h68.ready.board)
    (cur.kind he) (by rw [k68 18,c.ptr];exact BitVec.add_zero _) (z.kind) (cur.head.kind)
  obtain ⟨u76,s76,h76,w72,v76,k76,_⟩ := writeReg h72 (by decide) (by decide)
    (addi 6 0 5) (by decide) (decode72 _ h72.ready.board)
    (lantern_store_size.retireAddi _ _ h72.ready.agree h72.ready.board 6 0 5)
    rfl rfl 6 (by decide) (5#64) rfl rfl
  have five : addr z.kind = 5#64 ↔ z.kind = 5 := wordEq cur.valueBound.1 (by decide)
  unfold testEvents
  by_cases hk : z.kind = 5
  · rw [ite_eq_left hk]
    obtain ⟨u80,s80,h80,w76,k80,_⟩ := jumpStep h76 (by decide) (by decide)
      (br 5 6 20 .BNE) (by decide) (decode76 _ h76.ready.board)
      (lantern_store_size.retireBne _ _ h76.ready.agree h76.ready.board 5 6 (20) (by decide) (h76.ready.even (by decide) (by decide)))
      80 rfl rfl (by
        change (if decide (s76.reg 5 ≠ s76.reg 6) then ({s76 with pc := s76.pc + (20 : Addr)} : CPU) else cpuAdvance s76 4) = _
        simp only [decide_eq_true_eq,k76 5 (by decide),v72,v76,ne_eq,five,hk,not_true_eq_false,not_false_eq_true,↓reduceIte]
        change cpuAdvance s76 4 = _
        have next : s76.pc + 4#64 = e.base + addr 80 := advanceAt h76.ready.pc 4
        unfold cpuAdvance;rw [next]) rfl
    exact Decided.prepend (((w64.join w68).join w72).join w76) (proposer ha he cur h80 ⟨(by rw [k80 9,k76 9 (by decide),k72 9 (by decide),k68 9,c.idx]),
      (by rw [k80 18,k76 18 (by decide),k72 18 (by decide),k68 18,c.ptr]),
      (by rw [k80 19,k76 19 (by decide),k72 19 (by decide),k68 19,c.rem]),
      (by rw [k80 20,k76 20 (by decide),k72 20 (by decide),k68 20,c.out])⟩ hk)
  have dest76 : s76.pc + (20 : Addr) = e.base + addr 96 := by rw [h76.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u96,s96,h96,w76,k96,_⟩ := jumpStep h76 (by decide) (by decide)
    (br 5 6 20 .BNE) (by decide) (decode76 _ h76.ready.board)
    (lantern_store_size.retireBne _ _ h76.ready.agree h76.ready.board 5 6 (20) (by decide) (h76.ready.even (by decide) (by decide)))
    96 rfl rfl (by
      change (if decide (s76.reg 5 ≠ s76.reg 6) then ({s76 with pc := s76.pc + (20 : Addr)} : CPU) else cpuAdvance s76 4) = _
      simp only [decide_eq_true_eq,k76 5 (by decide),v72,v76,ne_eq,five,hk,not_true_eq_false,not_false_eq_true,↓reduceIte]
      rw [dest76]) rfl
  rw [ite_eq_right hk]
  apply Decided.prepend (((w64.join w68).join w72).join w76)
  have c96 : Core s96 a p (z::rs) := ⟨(by rw [k96 9,k76 9 (by decide),k72 9 (by decide),k68 9,c.idx]),
    (by rw [k96 18,k76 18 (by decide),k72 18 (by decide),k68 18,c.ptr]),
    (by rw [k96 19,k76 19 (by decide),k72 19 (by decide),k68 19,c.rem]),
    (by rw [k96 20,k76 20 (by decide),k72 20 (by decide),k68 20,c.out])⟩
  obtain ⟨u100,s100,h100,w96,v100,k100,_⟩ := writeReg h96 (by decide) (by decide)
    (addi 6 0 6) (by decide) (decode96 _ h96.ready.board)
    (lantern_store_size.retireAddi _ _ h96.ready.agree h96.ready.board 6 0 6)
    rfl rfl 6 (by decide) (6#64) rfl rfl
  have six : addr z.kind = 6#64 ↔ z.kind = 6 := wordEq cur.valueBound.1 (by decide)
  by_cases hk' : z.kind = 6
  · rw [ite_eq_left hk']
    obtain ⟨u104,s104,h104,w100,k104,_⟩ := jumpStep h100 (by decide) (by decide)
      (br 5 6 32 .BNE) (by decide) (decode100 _ h100.ready.board)
      (lantern_store_size.retireBne _ _ h100.ready.agree h100.ready.board 5 6 (32) (by decide) (h100.ready.even (by decide) (by decide)))
      104 rfl rfl (by
        change (if decide (s100.reg 5 ≠ s100.reg 6) then ({s100 with pc := s100.pc + (32 : Addr)} : CPU) else cpuAdvance s100 4) = _
        simp only [decide_eq_true_eq,k100 5 (by decide),k96 5,k76 5 (by decide),v72,v100,ne_eq,six,hk',not_true_eq_false,not_false_eq_true,↓reduceIte]
        change cpuAdvance s100 4 = _
        have next : s100.pc + 4#64 = e.base + addr 104 := advanceAt h100.ready.pc 4
        unfold cpuAdvance;rw [next]) rfl
    exact Decided.prepend (w96.join w100) (attester ha he cur h104 ⟨(by rw [k104 9,k100 9 (by decide),c96.idx]),
      (by rw [k104 18,k100 18 (by decide),c96.ptr]),
      (by rw [k104 19,k100 19 (by decide),c96.rem]),
      (by rw [k104 20,k100 20 (by decide),c96.out])⟩ hk')
  have dest100 : s100.pc + (32 : Addr) = e.base + addr 132 := by rw [h100.ready.pc,BitVec.add_assoc];rfl
  obtain ⟨u132,s132,h132,w100,k132,_⟩ := jumpStep h100 (by decide) (by decide)
    (br 5 6 32 .BNE) (by decide) (decode100 _ h100.ready.board)
    (lantern_store_size.retireBne _ _ h100.ready.agree h100.ready.board 5 6 (32) (by decide) (h100.ready.even (by decide) (by decide)))
    132 rfl rfl (by
      change (if decide (s100.reg 5 ≠ s100.reg 6) then ({s100 with pc := s100.pc + (32 : Addr)} : CPU) else cpuAdvance s100 4) = _
      simp only [decide_eq_true_eq,k100 5 (by decide),k96 5,k76 5 (by decide),v72,v100,ne_eq,six,hk',not_true_eq_false,not_false_eq_true,↓reduceIte]
      rw [dest100]) rfl
  rw [ite_eq_right hk']
  exact ⟨_,_,by simpa [hit,hk,hk'] using h132,⟨(by rw [k132 9,k100 9 (by decide),c96.idx]),
    (by rw [k132 18,k100 18 (by decide),c96.ptr]),
    (by rw [k132 19,k100 19 (by decide),c96.rem]),
    (by rw [k132 20,k100 20 (by decide),c96.out])⟩,w96.join w100⟩

def trace (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Nat → List Record → List Event
  | _, [] => [quiet e 64,quiet e 156,quiet e 160]
  | p,z::rs => testEvents e m a p z ++
      if hit a.key z then [quiet e 164] else advanceEvents e p ++ trace e m a (p+stride z) rs

theorem scan (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p rs)
    (h64 : Live e a 64 u s) (c : Core s a p rs) :
    ∃ v t, Live e a 168 v t ∧ t.reg 20 = addr a.out ∧ t.reg 5 = addr (search a.key rs).toNat ∧
      Segment e u s v t (trace e m a p rs) := by
  induction rs generalizing p u s with
  | nil =>
    let s64 := s
    have zero : s64.reg 19 = 0 := c.rem
    have dest64 : s64.pc + (92 : Addr) = e.base + addr 156 := by rw [h64.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u156,s156,h156,w64,k156,_⟩ := jumpStep h64 (by decide) (by decide)
      (br 19 0 92 .BEQ) (by decide) (decode64 _ h64.ready.board)
      (ProduceInSlashing.retireBeq _ _ h64.ready.agree h64.ready.board 19 0 (92) (by decide) (h64.ready.even (by decide) (by decide)))
      156 rfl rfl (by
        change (if decide (s64.reg 19 = s64.reg 0) then ({s64 with pc := s64.pc + (92 : Addr)} : CPU) else cpuAdvance s64 4) = _
        simp only [decide_eq_true_eq,zeroReg,zero,↓reduceIte]
        rw [dest64]) rfl
    obtain ⟨u160,s160,h160,w156,v160,k160,_⟩ := writeReg h156 (by decide) (by decide)
      (addi 5 0 0) (by decide) (decode156 _ h156.ready.board)
      (lantern_store_size.retireAddi _ _ h156.ready.agree h156.ready.board 5 0 0)
      rfl rfl 5 (by decide) (0#64) rfl rfl
    have dest160 : s160.pc + (8 : Addr) = e.base + addr 168 := by rw [h160.ready.pc,BitVec.add_assoc];rfl
    obtain ⟨u168,s168,h168,w160,k168,_⟩ := jumpStep h160 (by decide) (by decide)
      (jump (8)) (by decide) (decode160 _ h160.ready.board)
      (ProduceInSlashing.retireJump _ _ h160.ready.agree h160.ready.board (8) (by decide) (h160.ready.even (by decide) (by decide)))
      168 rfl rfl (by
        change ({s160 with pc := s160.pc + (8 : Addr)} : CPU) = _
        rw [dest160]) rfl
    exact ⟨_,_,h168,by rw [k168 20,k160 20 (by decide),k156,c.out],
      by rw [k168 5,v160];rfl,(w64.join w156).join w160⟩
  | cons z rs ih =>
    obtain ⟨u164,s164,h164,cb,w⟩ := testOne ha he cur h64 c
    rw [trace]
    have eq : search a.key (z::rs) = (hit a.key z || search a.key rs) := by simp [search]
    cases ht : hit a.key z with
    | true =>
      rw [ht,ite_eq_left rfl] at h164
      rw [ite_eq_left rfl,eq,ht,Bool.true_or]
      obtain ⟨u168,s168,h168,w164,v168,k168,_⟩ := writeReg h164 (by decide) (by decide)
        (addi 5 0 1) (by decide) (decode164 _ h164.ready.board)
        (lantern_store_size.retireAddi _ _ h164.ready.agree h164.ready.board 5 0 1)
        rfl rfl 5 (by decide) (1#64) rfl rfl
      exact ⟨_,_,h168,(k168 20 (by decide)).trans cb.out,v168,w.join w164⟩
    | false =>
      rw [ht,ite_eq_right (by decide)] at h164
      rw [ite_eq_right (by decide),eq,ht,Bool.false_or]
      obtain ⟨_,_,hu,cu,w'⟩ := advance ha he cur h164 cb
      obtain ⟨_,_,hv,out,res,walk⟩ := ih cur.next hu cu
      exact ⟨_,_,hv,out,res,w.join (w'.join walk)⟩

end Lantern.Proofs.RISCV64.ProduceSlashed
