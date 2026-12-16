import LanternProofs.RISCV64.SeenAddKey.Publish

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddKey

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

structure Copying (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr)
    (i j : Nat) (u : SailMachine) (s : CPU) : Prop where
  live : Ready e a.preset i u s
  copy : Copy m a s.mem j
  seen : s.reg 10 = addr a.seen
  key : s.reg 11 = addr a.key
  ptr : s.reg 14 = addr (cell m a h)
  count : s.reg 6 = addr (SeenProbe.count m a)
  out : s.reg 13 = addr (dest m a)

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [readLog e i (a.key+j),writeLog e (i+4) (dest m a+j)]

theorem destRam (he : Entry .add m a) (ha : admitted e m a) :
    RAMWindow (addr (dest m a)) 32 := by
  have := he.destBounds
  rw [show dest m a = a.seen + (dest m a - a.seen) by omega,addr,BitVec.ofNat_add]
  exact ha.2.2.1.offset (by omega)

attribute [local irreducible] u64At readLE in
theorem copyWord88 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h 88 0 u s) :
    ∃ w t, Copying e m a h 96 8 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 88 0 ++ l) := by
  have H := b.live
  have le : 0+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+0) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.key 32 0 x ((b.copy.source he le).trans val) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2 (fun _ => Or.inr) 5 le 0 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode88 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr x)
  have ptr : t.reg 13 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.out]
  have value : t.reg 5 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+0)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    5 13 0 (dest m a+0) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode92 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+0)) (addr x)}
  have ww : Write s.mem (dest m a+0) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,
    b.seen,b.key,b.ptr,b.count,b.out]

attribute [local irreducible] u64At readLE in
theorem copyWord96 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h 96 8 u s) :
    ∃ w t, Copying e m a h 104 16 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 96 8 ++ l) := by
  have H := b.live
  have le : 8+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+8) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.key 32 8 x ((b.copy.source he le).trans val) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2 (fun _ => Or.inr) 5 le 8 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode96 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr x)
  have ptr : t.reg 13 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.out]
  have value : t.reg 5 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+8)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    5 13 8 (dest m a+8) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode100 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+8)) (addr x)}
  have ww : Write s.mem (dest m a+8) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,
    b.seen,b.key,b.ptr,b.count,b.out]

attribute [local irreducible] u64At readLE in
theorem copyWord104 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h 104 16 u s) :
    ∃ w t, Copying e m a h 112 24 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 104 16 ++ l) := by
  have H := b.live
  have le : 16+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+16) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.key 32 16 x ((b.copy.source he le).trans val) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2 (fun _ => Or.inr) 5 le 16 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode104 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr x)
  have ptr : t.reg 13 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.out]
  have value : t.reg 5 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+16)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    5 13 16 (dest m a+16) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode108 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+16)) (addr x)}
  have ww : Write s.mem (dest m a+16) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,
    b.seen,b.key,b.ptr,b.count,b.out]

attribute [local irreducible] u64At readLE in
theorem copyWord112 (he : Entry .add m a) (ha : admitted e m a)
    (b : Copying e m a h 112 24 u s) :
    ∃ w t, Copying e m a h 120 32 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 112 24 ++ l) := by
  have H := b.live
  have le : 24+8 ≤ 32 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (a.key+24) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.key 32 24 x ((b.copy.source he le).trans val) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2 (fun _ => Or.inr) 5 le 24 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode112 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 5 (addr x)
  have ptr : t.reg 13 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.out]
  have value : t.reg 5 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+24)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    5 13 24 (dest m a+24) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode116 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+24)) (addr x)}
  have ww : Write s.mem (dest m a+24) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) le ww,?_,?_,?_,?_,?_⟩,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,
    b.seen,b.key,b.ptr,b.count,b.out]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pairLog e m a 88 0 ++
    pairLog e m a 96 8 ++
    pairLog e m a 104 16 ++
    pairLog e m a 112 24

theorem copyAll (he : Entry .add m a) (ha : admitted e m a) (b : Copying e m a h 88 0 u s) :
    ∃ w t, Copying e m a h 120 32 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (copyLog e m a ++ l) := by
  obtain ⟨_,_,b,f0⟩ := copyWord88 he ha b
  obtain ⟨_,_,b,f1⟩ := copyWord96 he ha b
  obtain ⟨_,_,b,f2⟩ := copyWord104 he ha b
  obtain ⟨_,_,b,f3⟩ := copyWord112 he ha b

  exact ⟨_,_,b,fun _ walk => f0 _ (f1 _ (f2 _ (f3 _ walk)))⟩

end Lantern.Proofs.RISCV64.SeenAddKey
