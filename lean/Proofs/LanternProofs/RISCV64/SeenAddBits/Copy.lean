import LanternProofs.RISCV64.SeenAddBits.Prepare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i j : Nat) :=
  [readLog e i (source a j),writeLog e (i+4) (dest m a+j)]

theorem destRam (he : Entry m a) (ha : admitted e m a) :
    RAMWindow (addr (dest m a)) 320 := by
  have := he.destBounds
  rw [show dest m a = a.seen + (dest m a - a.seen) by omega,addr,BitVec.ofNat_add]
  exact ha.2.2.1.offset (by omega)

attribute [local irreducible] u64At readLE in
theorem copyWord26 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 26 0 u s) :
    ∃ w t, Moving e m a 34 8 w t ∧ t.reg 7 = addr (u64At m (source a 0)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 26 0 ++ l) := by
  have H := b.live
  have le : 0+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 0) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.selector 32 0 x ((b.copy.read he (by decide) (by decide)).trans val) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 7 (by decide) 0 (by rw [b.sel];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode26 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+0)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 0 (dest m a+0) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode30 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+0)) (addr x)}
  have ww : Write s.mem (dest m a+0) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord34 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 34 8 u s) :
    ∃ w t, Moving e m a 42 16 w t ∧ t.reg 7 = addr (u64At m (source a 8)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 34 8 ++ l) := by
  have H := b.live
  have le : 8+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 8) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    12 a.root 32 0 x ((b.copy.read he (by decide) (by decide)).trans val) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 7 (by decide) 0 (by rw [b.root];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode34 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+8)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 8 (dest m a+8) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode38 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+8)) (addr x)}
  have ww : Write s.mem (dest m a+8) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord42 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 42 16 u s) :
    ∃ w t, Moving e m a 50 24 w t ∧ t.reg 7 = addr (u64At m (source a 16)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 42 16 ++ l) := by
  have H := b.live
  have le : 16+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 16) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    12 a.root 32 8 x ((b.copy.read he (by decide) (by decide)).trans val) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 7 (by decide) 8 (by rw [b.root];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode42 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+16)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 16 (dest m a+16) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode46 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+16)) (addr x)}
  have ww : Write s.mem (dest m a+16) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord50 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 50 24 u s) :
    ∃ w t, Moving e m a 58 32 w t ∧ t.reg 7 = addr (u64At m (source a 24)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 50 24 ++ l) := by
  have H := b.live
  have le : 24+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 24) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    12 a.root 32 16 x ((b.copy.read he (by decide) (by decide)).trans val) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 7 (by decide) 16 (by rw [b.root];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode50 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+24)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 24 (dest m a+24) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode54 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+24)) (addr x)}
  have ww : Write s.mem (dest m a+24) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord58 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 58 32 u s) :
    ∃ w t, Moving e m a 66 40 w t ∧ t.reg 7 = addr (u64At m (source a 32)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 58 32 ++ l) := by
  have H := b.live
  have le : 32+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 32) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    12 a.root 32 24 x ((b.copy.read he (by decide) (by decide)).trans val) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 7 (by decide) 24 (by rw [b.root];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode58 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+32)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 32 (dest m a+32) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode62 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+32)) (addr x)}
  have ww : Write s.mem (dest m a+32) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord66 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 66 40 u s) :
    ∃ w t, Moving e m a 74 48 w t ∧ t.reg 7 = addr (u64At m (source a 40)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 66 40 ++ l) := by
  have H := b.live
  have le : 40+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 40) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.selector 32 8 x ((b.copy.read he (by decide) (by decide)).trans val) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 7 (by decide) 8 (by rw [b.sel];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode66 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+40)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 40 (dest m a+40) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode70 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+40)) (addr x)}
  have ww : Write s.mem (dest m a+40) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord74 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 74 48 u s) :
    ∃ w t, Moving e m a 82 56 w t ∧ t.reg 7 = addr (u64At m (source a 48)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 74 48 ++ l) := by
  have H := b.live
  have le : 48+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 48) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.selector 32 16 x ((b.copy.read he (by decide) (by decide)).trans val) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 7 (by decide) 16 (by rw [b.sel];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode74 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+48)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 48 (dest m a+48) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode78 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+48)) (addr x)}
  have ww : Write s.mem (dest m a+48) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

attribute [local irreducible] u64At readLE in
theorem copyWord82 (he : Entry m a) (ha : admitted e m a)
    (b : Moving e m a 82 56 u s) :
    ∃ w t, Moving e m a 90 64 w t ∧ t.reg 7 = addr (u64At m (source a 56)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a 82 56 ++ l) := by
  have H := b.live
  have le : 56+8 ≤ 320 := by decide
  obtain ⟨x,val⟩ : ∃ x, u64At m (source a 56) = x := ⟨_,rfl⟩
  obtain ⟨v,f,J⟩ := read ha H (by decide) (by cases a.preset <;> decide)
    11 a.selector 32 24 x ((b.copy.read he (by decide) (by decide)).trans val) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 7 (by decide) 24 (by rw [b.sel];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode82 _ _ H.board)
  let t := cpuPut (cpuAdvance s 4) 7 (addr x)
  have ptr : t.reg 5 = addr (dest m a) := by simp (config := {decide := true}) only [t,putOther,b.ptr]
  have value : t.reg 7 = addr x := by simp (config := {decide := true}) only [t,putSelf]
  have ram : RAMWindow (addr (dest m a+56)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact (destRam he ha).offset le
  obtain ⟨w,g,K,wr⟩ := write ha J (by decide) (by cases a.preset <;> decide)
    7 5 56 (dest m a+56) x (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl) value
    (he.destWord le) (by have := he.destAligned;omega) ram (by rw [← val];exact SeenSize.u64At_lt _ _)
    (fun _ => he.destByte le) (by cases a.preset <;> decide) (decode86 _ _ J.board)
  let z := {cpuAdvance t 4 with mem := store64Mem t.mem (addr (dest m a+56)) (addr x)}
  have ww : Write s.mem (dest m a+56) x z.mem := wr
  rw [← val] at ww
  refine ⟨w,z,⟨K,b.copy.extend he (by decide) (by decide) ww,?_,?_,?_,ptr⟩,by rw [val];exact value,fun _ run => f.pre (g.pre run)⟩
  all_goals change t.reg _ = _;simp (config := {decide := true}) only [t,putOther,b.sel,b.root,b.bits]

def copyLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  pairLog e m a 26 0 ++
  pairLog e m a 34 8 ++
  pairLog e m a 42 16 ++
  pairLog e m a 50 24 ++
  pairLog e m a 58 32 ++
  pairLog e m a 66 40 ++
  pairLog e m a 74 48 ++
  pairLog e m a 82 56

theorem copyAll (he : Entry m a) (ha : admitted e m a) (b0 : Moving e m a 26 0 u s) :
    ∃ w t, Moving e m a 90 64 w t ∧ t.reg 7 = addr (u64At m (a.selector+24)) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (copyLog e m a ++ l) := by
  obtain ⟨u1,s1,b1,_,f0⟩ := copyWord26 he ha b0
  obtain ⟨u2,s2,b2,_,f1⟩ := copyWord34 he ha b1
  obtain ⟨u3,s3,b3,_,f2⟩ := copyWord42 he ha b2
  obtain ⟨u4,s4,b4,_,f3⟩ := copyWord50 he ha b3
  obtain ⟨u5,s5,b5,_,f4⟩ := copyWord58 he ha b4
  obtain ⟨u6,s6,b6,_,f5⟩ := copyWord66 he ha b5
  obtain ⟨u7,s7,b7,_,f6⟩ := copyWord74 he ha b6
  obtain ⟨u8,s8,b8,v,f7⟩ := copyWord82 he ha b7
  exact ⟨u8,s8,b8,v,fun _ walk => f0 _ (f1 _ (f2 _ (f3 _ (f4 _ (f5 _ (f6 _ (f7 _ (walk))))))))⟩

end Lantern.Proofs.RISCV64.SeenAddBits
