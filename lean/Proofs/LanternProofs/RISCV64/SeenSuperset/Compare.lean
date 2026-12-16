import LanternProofs.RISCV64.SeenSuperset.Prepare

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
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

theorem itemOk (he : Entry m a) (ha : admitted e m a) (hn : n < count m a) :
    Fits (row m a n) 320 ∧ row m a n % 8 = 0 ∧ RAMWindow (addr (row m a n)) 320 ∧
    ∀ q, Within (row m a n) 320 q → Readable a q := by
  have bound := he.rowBounds hn
  refine ⟨by unfold Fits;omega,?_,?_,?_⟩
  · have ha := he.geom.baseAligned
    have hk := he.geom.bitsAligned
    unfold row table
    omega
  · rw [show row m a n = a.seen + (row m a n - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.1.offset (by omega)
  · intro q hq
    left;unfold Within at *;omega

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (n i j p : Nat) :=
  [readLog e i (row m a n+j),readLog e (i+4) p,quiet e (i+8)]

attribute [local irreducible] u64At readLE in
theorem checkWord14 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 14 u s) :
    ∃ w t, Row e a m n (if same m a n 0 (a.selector+0) then 26 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 14 0 (a.selector+0) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u18,f14,H18⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 0
    (u64At m (row m a n+0)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 0 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode14 _ _ H.board)
  let s18 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+0)))
  have ptr : s18.reg 11 = addr a.selector := by simp (config := {decide := true}) only [s18,putOther,b.sel]
  obtain ⟨u22,f18,H22⟩ := read ha H18 (by decide) (by cases a.preset <;> decide) 11 a.selector 32 0
    (u64At m (a.selector+0)) (by change u64At s.mem _ = _;rw [b.mem]) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 29 (by decide) 0
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode18 _ _ H18.board)
  let s22 := cpuPut (cpuAdvance s18 4) 29 (addr (u64At m (a.selector+0)))
  let idx := if same m a n 0 (a.selector+0) then 26 else 158
  have eq : s22.reg 28 = s22.reg 29 ↔ same m a n 0 (a.selector+0) := by
    simp (config := {decide := true}) only [s22,s18,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s22.pc = pcAt e 22 := H22.pc
  have cpu : cpuStep s22 i22 = {s22 with pc := pcAt e idx} := by
    change (if decide (s22.reg 28 ≠ s22.reg 29) then {s22 with pc := s22.pc + 136} else cpuAdvance s22 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 0 (a.selector+0) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H22 (by decide) (by cases a.preset <;> decide) i22 (by cases a.preset <;> decide)
    (decode22 _ _ H22.board) (retire22 _ _ H22.agree H22.board
      (H22.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f14.pre (f18.pre (d.pre run))⟩
  all_goals change s22.reg _ = _;simp (config := {decide := true}) only
    [s22,s18,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord26 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 26 u s) :
    ∃ w t, Row e a m n (if same m a n 40 (a.selector+8) then 38 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 26 40 (a.selector+8) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u30,f26,H30⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 40
    (u64At m (row m a n+40)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 40 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode26 _ _ H.board)
  let s30 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+40)))
  have ptr : s30.reg 11 = addr a.selector := by simp (config := {decide := true}) only [s30,putOther,b.sel]
  obtain ⟨u34,f30,H34⟩ := read ha H30 (by decide) (by cases a.preset <;> decide) 11 a.selector 32 8
    (u64At m (a.selector+8)) (by change u64At s.mem _ = _;rw [b.mem]) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 29 (by decide) 8
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode30 _ _ H30.board)
  let s34 := cpuPut (cpuAdvance s30 4) 29 (addr (u64At m (a.selector+8)))
  let idx := if same m a n 40 (a.selector+8) then 38 else 158
  have eq : s34.reg 28 = s34.reg 29 ↔ same m a n 40 (a.selector+8) := by
    simp (config := {decide := true}) only [s34,s30,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s34.pc = pcAt e 34 := H34.pc
  have cpu : cpuStep s34 i34 = {s34 with pc := pcAt e idx} := by
    change (if decide (s34.reg 28 ≠ s34.reg 29) then {s34 with pc := s34.pc + 124} else cpuAdvance s34 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 40 (a.selector+8) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H34 (by decide) (by cases a.preset <;> decide) i34 (by cases a.preset <;> decide)
    (decode34 _ _ H34.board) (retire34 _ _ H34.agree H34.board
      (H34.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f26.pre (f30.pre (d.pre run))⟩
  all_goals change s34.reg _ = _;simp (config := {decide := true}) only
    [s34,s30,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord38 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 38 u s) :
    ∃ w t, Row e a m n (if same m a n 48 (a.selector+16) then 50 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 38 48 (a.selector+16) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u42,f38,H42⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 48
    (u64At m (row m a n+48)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 48 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode38 _ _ H.board)
  let s42 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+48)))
  have ptr : s42.reg 11 = addr a.selector := by simp (config := {decide := true}) only [s42,putOther,b.sel]
  obtain ⟨u46,f42,H46⟩ := read ha H42 (by decide) (by cases a.preset <;> decide) 11 a.selector 32 16
    (u64At m (a.selector+16)) (by change u64At s.mem _ = _;rw [b.mem]) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 29 (by decide) 16
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode42 _ _ H42.board)
  let s46 := cpuPut (cpuAdvance s42 4) 29 (addr (u64At m (a.selector+16)))
  let idx := if same m a n 48 (a.selector+16) then 50 else 158
  have eq : s46.reg 28 = s46.reg 29 ↔ same m a n 48 (a.selector+16) := by
    simp (config := {decide := true}) only [s46,s42,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s46.pc = pcAt e 46 := H46.pc
  have cpu : cpuStep s46 i46 = {s46 with pc := pcAt e idx} := by
    change (if decide (s46.reg 28 ≠ s46.reg 29) then {s46 with pc := s46.pc + 112} else cpuAdvance s46 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 48 (a.selector+16) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H46 (by decide) (by cases a.preset <;> decide) i46 (by cases a.preset <;> decide)
    (decode46 _ _ H46.board) (retire46 _ _ H46.agree H46.board
      (H46.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f38.pre (f42.pre (d.pre run))⟩
  all_goals change s46.reg _ = _;simp (config := {decide := true}) only
    [s46,s42,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord50 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 50 u s) :
    ∃ w t, Row e a m n (if same m a n 56 (a.selector+24) then 62 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 50 56 (a.selector+24) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u54,f50,H54⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 56
    (u64At m (row m a n+56)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 56 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode50 _ _ H.board)
  let s54 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+56)))
  have ptr : s54.reg 11 = addr a.selector := by simp (config := {decide := true}) only [s54,putOther,b.sel]
  obtain ⟨u58,f54,H58⟩ := read ha H54 (by decide) (by cases a.preset <;> decide) 11 a.selector 32 24
    (u64At m (a.selector+24)) (by change u64At s.mem _ = _;rw [b.mem]) he.selFit (by have := he.selAlign;omega)
    ha.2.2.2.1 (fun _ q => Or.inr (Or.inl q)) 29 (by decide) 24
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode54 _ _ H54.board)
  let s58 := cpuPut (cpuAdvance s54 4) 29 (addr (u64At m (a.selector+24)))
  let idx := if same m a n 56 (a.selector+24) then 62 else 158
  have eq : s58.reg 28 = s58.reg 29 ↔ same m a n 56 (a.selector+24) := by
    simp (config := {decide := true}) only [s58,s54,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s58.pc = pcAt e 58 := H58.pc
  have cpu : cpuStep s58 i58 = {s58 with pc := pcAt e idx} := by
    change (if decide (s58.reg 28 ≠ s58.reg 29) then {s58 with pc := s58.pc + 100} else cpuAdvance s58 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 56 (a.selector+24) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H58 (by decide) (by cases a.preset <;> decide) i58 (by cases a.preset <;> decide)
    (decode58 _ _ H58.board) (retire58 _ _ H58.agree H58.board
      (H58.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f50.pre (f54.pre (d.pre run))⟩
  all_goals change s58.reg _ = _;simp (config := {decide := true}) only
    [s58,s54,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord62 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 62 u s) :
    ∃ w t, Row e a m n (if same m a n 8 (a.root+0) then 74 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 62 8 (a.root+0) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u66,f62,H66⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 8
    (u64At m (row m a n+8)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 8 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode62 _ _ H.board)
  let s66 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+8)))
  have ptr : s66.reg 12 = addr a.root := by simp (config := {decide := true}) only [s66,putOther,b.root]
  obtain ⟨u70,f66,H70⟩ := read ha H66 (by decide) (by cases a.preset <;> decide) 12 a.root 32 0
    (u64At m (a.root+0)) (by change u64At s.mem _ = _;rw [b.mem]) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 29 (by decide) 0
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode66 _ _ H66.board)
  let s70 := cpuPut (cpuAdvance s66 4) 29 (addr (u64At m (a.root+0)))
  let idx := if same m a n 8 (a.root+0) then 74 else 158
  have eq : s70.reg 28 = s70.reg 29 ↔ same m a n 8 (a.root+0) := by
    simp (config := {decide := true}) only [s70,s66,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s70.pc = pcAt e 70 := H70.pc
  have cpu : cpuStep s70 i70 = {s70 with pc := pcAt e idx} := by
    change (if decide (s70.reg 28 ≠ s70.reg 29) then {s70 with pc := s70.pc + 88} else cpuAdvance s70 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 8 (a.root+0) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H70 (by decide) (by cases a.preset <;> decide) i70 (by cases a.preset <;> decide)
    (decode70 _ _ H70.board) (retire70 _ _ H70.agree H70.board
      (H70.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f62.pre (f66.pre (d.pre run))⟩
  all_goals change s70.reg _ = _;simp (config := {decide := true}) only
    [s70,s66,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord74 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 74 u s) :
    ∃ w t, Row e a m n (if same m a n 16 (a.root+8) then 86 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 74 16 (a.root+8) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u78,f74,H78⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 16
    (u64At m (row m a n+16)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 16 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode74 _ _ H.board)
  let s78 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+16)))
  have ptr : s78.reg 12 = addr a.root := by simp (config := {decide := true}) only [s78,putOther,b.root]
  obtain ⟨u82,f78,H82⟩ := read ha H78 (by decide) (by cases a.preset <;> decide) 12 a.root 32 8
    (u64At m (a.root+8)) (by change u64At s.mem _ = _;rw [b.mem]) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 29 (by decide) 8
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode78 _ _ H78.board)
  let s82 := cpuPut (cpuAdvance s78 4) 29 (addr (u64At m (a.root+8)))
  let idx := if same m a n 16 (a.root+8) then 86 else 158
  have eq : s82.reg 28 = s82.reg 29 ↔ same m a n 16 (a.root+8) := by
    simp (config := {decide := true}) only [s82,s78,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s82.pc = pcAt e 82 := H82.pc
  have cpu : cpuStep s82 i82 = {s82 with pc := pcAt e idx} := by
    change (if decide (s82.reg 28 ≠ s82.reg 29) then {s82 with pc := s82.pc + 76} else cpuAdvance s82 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 16 (a.root+8) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H82 (by decide) (by cases a.preset <;> decide) i82 (by cases a.preset <;> decide)
    (decode82 _ _ H82.board) (retire82 _ _ H82.agree H82.board
      (H82.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f74.pre (f78.pre (d.pre run))⟩
  all_goals change s82.reg _ = _;simp (config := {decide := true}) only
    [s82,s78,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord86 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 86 u s) :
    ∃ w t, Row e a m n (if same m a n 24 (a.root+16) then 98 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 86 24 (a.root+16) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u90,f86,H90⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 24
    (u64At m (row m a n+24)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 24 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode86 _ _ H.board)
  let s90 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+24)))
  have ptr : s90.reg 12 = addr a.root := by simp (config := {decide := true}) only [s90,putOther,b.root]
  obtain ⟨u94,f90,H94⟩ := read ha H90 (by decide) (by cases a.preset <;> decide) 12 a.root 32 16
    (u64At m (a.root+16)) (by change u64At s.mem _ = _;rw [b.mem]) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 29 (by decide) 16
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode90 _ _ H90.board)
  let s94 := cpuPut (cpuAdvance s90 4) 29 (addr (u64At m (a.root+16)))
  let idx := if same m a n 24 (a.root+16) then 98 else 158
  have eq : s94.reg 28 = s94.reg 29 ↔ same m a n 24 (a.root+16) := by
    simp (config := {decide := true}) only [s94,s90,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s94.pc = pcAt e 94 := H94.pc
  have cpu : cpuStep s94 i94 = {s94 with pc := pcAt e idx} := by
    change (if decide (s94.reg 28 ≠ s94.reg 29) then {s94 with pc := s94.pc + 64} else cpuAdvance s94 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 24 (a.root+16) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H94 (by decide) (by cases a.preset <;> decide) i94 (by cases a.preset <;> decide)
    (decode94 _ _ H94.board) (retire94 _ _ H94.agree H94.board
      (H94.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f86.pre (f90.pre (d.pre run))⟩
  all_goals change s94.reg _ = _;simp (config := {decide := true}) only
    [s94,s90,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

attribute [local irreducible] u64At readLE in
theorem checkWord98 (he : Entry m a) (ha : admitted e m a) (hn : n < count m a)
    (b : Row e a m n 98 u s) :
    ∃ w t, Row e a m n (if same m a n 32 (a.root+24) then 110 else 158) w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a n 98 32 (a.root+24) ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u102,f98,H102⟩ := read ha H (by decide) (by cases a.preset <;> decide) 5 (row m a n) 320 32
    (u64At m (row m a n+32)) (by rw [b.mem]) fit (by omega)
    ram allow 28 (by decide) 32 (by rw [b.ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode98 _ _ H.board)
  let s102 := cpuPut (cpuAdvance s 4) 28 (addr (u64At m (row m a n+32)))
  have ptr : s102.reg 12 = addr a.root := by simp (config := {decide := true}) only [s102,putOther,b.root]
  obtain ⟨u106,f102,H106⟩ := read ha H102 (by decide) (by cases a.preset <;> decide) 12 a.root 32 24
    (u64At m (a.root+24)) (by change u64At s.mem _ = _;rw [b.mem]) he.rootFit (by have := he.rootAlign;omega)
    ha.2.2.2.2.1 (fun _ q => Or.inr (Or.inr (Or.inl q))) 29 (by decide) 24
    (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode102 _ _ H102.board)
  let s106 := cpuPut (cpuAdvance s102 4) 29 (addr (u64At m (a.root+24)))
  let idx := if same m a n 32 (a.root+24) then 110 else 158
  have eq : s106.reg 28 = s106.reg 29 ↔ same m a n 32 (a.root+24) := by
    simp (config := {decide := true}) only [s106,s102,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s106.pc = pcAt e 106 := H106.pc
  have cpu : cpuStep s106 i106 = {s106 with pc := pcAt e idx} := by
    change (if decide (s106.reg 28 ≠ s106.reg 29) then {s106 with pc := s106.pc + 52} else cpuAdvance s106 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a n 32 (a.root+24) <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H106 (by decide) (by cases a.preset <;> decide) i106 (by cases a.preset <;> decide)
    (decode106 _ _ H106.board) (retire106 _ _ H106.agree H106.board
      (H106.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,fun _ run => f98.pre (f102.pre (d.pre run))⟩
  all_goals change s106.reg _ = _;simp (config := {decide := true}) only
    [s106,s102,putOther,putSelf,b.ptr,b.rem,b.sel,b.root,b.bits,b.out]

end Lantern.Proofs.RISCV64.SeenSuperset
