import LanternProofs.RISCV64.SeenFindKey.Probe

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenFindKey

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

theorem follow (hn : pos m a h ≠ 0)
    {s76 : CPU} {u76 : SailMachine} (b : Row e a m (slot m a h) 76 u76 s76)
    (reg : s76.reg 5 = addr (pos m a h)) :
    ∃ w t, Row e a m (slot m a h) 82 w t ∧ t.reg 14 = addr (item m a h) ∧
      ∀ l, Runs e m a w t l → Runs e m a u76 s76 (quiet e 76 :: quiet e 80 :: l) := by
  have H76 := b.live
  obtain ⟨u80,f76,H80⟩ := setReg (s := s76) H76 (by decide)
    (by cases a.preset <;> decide) i76 (by cases a.preset <;> decide) (decode76 _ _ H76.board)
    (retireSll _ _ H76.agree H76.board _ _ _) rfl 14 (addr (pos m a h) <<< (5 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s76 4) 14 (s76.reg 5 <<< (5 : Nat)) = _
      rw [reg])
    (ev := quiet e 76) (Event.mk.injEq .. |>.mpr ⟨H76.pc,H76.sp,rfl,rfl⟩)
  let s80 := cpuPut (cpuAdvance s76 4) 14 (addr (pos m a h) <<< (5 : Nat))
  obtain ⟨u82,f80,H82⟩ := setShort (s := s80) H80 (by decide)
    (by cases a.preset <;> decide) i80 (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retire80 _ _ H80.agree H80.board) rfl 14 (addr (item m a h)) (by decide) (by
      change cpuPut (cpuAdvance s80 2) 14 (s80.reg 14 + s80.reg 10) = _
      rw [item_eq hn,BitVec.add_comm]
      simp (config := {decide := true}) only [s80,putSelf,putOther,b.keys])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s82 := cpuPut (cpuAdvance s80 2) 14 (addr (item m a h))

  refine ⟨_,_,⟨H82,b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run => f76.pre (f80.pre run)⟩
  all_goals simp (config := {decide := true}) only [s82,s80,putOther,putSelf,
    b.key,b.out,b.ix,b.table,b.keys,b.mask]

theorem itemOk (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0) :
    Fits (item m a h) 32 ∧ item m a h % 8 = 0 ∧ RAMWindow (addr (item m a h)) 32 ∧
    ∀ q, Within (item m a h) 32 q → Readable a q := by
  have bound := he.itemBounds hn
  have fit := he.geom.extentFits
  unfold Fits at fit
  refine ⟨by unfold Fits;omega,?_,?_,?_⟩
  · have ha := he.geom.baseAligned
    have hk := he.geom.keysAligned
    unfold item row keys
    omega
  · rw [show item m a h = a.seen + (item m a h - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.1.offset (by omega)
  · intro q hq
    left;unfold Within at *;omega

def pairLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr) (i j : Nat) :=
  [readLog e i (a.key+j),readLog e (i+4) (item m a h+j),quiet e (i+8)]

attribute [local irreducible] u64At readLE in
set_option maxHeartbeats 300000 in
theorem checkWord82 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) 82 u s) (p : s.reg 14 = addr (item m a h)) :
    ∃ w t, Row e a m (slot m a h) (if same m a h 0 then 94 else 130) w t ∧
      t.reg 14 = addr (item m a h) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a h 82 0 ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u86,f82,H86⟩ := read ha H (by decide) (by cases a.preset <;> decide) 11 a.key 32 0
    (u64At m (a.key+0)) (by rw [b.mem]) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2.1 (fun _ => Or.inr) 5 (by decide) 0 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode82 _ _ H.board)
  let s86 := cpuPut (cpuAdvance s 4) 5 (addr (u64At m (a.key+0)))
  have ptr : s86.reg 14 = addr (item m a h) := by simp (config := {decide := true}) only [s86,putOther,p]
  obtain ⟨u90,f86,H90⟩ := read ha H86 (by decide) (by cases a.preset <;> decide) 14 (item m a h) 32 0
    (u64At m (item m a h+0)) (by change u64At s.mem _ = _;rw [b.mem]) fit (by omega)
    ram allow 16 (by decide) 0 (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode86 _ _ H86.board)
  let s90 := cpuPut (cpuAdvance s86 4) 16 (addr (u64At m (item m a h+0)))
  let idx := if same m a h 0 then 94 else 130
  have eq : s90.reg 5 = s90.reg 16 ↔ same m a h 0 := by
    simp (config := {decide := true}) only [s90,s86,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s90.pc = pcAt e 90 := H90.pc
  have cpu : cpuStep s90 i90 = {s90 with pc := pcAt e idx} := by
    change (if decide (s90.reg 5 ≠ s90.reg 16) then {s90 with pc := s90.pc + 40} else cpuAdvance s90 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a h 0 <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H90 (by decide) (by cases a.preset <;> decide) i90 (by cases a.preset <;> decide)
    (decode90 _ _ H90.board) (retire90 _ _ H90.agree H90.board
      (H90.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run => f82.pre (f86.pre (d.pre run))⟩
  all_goals change s90.reg _ = _;simp (config := {decide := true}) only
    [s90,s86,putOther,putSelf,p,b.key,b.out,b.ix,b.table,b.keys,b.mask]

attribute [local irreducible] u64At readLE in
set_option maxHeartbeats 300000 in
theorem checkWord94 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) 94 u s) (p : s.reg 14 = addr (item m a h)) :
    ∃ w t, Row e a m (slot m a h) (if same m a h 8 then 106 else 130) w t ∧
      t.reg 14 = addr (item m a h) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a h 94 8 ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u98,f94,H98⟩ := read ha H (by decide) (by cases a.preset <;> decide) 11 a.key 32 8
    (u64At m (a.key+8)) (by rw [b.mem]) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2.1 (fun _ => Or.inr) 5 (by decide) 8 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode94 _ _ H.board)
  let s98 := cpuPut (cpuAdvance s 4) 5 (addr (u64At m (a.key+8)))
  have ptr : s98.reg 14 = addr (item m a h) := by simp (config := {decide := true}) only [s98,putOther,p]
  obtain ⟨u102,f98,H102⟩ := read ha H98 (by decide) (by cases a.preset <;> decide) 14 (item m a h) 32 8
    (u64At m (item m a h+8)) (by change u64At s.mem _ = _;rw [b.mem]) fit (by omega)
    ram allow 16 (by decide) 8 (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode98 _ _ H98.board)
  let s102 := cpuPut (cpuAdvance s98 4) 16 (addr (u64At m (item m a h+8)))
  let idx := if same m a h 8 then 106 else 130
  have eq : s102.reg 5 = s102.reg 16 ↔ same m a h 8 := by
    simp (config := {decide := true}) only [s102,s98,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s102.pc = pcAt e 102 := H102.pc
  have cpu : cpuStep s102 i102 = {s102 with pc := pcAt e idx} := by
    change (if decide (s102.reg 5 ≠ s102.reg 16) then {s102 with pc := s102.pc + 28} else cpuAdvance s102 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a h 8 <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H102 (by decide) (by cases a.preset <;> decide) i102 (by cases a.preset <;> decide)
    (decode102 _ _ H102.board) (retire102 _ _ H102.agree H102.board
      (H102.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run => f94.pre (f98.pre (d.pre run))⟩
  all_goals change s102.reg _ = _;simp (config := {decide := true}) only
    [s102,s98,putOther,putSelf,p,b.key,b.out,b.ix,b.table,b.keys,b.mask]

attribute [local irreducible] u64At readLE in
set_option maxHeartbeats 300000 in
theorem checkWord106 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) 106 u s) (p : s.reg 14 = addr (item m a h)) :
    ∃ w t, Row e a m (slot m a h) (if same m a h 16 then 118 else 130) w t ∧
      t.reg 14 = addr (item m a h) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a h 106 16 ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u110,f106,H110⟩ := read ha H (by decide) (by cases a.preset <;> decide) 11 a.key 32 16
    (u64At m (a.key+16)) (by rw [b.mem]) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2.1 (fun _ => Or.inr) 5 (by decide) 16 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode106 _ _ H.board)
  let s110 := cpuPut (cpuAdvance s 4) 5 (addr (u64At m (a.key+16)))
  have ptr : s110.reg 14 = addr (item m a h) := by simp (config := {decide := true}) only [s110,putOther,p]
  obtain ⟨u114,f110,H114⟩ := read ha H110 (by decide) (by cases a.preset <;> decide) 14 (item m a h) 32 16
    (u64At m (item m a h+16)) (by change u64At s.mem _ = _;rw [b.mem]) fit (by omega)
    ram allow 16 (by decide) 16 (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode110 _ _ H110.board)
  let s114 := cpuPut (cpuAdvance s110 4) 16 (addr (u64At m (item m a h+16)))
  let idx := if same m a h 16 then 118 else 130
  have eq : s114.reg 5 = s114.reg 16 ↔ same m a h 16 := by
    simp (config := {decide := true}) only [s114,s110,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s114.pc = pcAt e 114 := H114.pc
  have cpu : cpuStep s114 i114 = {s114 with pc := pcAt e idx} := by
    change (if decide (s114.reg 5 ≠ s114.reg 16) then {s114 with pc := s114.pc + 16} else cpuAdvance s114 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a h 16 <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H114 (by decide) (by cases a.preset <;> decide) i114 (by cases a.preset <;> decide)
    (decode114 _ _ H114.board) (retire114 _ _ H114.agree H114.board
      (H114.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run => f106.pre (f110.pre (d.pre run))⟩
  all_goals change s114.reg _ = _;simp (config := {decide := true}) only
    [s114,s110,putOther,putSelf,p,b.key,b.out,b.ix,b.table,b.keys,b.mask]

attribute [local irreducible] u64At readLE in
set_option maxHeartbeats 300000 in
theorem checkWord118 (he : Entry .find m a) (ha : admitted e m a) (hn : pos m a h ≠ 0)
    (b : Row e a m (slot m a h) 118 u s) (p : s.reg 14 = addr (item m a h)) :
    ∃ w t, Row e a m (slot m a h) (if same m a h 24 then 138 else 130) w t ∧
      t.reg 14 = addr (item m a h) ∧
      ∀ l, Runs e m a w t l → Runs e m a u s (pairLog e m a h 118 24 ++ l) := by
  obtain ⟨fit,al,ram,allow⟩ := itemOk he ha hn
  have H := b.live
  obtain ⟨u122,f118,H122⟩ := read ha H (by decide) (by cases a.preset <;> decide) 11 a.key 32 24
    (u64At m (a.key+24)) (by rw [b.mem]) he.keyFit (by have := he.keyAligned;omega)
    ha.2.2.2.1 (fun _ => Or.inr) 5 (by decide) 24 (by rw [b.key];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode118 _ _ H.board)
  let s122 := cpuPut (cpuAdvance s 4) 5 (addr (u64At m (a.key+24)))
  have ptr : s122.reg 14 = addr (item m a h) := by simp (config := {decide := true}) only [s122,putOther,p]
  obtain ⟨u126,f122,H126⟩ := read ha H122 (by decide) (by cases a.preset <;> decide) 14 (item m a h) 32 24
    (u64At m (item m a h+24)) (by change u64At s.mem _ = _;rw [b.mem]) fit (by omega)
    ram allow 16 (by decide) 24 (by rw [ptr];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode122 _ _ H122.board)
  let s126 := cpuPut (cpuAdvance s122 4) 16 (addr (u64At m (item m a h+24)))
  let idx := if same m a h 24 then 138 else 130
  have eq : s126.reg 5 = s126.reg 16 ↔ same m a h 24 := by
    simp (config := {decide := true}) only [s126,s122,putOther,putSelf]
    rw [← BitVec.toNat_inj,SeenProbe.word,SeenProbe.word,same]
  have pc : s126.pc = pcAt e 126 := H126.pc
  have cpu : cpuStep s126 i126 = {s126 with pc := pcAt e idx} := by
    change (if decide (s126.reg 5 = s126.reg 16) then {s126 with pc := s126.pc + 12} else cpuAdvance s126 4) = _
    simp only [decide_eq_true_eq,ne_eq,eq,idx,pcAt,cpuAdvance,pc]
    by_cases hit : same m a h 24 <;> simp only [hit,not_true_eq_false,not_false_eq_true,↓reduceIte,BitVec.add_assoc] <;> rfl
  obtain ⟨w,d,H'⟩ := branch H126 (by decide) (by cases a.preset <;> decide) i126 (by cases a.preset <;> decide)
    (decode126 _ _ H126.board) (retire126 _ _ H126.agree H126.board
      (H126.even (by decide) (by cases a.preset <;> decide))) rfl idx cpu rfl
  refine ⟨w,_,⟨H',b.mem,?_,?_,?_,?_,?_,?_⟩,?_,fun _ run => f118.pre (f122.pre (d.pre run))⟩
  all_goals change s126.reg _ = _;simp (config := {decide := true}) only
    [s126,s122,putOther,putSelf,p,b.key,b.out,b.ix,b.table,b.keys,b.mask]

end Lantern.Proofs.RISCV64.SeenFindKey
