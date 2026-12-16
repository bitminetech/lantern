import LanternProofs.SeenRows
import LanternProofs.RISCV64.SeenIndex.Keys

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenIndex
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

variable {l : Layout} {T : Index}
structure Cursor (e : Env) (a : Args) (l : Layout) (i : Nat) (h : Addr) (u : SailMachine) (s : CPU) (k : Nat) : Prop where
  live : Ready e a.preset k u s
  mask : s.reg 11 = l.mask
  tab : s.reg 12 = addr l.table
  ptr : s.reg 13 = addr (l.row i)
  lim : s.reg 14 = addr l.count
  num : s.reg 15 = addr (i+1)
  mul : s.reg 17 = 0xffffffff9e3779b1#64
  ix : s.reg 16 = h


def digestLog (e : Env) (l : Layout) (i : Nat) :=
  [quiet e 48,
   readLog e 50 (l.row i+0),
   readLog e 54 (l.row i+24),
   quiet e 58,
   quiet e 62,
   readLog e 64 (l.row i+16),
   quiet e 68,
   quiet e 72,
   readLog e 74 (l.row i+8),
   quiet e 78,
   quiet e 82,
   quiet e 84,
   quiet e 88]

attribute [local irreducible] u64At readLE in
theorem digestHead (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s48 : CPU} (b : Row e a l i u s48 48) (c : Installed m l s48.mem T) :
    ∃ v t, Cursor e a l i ((addr (u64At m (l.row i)) * 0xffffffff9e3779b1#64 + addr (u64At m (l.row i+24)))) v t 64 ∧ Installed m l t.mem T ∧
      Path e m a u s48 v t [quiet e 48, readLog e 50 (l.row i+0), readLog e 54 (l.row i+24), quiet e 58, quiet e 62] := by
  have hv : Valid l a := eq.symm ▸ he.valid
  have H48 := b.live
  have frame := hv.rowInside hi
  have al : l.row i % 8 = 0 := by
    have := he.geom.baseAligned
    have := he.geom.keysAligned
    simp only [eq,Layout.row,layout,SeenProbe.keys,Args.base]
    omega
  have win : RAMWindow (addr (l.row i)) 32 := by
    rw [show l.row i = a.seen + (l.row i - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.offset (by omega)
  have allow (q) (hq : Within (l.row i) 32 q) : Readable a q := by
    unfold Readable Within at *
    omega
  obtain ⟨u50,f48,H50⟩ := setShort (s := s48) H48 (by decide)
    (by cases a.preset <;> decide) i48 (by cases a.preset <;> decide) (decode48 _ _ H48.board)
    (retire48 _ _ H48.agree H48.board) rfl 15 (s48.reg 15 + 1) (by decide) (rfl)
    (ev := quiet e 48) (Event.mk.injEq .. |>.mpr ⟨H48.pc,H48.sp,rfl,rfl⟩)
  let s50 := cpuPut (cpuAdvance s48 2) 15 (s48.reg 15 + 1)
  have ptr50 : s50.reg 13 = addr (l.row i) := by simp (config := {decide := true}) only [s50,b.ptr,putOther,putSelf]
  obtain ⟨u54,f50,H54⟩ := read ha H50 (by decide) (by cases a.preset <;> decide) 13 (l.row i) 32 0
    (u64At m (l.row i+0)) (c.keep.word hv hi (j := 0) (by decide)) (hv.rowFit hi)
    (by omega) win allow 16 (by decide) 0
    (by rw [ptr50];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode50 _ _ H50.board)
  let s54 := cpuPut (cpuAdvance s50 4) 16 (addr (u64At m (l.row i+0)))
  have ptr54 : s54.reg 13 = addr (l.row i) := by simp (config := {decide := true}) only [s54,s50,b.ptr,putOther,putSelf]
  obtain ⟨u58,f54,H58⟩ := read ha H54 (by decide) (by cases a.preset <;> decide) 13 (l.row i) 32 24
    (u64At m (l.row i+24)) (c.keep.word hv hi (j := 24) (by decide)) (hv.rowFit hi)
    (by omega) win allow 5 (by decide) 24
    (by rw [ptr54];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode54 _ _ H54.board)
  let s58 := cpuPut (cpuAdvance s54 4) 5 (addr (u64At m (l.row i+24)))
  obtain ⟨u62,f58,H62⟩ := setReg (s := s58) H58 (by decide)
    (by cases a.preset <;> decide) i58 (by cases a.preset <;> decide) (decode58 _ _ H58.board)
    (retire58 _ _ H58.agree H58.board) rfl 16 (s58.reg 16 * s58.reg 17) (by decide) (by change cpuPut (cpuAdvance s58 4) 16 (mult_to_bits_half .Signed .Signed (s58.reg 16) (s58.reg 17) .Low) = _; rw [mulLowExact])
    (ev := quiet e 58) (Event.mk.injEq .. |>.mpr ⟨H58.pc,H58.sp,rfl,rfl⟩)
  let s62 := cpuPut (cpuAdvance s58 4) 16 (s58.reg 16 * s58.reg 17)
  obtain ⟨u64,f62,H64⟩ := setShort (s := s62) H62 (by decide)
    (by cases a.preset <;> decide) i62 (by cases a.preset <;> decide) (decode62 _ _ H62.board)
    (retire62 _ _ H62.agree H62.board) rfl 16 (s62.reg 16 + s62.reg 5) (by decide) (rfl)
    (ev := quiet e 62) (Event.mk.injEq .. |>.mpr ⟨H62.pc,H62.sp,rfl,rfl⟩)
  let s64 := cpuPut (cpuAdvance s62 2) 16 (s62.reg 16 + s62.reg 5)
  refine ⟨u64,s64,⟨H64,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ run => f48.pre (f50.pre (f54.pre (f58.pre (f62.pre (run)))))⟩
  all_goals simp (config := {decide := true}) only [s64,s62,s58,s54,s50,b.mask,b.ptr,b.tab,b.num,b.mul,b.lim,Nat.add_zero,putOther,putSelf] <;> first | rfl | (unfold addr;rw [BitVec.ofNat_add];rfl)

attribute [local irreducible] u64At readLE in
theorem digestTail (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s64 : CPU} (b : Cursor e a l i (addr (u64At m (l.row i)) * 0xffffffff9e3779b1#64 + addr (u64At m (l.row i+24))) u s64 64) (c : Installed m l s64.mem T) :
    ∃ v t, Cursor e a l i (l.digest i) v t 92 ∧ Installed m l t.mem T ∧
      Path e m a u s64 v t [readLog e 64 (l.row i+16), quiet e 68, quiet e 72, readLog e 74 (l.row i+8), quiet e 78, quiet e 82, quiet e 84, quiet e 88] := by
  have hv : Valid l a := eq.symm ▸ he.valid
  have H64 := b.live
  have frame := hv.rowInside hi
  have al : l.row i % 8 = 0 := by
    have := he.geom.baseAligned
    have := he.geom.keysAligned
    simp only [eq,Layout.row,layout,SeenProbe.keys,Args.base]
    omega
  have win : RAMWindow (addr (l.row i)) 32 := by
    rw [show l.row i = a.seen + (l.row i - a.seen) by omega,addr,BitVec.ofNat_add]
    exact ha.2.2.offset (by omega)
  have allow (q) (hq : Within (l.row i) 32 q) : Readable a q := by
    unfold Readable Within at *
    omega
  have ptr64 : s64.reg 13 = addr (l.row i) := by simp (config := {decide := true}) only [b.ptr,putOther,putSelf]
  obtain ⟨u68,f64,H68⟩ := read ha H64 (by decide) (by cases a.preset <;> decide) 13 (l.row i) 32 16
    (u64At m (l.row i+16)) (c.keep.word hv hi (j := 16) (by decide)) (hv.rowFit hi)
    (by omega) win allow 5 (by decide) 16
    (by rw [ptr64];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode64 _ _ H64.board)
  let s68 := cpuPut (cpuAdvance s64 4) 5 (addr (u64At m (l.row i+16)))
  obtain ⟨u72,f68,H72⟩ := setReg (s := s68) H68 (by decide)
    (by cases a.preset <;> decide) i68 (by cases a.preset <;> decide) (decode68 _ _ H68.board)
    (retire68 _ _ H68.agree H68.board) rfl 16 (s68.reg 16 * s68.reg 17) (by decide) (by change cpuPut (cpuAdvance s68 4) 16 (mult_to_bits_half .Signed .Signed (s68.reg 16) (s68.reg 17) .Low) = _; rw [mulLowExact])
    (ev := quiet e 68) (Event.mk.injEq .. |>.mpr ⟨H68.pc,H68.sp,rfl,rfl⟩)
  let s72 := cpuPut (cpuAdvance s68 4) 16 (s68.reg 16 * s68.reg 17)
  obtain ⟨u74,f72,H74⟩ := setShort (s := s72) H72 (by decide)
    (by cases a.preset <;> decide) i72 (by cases a.preset <;> decide) (decode72 _ _ H72.board)
    (retire72 _ _ H72.agree H72.board) rfl 16 (s72.reg 16 + s72.reg 5) (by decide) (rfl)
    (ev := quiet e 72) (Event.mk.injEq .. |>.mpr ⟨H72.pc,H72.sp,rfl,rfl⟩)
  let s74 := cpuPut (cpuAdvance s72 2) 16 (s72.reg 16 + s72.reg 5)
  have ptr74 : s74.reg 13 = addr (l.row i) := by simp (config := {decide := true}) only [s74,s72,s68,b.ptr,putOther,putSelf]
  obtain ⟨u78,f74,H78⟩ := read ha H74 (by decide) (by cases a.preset <;> decide) 13 (l.row i) 32 8
    (u64At m (l.row i+8)) (c.keep.word hv hi (j := 8) (by decide)) (hv.rowFit hi)
    (by omega) win allow 5 (by decide) 8
    (by rw [ptr74];unfold addr;rw [BitVec.ofNat_add];rfl) (by decide) (by cases a.preset <;> decide) (decode74 _ _ H74.board)
  let s78 := cpuPut (cpuAdvance s74 4) 5 (addr (u64At m (l.row i+8)))
  obtain ⟨u82,f78,H82⟩ := setReg (s := s78) H78 (by decide)
    (by cases a.preset <;> decide) i78 (by cases a.preset <;> decide) (decode78 _ _ H78.board)
    (retire78 _ _ H78.agree H78.board) rfl 16 (s78.reg 16 * s78.reg 17) (by decide) (by change cpuPut (cpuAdvance s78 4) 16 (mult_to_bits_half .Signed .Signed (s78.reg 16) (s78.reg 17) .Low) = _; rw [mulLowExact])
    (ev := quiet e 78) (Event.mk.injEq .. |>.mpr ⟨H78.pc,H78.sp,rfl,rfl⟩)
  let s82 := cpuPut (cpuAdvance s78 4) 16 (s78.reg 16 * s78.reg 17)
  obtain ⟨u84,f82,H84⟩ := setShort (s := s82) H82 (by decide)
    (by cases a.preset <;> decide) i82 (by cases a.preset <;> decide) (decode82 _ _ H82.board)
    (retire82 _ _ H82.agree H82.board) rfl 16 (s82.reg 16 + s82.reg 5) (by decide) (rfl)
    (ev := quiet e 82) (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩)
  let s84 := cpuPut (cpuAdvance s82 2) 16 (s82.reg 16 + s82.reg 5)
  obtain ⟨u88,f84,H88⟩ := setReg (s := s84) H84 (by decide)
    (by cases a.preset <;> decide) i84 (by cases a.preset <;> decide) (decode84 _ _ H84.board)
    (retireSrl _ _ H84.agree H84.board _ _ _) rfl 5 (s84.reg 16 >>> (29 : Nat)) (by decide) (rfl)
    (ev := quiet e 84) (Event.mk.injEq .. |>.mpr ⟨H84.pc,H84.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s84 4) 5 (s84.reg 16 >>> (29 : Nat))
  obtain ⟨u92,f88,H92⟩ := setReg (s := s88) H88 (by decide)
    (by cases a.preset <;> decide) i88 (by cases a.preset <;> decide) (decode88 _ _ H88.board)
    (retire88 _ _ H88.agree H88.board) rfl 16 (s88.reg 16 ^^^ s88.reg 5) (by decide) (rfl)
    (ev := quiet e 88) (Event.mk.injEq .. |>.mpr ⟨H88.pc,H88.sp,rfl,rfl⟩)
  let s92 := cpuPut (cpuAdvance s88 4) 16 (s88.reg 16 ^^^ s88.reg 5)
  refine ⟨u92,s92,⟨H92,?_,?_,?_,?_,?_,?_,?_⟩,c,fun _ run => f64.pre (f68.pre (f72.pre (f74.pre (f78.pre (f82.pre (f84.pre (f88.pre (run))))))))⟩
  all_goals simp (config := {decide := true}) only [s92,s88,s84,s82,s78,s74,s72,s68,b.mask,b.ptr,b.tab,b.num,b.mul,b.lim,b.ix,digestWord eq hi,mix,putOther,putSelf] <;> rfl

attribute [local irreducible] u64At readLE in
theorem digest (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s48 : CPU} (b : Row e a l i u s48 48) (c : Installed m l s48.mem T) :
    ∃ v t, Cursor e a l i (l.digest i) v t 92 ∧ Installed m l t.mem T ∧
      Path e m a u s48 v t (digestLog e l i) := by
  obtain ⟨u',s',b',c',p⟩ := digestHead he ha eq hi b c
  obtain ⟨v,t,b'',c'',q⟩ := digestTail he ha eq hi b' c'
  exact ⟨v,t,b'',c'',fun _ run => p _ (q _ run)⟩

end Lantern.Proofs.RISCV64.SeenIndex
