import LanternProofs.RISCV64.SeenAddKey.Copy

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

def locateLog (e : Env) (a : Args) :=
  [readLog e 74 (a.seen+16),readLog e 78 (a.seen+8),quiet e 80,quiet e 82,quiet e 86]

theorem locate (he : Entry .add m a) (ha : admitted e m a) {s74 : CPU}
    (b : Row e a m (slot m a h) 74 u s74) (ptr : s74.reg 14 = addr (cell m a h)) :
    ∃ w t, Copying e m a h 88 0 w t ∧
      ∀ l, Runs e m a w t l → Runs e m a u s74 (locateLog e a ++ l) := by
  have H74 := b.live
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  obtain ⟨u78,f74,H78⟩ := read ha H74 (by decide) (by cases a.preset <;> decide) 10 a.seen a.extent 16
    (count m a) (by rw [b.mem];rfl) he.geom.extentFits (by have := he.geom.baseAligned;omega)
    ha.2.2.1 (fun _ => Or.inl) 6 (by omega) 16 (by rw [b.keys];unfold addr;rw [BitVec.ofNat_add];rfl)
    (by decide) (by cases a.preset <;> decide) (decode74 _ _ H74.board)
  let s78 := cpuPut (cpuAdvance s74 4) 6 (addr (count m a))
  have seen : s78.reg 10 = addr a.seen := by simp (config := {decide := true}) only [s78,putOther,b.keys]
  obtain ⟨p78,win,al,rd,val⟩ := wordAtPtr ha (s := s78) b.mem 10 a.seen a.extent 8 seen
    (by decide) (by omega) he.geom.extentFits he.geom.baseAligned ha.2.2.1 (fun _ => Or.inl)
  obtain ⟨u80,f78,H80⟩ := setShort (s := s78) H78 (by decide) (by cases a.preset <;> decide) i78
    (by cases a.preset <;> decide) (decode78 _ _ H78.board)
    (retire78 _ _ H78.agree H78.board win al rd) rfl 13 (addr (u64At m (a.seen+8))) (by decide) (by
      change cpuPut (cpuAdvance s78 2) 13 (read64Mem s78.mem (s78.reg 10 + addr 8)) = _
      rw [val]) (ev := readLog e 78 (a.seen+8)) (Event.mk.injEq .. |>.mpr
        ⟨H78.pc,H78.sp,congrArg (fun p => [DataAccess.mk false p 8]) p78,rfl⟩)
  let s80 := cpuPut (cpuAdvance s78 2) 13 (addr (u64At m (a.seen+8)))
  obtain ⟨u82,f80,H82⟩ := setShort (s := s80) H80 (by decide)
    (by cases a.preset <;> decide) i80 (by cases a.preset <;> decide) (decode80 _ _ H80.board)
    (retire80 _ _ H80.agree H80.board) rfl 13 (addr (keys m a)) (by decide) (by
      change cpuPut (cpuAdvance s80 2) 13 (s80.reg 13 + s80.reg 10) = _
      rw [BitVec.add_comm,keys];unfold addr;rw [BitVec.ofNat_add]
      simp (config := {decide := true}) only [s80,putOther,putSelf,seen,addr])
    (ev := quiet e 80) (Event.mk.injEq .. |>.mpr ⟨H80.pc,H80.sp,rfl,rfl⟩)
  let s82 := cpuPut (cpuAdvance s80 2) 13 (addr (keys m a))
  obtain ⟨u86,f82,H86⟩ := setReg (s := s82) H82 (by decide)
    (by cases a.preset <;> decide) i82 (by cases a.preset <;> decide) (decode82 _ _ H82.board)
    (retireSll _ _ H82.agree H82.board _ _ _) rfl 15 (addr (count m a) <<< (5 : Nat)) (by decide) (by
      change cpuPut (cpuAdvance s82 4) 15 (s82.reg 6 <<< (5 : Nat)) = _
      simp (config := {decide := true}) only [s82,s80,s78,putOther,putSelf])
    (ev := quiet e 82) (Event.mk.injEq .. |>.mpr ⟨H82.pc,H82.sp,rfl,rfl⟩)
  let s86 := cpuPut (cpuAdvance s82 4) 15 (addr (count m a) <<< (5 : Nat))
  obtain ⟨u88,f86,H88⟩ := setShort (s := s86) H86 (by decide)
    (by cases a.preset <;> decide) i86 (by cases a.preset <;> decide) (decode86 _ _ H86.board)
    (retire86 _ _ H86.agree H86.board) rfl 13 (addr (dest m a)) (by decide) (by
      change cpuPut (cpuAdvance s86 2) 13 (s86.reg 13 + s86.reg 15) = _
      rw [dest_eq]
      simp (config := {decide := true}) only [s86,s82,putOther,putSelf])
    (ev := quiet e 86) (Event.mk.injEq .. |>.mpr ⟨H86.pc,H86.sp,rfl,rfl⟩)
  let s88 := cpuPut (cpuAdvance s86 2) 13 (addr (dest m a))

  have prog : Copy m a s88.mem 0 := by change Copy m a s74.mem 0;rw [b.mem];exact .zero _ _
  refine ⟨_,_,⟨H88,prog,?_,?_,?_,?_,?_⟩,fun _ run => f74.pre (f78.pre (f80.pre (f82.pre (f86.pre (run)))))⟩
  all_goals simp (config := {decide := true}) only [s88,s86,s82,s80,s78,putOther,putSelf,ptr,b.key,b.keys]

def appendLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Addr) :=
  locateLog e a ++ (copyLog e m a ++ (quiet e 120 :: endLog e m a h))

theorem appendRun (he : Entry .add m a) (ha : admitted e m a) {ans : Nat}
    (p : Seek .add m a (start m a) n h ans) (b : Row e a m (slot m a h) 74 u s)
    (ptr : s.reg 14 = addr (cell m a h)) :
    Runs e m a u s (appendLog e m a h) := by
  obtain ⟨_,_,B,f⟩ := locate he ha b ptr
  obtain ⟨u120,s120,C,g⟩ := copyAll he ha B
  have H120 := C.live
  obtain ⟨u122,f120,H122⟩ := setShort (s := s120) H120 (by decide)
    (by cases a.preset <;> decide) i120 (by cases a.preset <;> decide) (decode120 _ _ H120.board)
    (retire120 _ _ H120.agree H120.board) rfl 6 (addr (count m a+1)) (by decide) (by
      change cpuPut (cpuAdvance s120 2) 6 (s120.reg 6 + 1) = _
      rw [C.count];unfold addr;rw [BitVec.ofNat_add];rfl)
    (ev := quiet e 120) (Event.mk.injEq .. |>.mpr ⟨H120.pc,H120.sp,rfl,rfl⟩)
  let s122 := cpuPut (cpuAdvance s120 2) 6 (addr (count m a+1))
  have ok := publishCount he ha p H122
    (by simp (config := {decide := true}) only [s122,putOther,C.seen])
    (by simp (config := {decide := true}) only [s122,putSelf])
    (by simp (config := {decide := true}) only [s122,putOther,C.ptr]) C.copy
  exact f _ (g _ (f120.pre ok))

end Lantern.Proofs.RISCV64.SeenAddKey
