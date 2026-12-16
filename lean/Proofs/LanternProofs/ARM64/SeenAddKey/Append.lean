import LanternProofs.ARM64.SeenAddKey.Copy

namespace Lantern.ARM64.SeenAddKey

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenProbe
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n v : Nat}
  {h t : Lantern.Reference.Address}


def locateLog (e : Env) (a : Args) :=
  [readLog e 19 (a.seen+16),readLog e 20 (a.seen+8),quiet e 21,quiet e 22]

theorem locate (he : Entry .add m a) (ha : admitted e m a) {s19 : State}
    (b : Row e m a (slot m a h) s19 19) :
    ∃ u, Ready e m a h u 23 0 ∧ Path e s19 u (locateLog e a) := by
  have H19 := b.atPC
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  let s20 := (put s19 6 (addr (u64At m (a.seen+16)))).advancePC
  have f19 : Fragment e s19 s20 (readLog e 19 (a.seen+16)) :=
    loadWord (d := 6) (b := 0) (off := 16) (v := u64At m (a.seen+16))
      ha.1 H19.code H19.run H19.sp H19.pc (op _ ⟨19,by decide⟩)
      (by rw [b.keys,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H19.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 16) (by omega) hj))))
      (by change u64At s19.mem.read8 _ = _; rw [b.mem])
  have H20 : At e a s20 20 := H19.putNext _ _ (by decide)
  let s21 := (put s20 8 (addr (u64At m (a.seen+8)))).advancePC
  have f20 : Fragment e s20 s21 (readLog e 20 (a.seen+8)) :=
    loadWord (d := 8) (b := 0) (off := 8) (v := u64At m (a.seen+8))
      ha.1 H20.code H20.run H20.sp H20.pc (op _ ⟨20,by decide⟩)
      (by rw [show get s20 0 = addr a.seen by simp (config := {decide := true}) only [s20,b.keys,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H20.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 8) (by omega) hj))))
      (by change u64At s19.mem.read8 _ = _; rw [b.mem])
  have H21 : At e a s21 21 := H20.putNext _ _ (by decide)
  let s22 := (put s21 8 (addr (keys m a))).advancePC
  have f21 : Fragment e s21 s22 (quiet e 21) := by
    apply one (op := regOp .ADD (r 8) (r 0) (r 8)) ha.1 (op _ ⟨21,by decide⟩) H21.code H21.run H21.pc rfl rfl
    · unfold s22;rw [addRegStep]
      simp (config := {decide := true}) only [s21,s20,getNext,getPutOther,getPutSame,b.keys,keys,addr,
        BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨H21.pc,H21.sp,rfl,rfl⟩
  have H22 : At e a s22 22 := H21.putNext _ _ (by decide)
  let s23 := (put s22 8 (addr (dest m a))).advancePC
  have f22 : Fragment e s22 s23 (quiet e 22) := by
    apply one (op := .addSubShift .W64 .ADD (r 8) (r 8) (r 6) .LSL 5) ha.1 (op _ ⟨22,by decide⟩) H22.code H22.run H22.pc rfl rfl
    · have eq : e.prog.evalInst (.addSubShift .W64 .ADD (r 8) (r 8) (r 6) .LSL 5) s22 =
          (put s22 8 (get s22 8 + (get s22 6 <<< 5))).advancePC := by
        simp [Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,State.writeReg,
          addWithCarry64_false_res] <;> rfl
      unfold s23;rw [eq,dest_eq]
      simp (config := {decide := true}) only [s22,s21,s20,getNext,getPutOther,getPutSame,count]
    · exact Event.mk.injEq .. |>.mpr ⟨H22.pc,H22.sp,rfl,rfl⟩
  have H23 : At e a s23 23 := H22.putNext _ _ (by decide)

  have prog : Copy m a s23.mem.read8 0 := by change Copy m a s19.mem.read8 0;rw [b.mem];exact .zero _ _
  refine ⟨s23,⟨H23,prog,?_,?_,?_,?_,?_⟩,fun _ _ walk => f19 _ _ (f20 _ _ (f21 _ _ (f22 _ _ (walk))))⟩
  all_goals simp (config := {decide := true}) only [s23,s22,s21,s20,getNext,getPutOther,getPutSame,
    b.keys,b.query,b.ix,b.table,cell_eq,count]

def appendLog (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h : Lantern.Reference.Address) :=
  locateLog e a ++ (copyLog e m a ++ (quiet e 31 :: endLog e m a h))

theorem appendRun (he : Entry .add m a) (ha : admitted e m a)
    (p : Seek .add m a (start m a) n h v) (b : Row e m a (slot m a h) s 19) :
    Runs e m a s (appendLog e m a h) := by
  obtain ⟨_,B,f⟩ := locate (h := h) he ha b
  obtain ⟨s31,C,g⟩ := copyAll he ha B
  have H31 := C.live
  let s32 := (put s31 6 (addr (count m a+1))).advancePC
  have f31 : Fragment e s31 s32 (quiet e 31) := by
    apply one (op := immOp .ADD 6 6 1) ha.1 (op _ ⟨31,by decide⟩) H31.code H31.run H31.pc rfl rfl
    · unfold s32;rw [stepPtr,C.count];unfold addr;rw [BitVec.ofNat_add];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H31.pc,H31.sp,rfl,rfl⟩
  have H32 : At e a s32 32 := H31.putNext _ _ (by decide)
  obtain ⟨z,walk,ret,ok⟩ := publishCount he ha p H32
    (by simp (config := {decide := true}) only [s32,getNext,getPutOther,C.seen])
    (by simp (config := {decide := true}) only [s32,getNext,getPutSame])
    (by simp (config := {decide := true}) only [s32,getNext,getPutOther,C.ptr]) C.copy
  exact ⟨z,f _ _ (g _ _ (f31 _ _ walk)),ret,ok⟩

end Lantern.ARM64.SeenAddKey
