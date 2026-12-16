import LanternProofs.ARM64.SeenAddBits.Steps

namespace Lantern.ARM64.SeenAddBits

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBits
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

theorem At.afterWord (H : At e a s k) (p v : Nat)
    (code : e.prog.CodeLoaded (s.mem.write64 (addr p) (addr v))) :
    At e a (s.setMem (s.mem.write64 (addr p) (addr v))).advancePC (k+1) := by
  apply H.memNext _ code
  · intro q hq
    have h1 := H.read q hq
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true,Bool.and_true,Bool.not_eq_true'] at h1 ⊢
    exact ⟨by rw [perm_write64];exact h1.1,by rw [isLazyFree_write64_false _ _ _ _ h1.2]⟩
  · intro q hq
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,perm_write64] using H.write q hq


structure Moving (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (s : State) (i j : Nat) : Prop where
  live : At e a s i
  copy : Header m a s.mem.read8 j
  sel : get s 1 = addr a.selector
  root : get s 2 = addr a.root
  bits : get s 3 = addr a.bits
  ptr : get s 7 = addr (dest m a)

def introLog (e : Env) (a : Args) := [readLog e 0 (a.seen+24),readLog e 1 (a.seen+32),quiet e 2,quiet e 3,quiet e 4,quiet e 5,writeLog e 6 (a.seen+32)]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u, Moving e m a u 7 0 ∧ Path e e.state u (introLog e a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩


  have seen : get s0 0 = addr a.seen := ha.2.argRegs 0 (by simp [argsList])
  have selector : get s0 1 = addr a.selector := ha.2.argRegs 1 (by simp [argsList])
  have root : get s0 2 = addr a.root := ha.2.argRegs 2 (by simp [argsList])
  have bits : get s0 3 = addr a.bits := ha.2.argRegs 3 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have fit := he.geom.extentFits
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  unfold Fits at fit
  let s1 := (put s0 7 (addr (u64At m (a.seen+24)))).advancePC
  have f0 : Fragment e s0 s1 (readLog e 0 (a.seen+24)) :=
    loadWord (d := 7) (b := 0) (off := 24) (v := u64At m (a.seen+24)) ha.1 H0.code H0.run H0.sp H0.pc (op _ ⟨0,by decide⟩)
      (by rw [show get s0 0 = addr a.seen by exact seen,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H0.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 24) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 8 (addr (u64At m (a.seen+32)))).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 (a.seen+32)) :=
    loadWord (d := 8) (b := 0) (off := 32) (v := u64At m (a.seen+32)) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by rw [show get s1 0 = addr a.seen by simp (config := {decide := true}) only [s1,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC],← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _
        (Or.inl (cwWithin he.geom.extentFits (off := 32) (by omega) hj))))
      (by change u64At s0.mem.read8 _ = _; rw [mem])
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 7 (addr (table m a))).advancePC
  have f2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (op := regOp .ADD (r 7) (r 0) (r 7)) ha.1 (op _ ⟨2,by decide⟩) H2.code H2.run H2.pc rfl rfl
    · rw [addRegStep]
      simp (config := {decide := true}) only [s3,s2,s1,getNext,getPutSame,getPutOther,seen,table,addr,BitVec.ofNat_add]
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 9 (320)).advancePC
  have f3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (op := movZ 9 320) ha.1 (op _ ⟨3,by decide⟩) H3.code H3.run H3.pc rfl rfl
    · rw [movZStep];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  let s5 := (put s4 7 (addr (dest m a))).advancePC
  have f4 : Fragment e s4 s5 (quiet e 4) := by
    apply one (op := .dataProc3 .W64 .MADD (r 7) (r 8) (r 9) (r 7)) ha.1 (op _ ⟨4,by decide⟩) H4.code H4.run H4.pc rfl rfl
    · have madd : e.prog.evalInst (.dataProc3 .W64 .MADD (r 7) (r 8) (r 9) (r 7)) s4 =
          (put s4 7 (get s4 7 + get s4 8 * get s4 9)).advancePC := by
        unfold Arm64.Program.evalInst Arm64.execInstWithSvc Arm64.execDataProc3
        simp [Arm64.State.writeReg]
      dsimp only [s5]
      rw [madd,dest_eq]
      simp (config := {decide := true}) only [s4,s3,s2,getNext,getPutSame,getPutOther,count]
    · exact Event.mk.injEq .. |>.mpr ⟨H4.pc,H4.sp,rfl,rfl⟩
  have H5 : At e a s5 5 := H4.putNext _ _ (by decide)
  let s6 := (put s5 8 (addr (count m a+1))).advancePC
  have f5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (op := immOp .ADD 8 8 1) ha.1 (op _ ⟨5,by decide⟩) H5.code H5.run H5.pc rfl rfl
    · dsimp only [s6]
      rw [stepPtr]
      simp (config := {decide := true}) only [s5,s4,s3,s2,getNext,getPutSame,getPutOther,count,addr,BitVec.ofNat_add] <;> rfl
    · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
  have H6 : At e a s6 6 := H5.putNext _ _ (by decide)

  have loc : get s6 0 + addr 32 = addr (a.seen+32) := by
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getPutOther,seen,addr,BitVec.ofNat_add]
  have value : get s6 8 = addr (count m a+1) := by rw [getNext,getPutSame _ _ _ (by decide)]
  obtain ⟨f6,code,w⟩ := emit ha H6.code H6.run H6.sp 6 (r 8) 0 32 (a.seen+32) (count m a+1)
    H6.pc (op _ ⟨6,by decide⟩) loc value he.countBound he.counterFit H6.write (fun _ => he.counterByte)
  let s7 := (s6.setMem (s6.mem.write64 (addr (a.seen+32)) (addr (count m a+1)))).advancePC
  have wr : Write m (a.seen+32) (count m a+1) s7.mem.read8 := by
    have wr : Write s0.mem.read8 (a.seen+32) (count m a+1) s7.mem.read8 := w
    rw [mem] at wr;exact wr
  refine ⟨s7,⟨H6.afterWord _ _ code,Header.start wr,?_,?_,?_,?_⟩,?_⟩
  · simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,selector,getNext,memGet,getPutOther]
  · simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,root,getNext,memGet,getPutOther]
  · simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,bits,getNext,memGet,getPutOther]
  · simp (config := {decide := true}) only [s7,s6,s5,getNext,memGet,getPutOther,getPutSame]
  · intro _ _ walk
    exact f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ walk))))))

end Lantern.ARM64.SeenAddBits
