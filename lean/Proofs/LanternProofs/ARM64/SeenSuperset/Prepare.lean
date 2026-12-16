import LanternProofs.ARM64.SeenSuperset.Steps

namespace Lantern.ARM64.SeenSuperset

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenSuperset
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


def introLog (e : Env) (a : Args) := [readLog e 0 (a.seen+24),readLog e 1 (a.seen+32),quiet e 2]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ u, Row e m a 0 u 3 ∧ Path e e.state u (introLog e a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩


  have seen : get s0 0 = addr a.seen := ha.2.argRegs 0 (by simp [argsList])
  have selector : get s0 1 = addr a.selector := ha.2.argRegs 1 (by simp [argsList])
  have root : get s0 2 = addr a.root := ha.2.argRegs 2 (by simp [argsList])
  have bits : get s0 3 = addr a.bits := ha.2.argRegs 3 (by simp [argsList])
  have out : get s0 4 = addr a.out := ha.2.argRegs 4 (by simp [argsList])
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
  refine ⟨s3,⟨H3,mem,?_,?_,?_,?_,?_,?_⟩,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ walk))⟩
  all_goals simp (config := {decide := true}) only [s3,s2,s1,selector,root,bits,out,getNext,getPutSame,
    getPutOther,row,count,Nat.sub_zero,Nat.zero_mul,Nat.add_zero]

theorem test (he : Entry m a) (ha : admitted e m a) (hi : i ≤ count m a)
    (b : Row e m a i s 3) :
    ∃ u, Row e m a i u (if i = count m a then 52 else 4) ∧ Fragment e s u (quiet e 3) := by
  have H := b.atPC
  let k := if i = count m a then 52 else 4
  let u := s.setPC (pcAt e k)
  refine ⟨u,⟨H.jump k,b.mem,b.ptr,b.rem,b.sel,b.root,b.bits,b.out⟩,?_⟩
  apply one (op := .cbz .W64 false (r 8) 196) ha.1 (op _ ⟨3,by decide⟩) H.code H.run H.pc rfl rfl
  · have eq : (get s 8 == 0) = decide (i = count m a) := by
      have := he.bounds
      apply Bool.eq_iff_iff.mpr
      rw [b.rem,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      change count m a-i = 0 ↔ _;omega
    change (if get s 8 == 0 then s.setPC (s.pc+196) else s.advancePC) = _
    unfold u k
    by_cases hx : i = count m a <;> simp only [eq,hx,decide_true,decide_false,↓reduceIte]
    · exact congrArg s.setPC (pcForward H.pc 196 (by decide))
    · exact congrArg s.setPC (pcForward H.pc 4 (by decide))
  · exact Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩

end Lantern.ARM64.SeenSuperset
