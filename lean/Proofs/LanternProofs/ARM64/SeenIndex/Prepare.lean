import LanternProofs.ARM64.SeenIndex.Put

namespace Lantern.ARM64.SeenIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenIndex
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


variable {l : Layout} {T : Index}

def introLog (e : Env) (a : Args) :=
  [readLog e 0 (a.seen+88),readLog e 1 (a.seen+80),quiet e 2,quiet e 3]

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Clear e a (layout m a) 0 s 4 ∧ s.mem.read8 = m ∧ Path e e.state s (introLog e a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩


  have seen : get s0 0 = addr a.seen := ha.2.argRegs 0 (by simp [argsList])

  have mem : s0.mem.read8 = m := funext ha.2.memory
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  let s1 := (put s0 1 (addr (u64At m (a.seen+88)))).advancePC
  have f0 : Fragment e s0 s1 (readLog e 0 (a.seen+88)) :=
    loadWord (d := 1) (b := 0) (off := 88) (v := u64At m (a.seen+88)) ha.1 H0.code H0.run H0.sp H0.pc (op _ ⟨0,by decide⟩)
      (by rw [seen,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H0.read _ (cwWithin he.geom.extentFits (off := 88) (by omega) hj)))
      (by change u64At s0.mem.read8 _ = _;rw [mem])
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 2 (addr (u64At m (a.seen+80)))).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 (a.seen+80)) :=
    loadWord (d := 2) (b := 0) (off := 80) (v := u64At m (a.seen+80)) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by rw [show get s1 0 = addr a.seen by simp (config := {decide := true}) only [s1,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _ (cwWithin he.geom.extentFits (off := 80) (by omega) hj)))
      (by change u64At s0.mem.read8 _ = _;rw [mem])
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 2 (get s2 0 + get s2 2)).advancePC
  have f2 : Fragment e s2 s3 (quiet e 2) := by
    apply one (op := regOp .ADD (r 2) (r 0) (r 2)) ha.1 (op _ ⟨2,by decide⟩) H2.code H2.run H2.pc rfl rfl
    · exact addRegStep _ _ 2 0 2
    · exact Event.mk.injEq .. |>.mpr ⟨H2.pc,H2.sp,rfl,rfl⟩
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 3 (0)).advancePC
  have f3 : Fragment e s3 s4 (quiet e 3) := by
    apply one (op := movZ 3 0) ha.1 (op _ ⟨3,by decide⟩) H3.code H3.run H3.pc rfl rfl
    · exact movZStep _ _ 3 0
    · exact Event.mk.injEq .. |>.mpr ⟨H3.pc,H3.sp,rfl,rfl⟩
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  refine ⟨s4,⟨H4,?_,?_,?_,?_⟩,mem,fun _ _ walk => f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (walk))))⟩
  all_goals simp (config := {decide := true}) only [s4,s3,s2,s1,layout,SeenProbe.slots,SeenProbe.table,SeenProbe.keys,SeenProbe.count,Args.base,seen,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> simp only [addr,BitVec.ofNat_add] <;> rfl

end Lantern.ARM64.SeenIndex
