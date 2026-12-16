import LanternProofs.ARM64.PtcVote.Loop

namespace Lantern.ARM64.PtcVote

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PtcVote
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6144


open Lantern.Proofs.ARM64.lantern_seen_size (lsr lsrStep)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {k i j n : Nat}
open Lantern.Reference.ProduceCopyBits (octetIndex bitIndex)


def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  quiet e 0 :: readLog e 1 (a.vote+8) :: readLog e 2 (a.vote+16) ::
  readLog e 3 (a.vote+24) :: readLog e 4 (a.vote+0) :: quiet e 5 :: quiet e 6 ::
    loopLog e m a 0 (size a)

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (footprint e m a) := by
  let s0 := e.state
  have pc0 : s0.pc = pcAt e 0 := by simpa [s0,pcAt,ha.1.offset] using ha.2.pc
  have H0 : At e a s0 0 := ⟨pc0,ha.2.loaded,ha.2.running,rfl,rfl,fun _ _ _ => rfl,
    ha.2.readPerm,fun p hp => (ha.2.writePerm p hp).2⟩

  have node : get s0 0 = addr a.node := ha.2.argRegs 0 (by simp [argsList])
  have ptc : get s0 1 = addr a.ptc := ha.2.argRegs 1 (by simp [argsList])
  have vote : get s0 2 = addr a.vote := ha.2.argRegs 2 (by simp [argsList])
  have resultPtr : get s0 3 = addr a.out := ha.2.argRegs 3 (by simp [argsList])
  have mem : s0.mem.read8 = m := funext ha.2.memory
  have mv : e.prog.evalInst (.logicalShift .W64 .ORR (r 15) .xzr (r 3) .LSL 0) s0 =
      (put s0 15 (get s0 3)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,State.readReg,State.writeReg,show s0.readReg64 .xzr = 0#64 from rfl]
    <;> rfl
  let s1 := (put s0 15 (addr a.out)).advancePC
  have f0 : Fragment e s0 s1 (quiet e 0) := by
    apply one (op := .logicalShift .W64 .ORR (r 15) .xzr (r 3) .LSL 0) ha.1 (op _ ⟨0,by decide⟩) H0.code H0.run H0.pc rfl rfl
    · rw [mv,resultPtr]
    · exact Event.mk.injEq .. |>.mpr ⟨H0.pc,H0.sp,rfl,rfl⟩
  have H1 : At e a s1 1 := H0.putNext _ _ (by decide)
  let s2 := (put s1 3 (addr (present m a))).advancePC
  have f1 : Fragment e s1 s2 (readLog e 1 (a.vote+8)) :=
    loadWord (d := 3) (b := 2) (off := 8) (v := present m a) ha.1 H1.code H1.run H1.sp H1.pc (op _ ⟨1,by decide⟩)
      (by rw [show get s1 2 = addr a.vote by simp (config := {decide := true}) only [s1,vote,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H1.read _
        (.inl (.inr (cwWithin he.voteFit (by decide : 8+8 ≤ 32) hj)))))
      (by change u64At s0.mem.read8 _ = _; rw [mem];rfl)
  have H2 : At e a s2 2 := H1.putNext _ _ (by decide)
  let s3 := (put s2 4 (addr (available m a))).advancePC
  have f2 : Fragment e s2 s3 (readLog e 2 (a.vote+16)) :=
    loadWord (d := 4) (b := 2) (off := 16) (v := available m a) ha.1 H2.code H2.run H2.sp H2.pc (op _ ⟨2,by decide⟩)
      (by rw [show get s2 2 = addr a.vote by simp (config := {decide := true}) only [s2,s1,vote,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H2.read _
        (.inl (.inr (cwWithin he.voteFit (by decide : 16+8 ≤ 32) hj)))))
      (by change u64At s0.mem.read8 _ = _; rw [mem];rfl)
  have H3 : At e a s3 3 := H2.putNext _ _ (by decide)
  let s4 := (put s3 5 (addr (record m a))).advancePC
  have f3 : Fragment e s3 s4 (readLog e 3 (a.vote+24)) :=
    loadWord (d := 5) (b := 2) (off := 24) (v := record m a) ha.1 H3.code H3.run H3.sp H3.pc (op _ ⟨3,by decide⟩)
      (by rw [show get s3 2 = addr a.vote by simp (config := {decide := true}) only [s3,s2,s1,vote,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H3.read _
        (.inl (.inr (cwWithin he.voteFit (by decide : 24+8 ≤ 32) hj)))))
      (by change u64At s0.mem.read8 _ = _; rw [mem];rfl)
  have H4 : At e a s4 4 := H3.putNext _ _ (by decide)
  let s5 := (put s4 2 (addr (key m a))).advancePC
  have f4 : Fragment e s4 s5 (readLog e 4 (a.vote+0)) :=
    loadWord (d := 2) (b := 2) (off := 0) (v := key m a) ha.1 H4.code H4.run H4.sp H4.pc (op _ ⟨4,by decide⟩)
      (by rw [show get s4 2 = addr a.vote by simp (config := {decide := true}) only [s4,s3,s2,s1,vote,getNext,getPutOther,getPutSame,getPS,memGet,regPC] <;> rfl,← BitVec.ofNat_add])
      (canRead8_of_canRead1 _ _ (fun _ hj => H4.read _
        (.inl (.inr (cwWithin he.voteFit (by decide : 0+8 ≤ 32) hj)))))
      (by change u64At s0.mem.read8 _ = _; rw [mem];rfl)
  have H5 : At e a s5 5 := H4.putNext _ _ (by decide)
  let s6 := (put s5 6 (addr 0)).advancePC
  have f5 : Fragment e s5 s6 (quiet e 5) := by
    apply one (op := movZ 6 0) ha.1 (op _ ⟨5,by decide⟩) H5.code H5.run H5.pc rfl rfl
    · exact movZStep _ _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H5.pc,H5.sp,rfl,rfl⟩
  have H6 : At e a s6 6 := H5.putNext _ _ (by decide)
  let s7 := (put s6 7 (addr 0)).advancePC
  have f6 : Fragment e s6 s7 (quiet e 6) := by
    apply one (op := movZ 7 0) ha.1 (op _ ⟨6,by decide⟩) H6.code H6.run H6.pc rfl rfl
    · exact movZStep _ _ _ _
    · exact Event.mk.injEq .. |>.mpr ⟨H6.pc,H6.sp,rfl,rfl⟩
  have H7 : At e a s7 7 := H6.putNext _ _ (by decide)
  have h : Row e m a 0 (count m a 0) s7 7 := by
    rw [countZero]
    refine ⟨?_,H7,?_⟩
    · constructor <;> simp (config := {decide := true}) only [s7,s6,s5,s4,s3,s2,s1,node,ptc,getNext,getPutOther,getPutSame,getPS,memGet,regPC]
    · change Progress m a s0.mem.read8 0
      rw [mem];exact start _ _
  obtain ⟨f,walk,ok⟩ := loop he ha (size a) 0 h (Nat.zero_add _)
  exact ⟨f,f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (walk))))))),ok⟩

end Lantern.ARM64.PtcVote
