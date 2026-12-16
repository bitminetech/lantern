import LanternProofs.ARM64.SidecarGloas.Finish


namespace Lantern.ARM64.SidecarGloas

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144


def rd (e : Env) (i p : Nat) : Event :=
  ⟨pcAt e i, e.state.sp, [⟨false, addr p, 8⟩], none⟩

def events (e : Env) (a : Args) : Route → List Event
  | .indexHigh => [⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,rd e 1 (a.sidecar+8),quiet e 2,
      quiet e 3,quiet e 14,quiet e 15]
  | .empty => [⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,rd e 1 (a.sidecar+8),quiet e 2,
      quiet e 3,rd e 4 (a.sidecar+24),quiet e 5,
      quiet e 14,quiet e 15]
  | .mismatch => [⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,rd e 1 (a.sidecar+8),quiet e 2,
      quiet e 3,rd e 4 (a.sidecar+24),quiet e 5,
      rd e 6 (a.source+208),quiet e 7,quiet e 8,
      quiet e 14,quiet e 15]
  | .badProofs => [⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,rd e 1 (a.sidecar+8),quiet e 2,
      quiet e 3,rd e 4 (a.sidecar+24),quiet e 5,
      rd e 6 (a.source+208),quiet e 7,quiet e 8,
      rd e 9 (a.sidecar+40),quiet e 10,quiet e 11,
      quiet e 14,quiet e 15]
  | .valid => [⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,rd e 1 (a.sidecar+8),quiet e 2,
      quiet e 3,rd e 4 (a.sidecar+24),quiet e 5,
      rd e 6 (a.source+208),quiet e 7,quiet e 8,
      rd e 9 (a.sidecar+40),quiet e 10,quiet e 11,
      quiet e 12,⟨pcAt e 13,e.state.sp,[⟨true,addr a.out,8⟩],none⟩,quiet e 14,
      quiet e 15]
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := events e a (route m a)

private theorem getM (s : State) (m : Arm64.Memory) (i : Nat) : get (s.setMem m) i = get s i := rfl

private theorem sameNat (x y : BitVec 64) : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

private theorem condJump (p : Program) (s : State) (off : BitVec 64) :
    p.evalInst (.bCond .NE off) s =
      if ConditionHolds .NE s.pstate then s.setPC (s.pc + off) else s.advancePC := by rfl

private theorem neq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    ConditionHolds .NE (AddWithCarry64 (addr x) (~~~addr y) true).2 = decide (¬x = y) := by
  have eq : ∀ u v : BitVec 64, ConditionHolds .EQ (AddWithCarry64 u (~~~v) true).2 = decide (u = v) := by
    intro u v
    simp only [ConditionHolds,subZ]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    bv_omega
  change (!ConditionHolds .EQ _) = _
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp [sameNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

private theorem checkZero (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 9) 36) s =
      if get s 9 = 0 then s.setPC (s.pc+36) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq] <;> rfl

theorem execution (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (hf : a.era = .gloas) (he : Entry m a) (ha : admitted e m a) : Runs e m a e.state (ref m a).toNat (footprint e m a) := by
  have hi := ha.1
  have h := ha.2
  let s0 := e.state
  have peerArg : get s0 0 = addr a.sidecar := h.argRegs 0 (by simp [argsList])
  have slotArg : get s0 1 = addr a.source := h.argRegs 1 (by simp [argsList])
  have output : get s0 2 = addr a.out := h.argRegs 2 (by simp [argsList])

  have side : sideBytes a = 48 := by simp [sideBytes,hf]
  have src : sourceBytes a = 216 := by simp [sourceBytes,hf]
  have cb : cells m a < 2^64 := by have := he.cellsBound;omega
  let s1 := (s0.setMem (s0.mem.write64 (addr a.out) 0)).advancePC
  let s2 := (put s1 9 (addr (index m a))).advancePC
  let s3 := (s2.setPState (AddWithCarry64 (addr (index m a)) (~~~128) true).2).advancePC
  let s4 := s3.advancePC
  let s5 := (put s4 9 (addr (cells m a))).advancePC
  let s6 := s5.advancePC
  let s7 := (put s6 10 (addr (commits m a))).advancePC
  let s8 := (s7.setPState (AddWithCarry64 (addr (cells m a)) (~~~addr (commits m a)) true).2).advancePC
  let s9 := s8.advancePC
  let s10 := (put s9 10 (addr (proofs m a))).advancePC
  let s11 := (s10.setPState (AddWithCarry64 (addr (cells m a)) (~~~addr (proofs m a)) true).2).advancePC
  let s12 := s11.advancePC
  have at0 : s0.pc = pcAt e 0 := by simpa only [s0, pcAt, hi.offset] using h.pc
  have at1 : s1.pc = pcAt e 1 := advancePcAt at0
  have at2 : s2.pc = pcAt e 2 := advancePcAt at1
  have at3 : s3.pc = pcAt e 3 := advancePcAt at2
  have at4 : s4.pc = pcAt e 4 := advancePcAt at3
  have at5 : s5.pc = pcAt e 5 := advancePcAt at4
  have at6 : s6.pc = pcAt e 6 := advancePcAt at5
  have at7 : s7.pc = pcAt e 7 := advancePcAt at6
  have at8 : s8.pc = pcAt e 8 := advancePcAt at7
  have at9 : s9.pc = pcAt e 9 := advancePcAt at8
  have at10 : s10.pc = pcAt e 10 := advancePcAt at9
  have at11 : s11.pc = pcAt e 11 := advancePcAt at10
  have at12 : s12.pc = pcAt e 12 := advancePcAt at11

  have got0 : e.prog.evalInst (instrs a.preset)[0]! s0 = s1 := by
    have w : s0.mem.canWrite (get s0 2) 8 = true := by
      rw [output]
      exact canWrite8_of_canWrite1 _ _ (fun _ hj => (h.writePerm _ (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj)).2)
    change e.prog.evalInst (publish .xzr) s0 = _
    rw [clearStep _ _ w,output]
  have f0 : Fragment e s0 s1 ⟨pcAt e 0,e.state.sp,[⟨true,addr a.out,8⟩],none⟩ := by
    apply one (s := s0) (i := ⟨0,by decide⟩) ha.1 h.loaded h.running at0 rfl rfl got0
    exact Event.mk.injEq .. |>.mpr ⟨at0,rfl,congrArg (fun p => [DataAccess.mk true p 8])
      ((BitVec.add_zero (get s0 2)).trans output),rfl⟩
  have loaded := codeAfterStore hi he.outFit 0 h.dataApart h.loaded
  have H1 : Ready e a 1 s1 := by
    refine ⟨at1,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s1,getPc,getPS,getM,getNext,getPutOther,output]
    · intro j lo up
      simp only [s0,s1,getPc,getPS,getM,getNext,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  have arg1 : get s1 0 = addr a.sidecar := by
    simp (config := {decide := true}) only [s1,getPc,getPS,getM,getNext,getPutOther,peerArg]
  have in1 : get s1 0 + 8 = addr (a.sidecar+8) := by
    rw [arg1];exact (BitVec.ofNat_add ..).symm
  have got1 : e.prog.evalInst (instrs a.preset)[1]! s1 = s2 := by
    obtain ⟨perm,read⟩ := atField he ha H1 he.sideFit he.sideApart (fun _ hp => Or.inl hp) 8 (by omega)
    rw [← arg1] at perm read
    change e.prog.evalInst (field 9 0 (addr 8)) s1 = _
    rw [loadField _ _ _ _ _ perm,read]
    simp only [s2,index,hf,reduceCtorEq,ite_false]
  have f1 : Fragment e s1 s2 (rd e 1 (a.sidecar+8)) :=
    one (s := s1) (i := ⟨1,by decide⟩) hi loaded h.running at1 rfl rfl got1
      (Event.mk.injEq .. |>.mpr ⟨at1,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in1,rfl⟩)
  have got2 : e.prog.evalInst (instrs a.preset)[2]! s2 = s3 := by
    change (s2.setPState (AddWithCarry64 (get s2 9) (~~~128) true).2).advancePC = _
    simp (config := {decide := true}) only [s3,s2,s1,getPc,getPS,getM,getNext,getPutSame,getPutOther]
  have f2 : Fragment e s2 s3 (quiet e 2) :=
    one (s := s2) (i := ⟨2,by decide⟩) hi loaded h.running at2 rfl rfl got2
      (Event.mk.injEq .. |>.mpr ⟨at2,rfl,rfl,rfl⟩)
  have got3 : e.prog.evalInst (instrs a.preset)[3]! s3 = (if ¬index m a < 128 then s3.setPC (s3.pc+44) else s4) := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (index m a)) (~~~128) true).2 then _ else _) = _
    have bound : index m a < 2^64 := GetBlobParameters.u64At_lt _ _
    simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.not_lt] <;> rfl
  have f3 : Fragment e s3 (if ¬index m a < 128 then s3.setPC (s3.pc+44) else s4) (quiet e 3) :=
    one (s := s3) (i := ⟨3,by decide⟩) hi loaded h.running at3 rfl rfl got3
      (Event.mk.injEq .. |>.mpr ⟨at3,rfl,rfl,rfl⟩)
  have H4 : Ready e a 4 s4 := by
    refine ⟨at4,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
    · intro j lo up
      simp only [s0,s4,s3,s2,s1,getPc,getPS,getM,getNext,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  have arg4 : get s4 0 = addr a.sidecar := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,peerArg]
  have in4 : get s4 0 + 24 = addr (a.sidecar+24) := by
    rw [arg4];exact (BitVec.ofNat_add ..).symm
  have got4 : e.prog.evalInst (instrs a.preset)[4]! s4 = s5 := by
    obtain ⟨perm,read⟩ := atField he ha H4 he.sideFit he.sideApart (fun _ hp => Or.inl hp) 24 (by omega)
    rw [← arg4] at perm read
    change e.prog.evalInst (field 9 0 (addr 24)) s4 = _
    rw [loadField _ _ _ _ _ perm,read]
    simp only [s5,cells,hf,reduceCtorEq,ite_false]
  have f4 : Fragment e s4 s5 (rd e 4 (a.sidecar+24)) :=
    one (s := s4) (i := ⟨4,by decide⟩) hi loaded h.running at4 rfl rfl got4
      (Event.mk.injEq .. |>.mpr ⟨at4,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in4,rfl⟩)
  have got5 : e.prog.evalInst (instrs a.preset)[5]! s5 = (if cells m a = 0 then s5.setPC (s5.pc+36) else s6) := by
    change e.prog.evalInst (.cbz .W64 false (r 9) 36) s5 = _
    rw [checkZero]
    have z : get s5 9 = 0 ↔ cells m a = 0 := by
      simp [s5,getNext,getPutSame,sameNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cb]
    simp only [z,s6]
  have f5 : Fragment e s5 (if cells m a = 0 then s5.setPC (s5.pc+36) else s6) (quiet e 5) :=
    one (s := s5) (i := ⟨5,by decide⟩) hi loaded h.running at5 rfl rfl got5
      (Event.mk.injEq .. |>.mpr ⟨at5,rfl,rfl,rfl⟩)
  have H6 : Ready e a 6 s6 := by
    refine ⟨at6,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
    · intro j lo up
      simp only [s0,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  have arg6 : get s6 1 = addr a.source := by
    simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,slotArg]
  have in6 : get s6 1 + 208 = addr (a.source+208) := by
    rw [arg6];exact (BitVec.ofNat_add ..).symm
  have got6 : e.prog.evalInst (instrs a.preset)[6]! s6 = s7 := by
    obtain ⟨perm,read⟩ := atField he ha H6 he.sourceFit he.sourceApart (fun _ hp => Or.inr hp) 208 (by omega)
    rw [← arg6] at perm read
    change e.prog.evalInst (field 10 1 (addr 208)) s6 = _
    rw [loadField _ _ _ _ _ perm,read]
    simp only [s7,commits,hf,reduceCtorEq,ite_false]
  have f6 : Fragment e s6 s7 (rd e 6 (a.source+208)) :=
    one (s := s6) (i := ⟨6,by decide⟩) hi loaded h.running at6 rfl rfl got6
      (Event.mk.injEq .. |>.mpr ⟨at6,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in6,rfl⟩)
  have got7 : e.prog.evalInst (instrs a.preset)[7]! s7 = s8 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s7 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutSame,getPutOther]
  have f7 : Fragment e s7 s8 (quiet e 7) :=
    one (s := s7) (i := ⟨7,by decide⟩) hi loaded h.running at7 rfl rfl got7
      (Event.mk.injEq .. |>.mpr ⟨at7,rfl,rfl,rfl⟩)
  have got8 : e.prog.evalInst (instrs a.preset)[8]! s8 = (if ¬cells m a = commits m a then s8.setPC (s8.pc+24) else s9) := by
    change e.prog.evalInst (.bCond .NE 24) s8 = _
    rw [condJump]
    change (if ConditionHolds .NE (AddWithCarry64 (addr (cells m a)) (~~~addr (commits m a)) true).2 then _ else _) = _
    simp only [neq _ (commits m a) cb (by have := he.commitsBound;omega),decide_eq_true_eq] <;> rfl
  have f8 : Fragment e s8 (if ¬cells m a = commits m a then s8.setPC (s8.pc+24) else s9) (quiet e 8) :=
    one (s := s8) (i := ⟨8,by decide⟩) hi loaded h.running at8 rfl rfl got8
      (Event.mk.injEq .. |>.mpr ⟨at8,rfl,rfl,rfl⟩)
  have H9 : Ready e a 9 s9 := by
    refine ⟨at9,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
    · intro j lo up
      simp only [s0,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  have arg9 : get s9 0 = addr a.sidecar := by
    simp (config := {decide := true}) only [s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,peerArg]
  have in9 : get s9 0 + 40 = addr (a.sidecar+40) := by
    rw [arg9];exact (BitVec.ofNat_add ..).symm
  have got9 : e.prog.evalInst (instrs a.preset)[9]! s9 = s10 := by
    obtain ⟨perm,read⟩ := atField he ha H9 he.sideFit he.sideApart (fun _ hp => Or.inl hp) 40 (by omega)
    rw [← arg9] at perm read
    change e.prog.evalInst (field 10 0 (addr 40)) s9 = _
    rw [loadField _ _ _ _ _ perm,read]
    simp only [s10,proofs,hf,reduceCtorEq,ite_false]
  have f9 : Fragment e s9 s10 (rd e 9 (a.sidecar+40)) :=
    one (s := s9) (i := ⟨9,by decide⟩) hi loaded h.running at9 rfl rfl got9
      (Event.mk.injEq .. |>.mpr ⟨at9,rfl,congrArg (fun p => [DataAccess.mk false p 8]) in9,rfl⟩)
  have got10 : e.prog.evalInst (instrs a.preset)[10]! s10 = s11 := by
    change e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s10 = _
    rw [cmpStep]
    simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutSame,getPutOther]
  have f10 : Fragment e s10 s11 (quiet e 10) :=
    one (s := s10) (i := ⟨10,by decide⟩) hi loaded h.running at10 rfl rfl got10
      (Event.mk.injEq .. |>.mpr ⟨at10,rfl,rfl,rfl⟩)
  have got11 : e.prog.evalInst (instrs a.preset)[11]! s11 = (if ¬cells m a = proofs m a then s11.setPC (s11.pc+12) else s12) := by
    change e.prog.evalInst (.bCond .NE 12) s11 = _
    rw [condJump]
    change (if ConditionHolds .NE (AddWithCarry64 (addr (cells m a)) (~~~addr (proofs m a)) true).2 then _ else _) = _
    simp only [neq _ (proofs m a) cb (by have := he.proofsBound;omega),decide_eq_true_eq] <;> rfl
  have f11 : Fragment e s11 (if ¬cells m a = proofs m a then s11.setPC (s11.pc+12) else s12) (quiet e 11) :=
    one (s := s11) (i := ⟨11,by decide⟩) hi loaded h.running at11 rfl rfl got11
      (Event.mk.injEq .. |>.mpr ⟨at11,rfl,rfl,rfl⟩)
  rw [result_gloas he hf,footprint]
  by_cases c0 : ¬index m a < 128
  · rw [ite_eq_left c0] at f3
    have way : route m a = .indexHigh := by unfold route; rw [ite_eq_right c0]
    have H : Ready e a 14 (s3.setPC (s3.pc+44)) := by
      refine ⟨pcForward at3 44 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
      · intro j lo up
        simp only [s0,s3,s2,s1,getPc,getPS,getM,getNext,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
    obtain ⟨final,w,post⟩ := reject he ha H
    rw [way];exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ w)))),post⟩
  rw [ite_eq_right c0] at f3
  have c0 := Decidable.of_not_not c0
  by_cases c1 : cells m a = 0
  · rw [ite_eq_left c1] at f5
    have way : route m a = .empty := by unfold route; rw [ite_eq_left c0, ite_eq_left c1]
    have H : Ready e a 14 (s5.setPC (s5.pc+36)) := by
      refine ⟨pcForward at5 36 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
      · intro j lo up
        simp only [s0,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
    obtain ⟨final,w,post⟩ := reject he ha H
    rw [way];exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ w)))))),post⟩
  rw [ite_eq_right c1] at f5
  by_cases c2 : ¬cells m a = commits m a
  · rw [ite_eq_left c2] at f8
    have way : route m a = .mismatch := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_right c2]
    have H : Ready e a 14 (s8.setPC (s8.pc+24)) := by
      refine ⟨pcForward at8 24 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
      · intro j lo up
        simp only [s0,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
    obtain ⟨final,w,post⟩ := reject he ha H
    rw [way];exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ w))))))))),post⟩
  rw [ite_eq_right c2] at f8
  have c2 := Decidable.of_not_not c2
  by_cases c3 : ¬cells m a = proofs m a
  · rw [ite_eq_left c3] at f11
    have way : route m a = .badProofs := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_left c2, ite_eq_right c3]
    have H : Ready e a 14 (s11.setPC (s11.pc+12)) := by
      refine ⟨pcForward at11 12 (by decide),h.running,rfl,rfl,rfl,?_,?_⟩
      · simp (config := {decide := true}) only [s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
      · intro j lo up
        simp only [s0,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
          getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
          getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
    obtain ⟨final,w,post⟩ := reject he ha H
    rw [way];exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ w)))))))))))),post⟩
  rw [ite_eq_right c3] at f11
  have c3 := Decidable.of_not_not c3
  have way : route m a = .valid := by unfold route; rw [ite_eq_left c0, ite_eq_right c1, ite_eq_left c2, ite_eq_left c3]
  have H : Ready e a 12 s12 := by
    refine ⟨at12,h.running,rfl,rfl,rfl,?_,?_⟩
    · simp (config := {decide := true}) only [s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,getPutOther,output]
    · intro j lo up
      simp only [s0,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,getPc,getPS,getM,getNext,
        getPutOther _ _ _ _ (apartReg lo up (by decide : 9 < 18)),
        getPutOther _ _ _ _ (apartReg lo up (by decide : 10 < 18))]
  obtain ⟨final,w,post⟩ := yes he ha _ H
  rw [way];exact ⟨final,(f0 _ _ (f1 _ _ (f2 _ _ (f3 _ _ (f4 _ _ (f5 _ _ (f6 _ _ (f7 _ _ (f8 _ _ (f9 _ _ (f10 _ _ (f11 _ _ w)))))))))))),post⟩

end Lantern.ARM64.SidecarGloas
