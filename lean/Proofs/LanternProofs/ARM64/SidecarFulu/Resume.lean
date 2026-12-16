import LanternProofs.ARM64.SidecarFulu.Finish

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)

theorem evalLoadSp (prog : Program) (s : State) (rt : Reg) (off : Lantern.Reference.Address)
    (hal : s.spAligned = true) (hp : s.mem.canRead (s.sp + off) 8 = true) :
    prog.evalInst (.ldr .W64 .X64 false rt (.Offset .sp off)) s =
      (s.writeReg64 rt (s.mem.read64 (s.sp + off))).advancePC := by
  dsimp only [Arm64.Program.evalInst, execInstWithSvc, execLdr]
  rw [show checkAddrSPAligned s (.Offset .sp off) = true from hal]
  dsimp only [evalAddrMode, State.readReg64, MemWidth.bytes]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ite_false]
  rfl

theorem sameNat (x y : BitVec 64) : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩

theorem condJump (p : Program) (s : State) (off : BitVec 64) :
    p.evalInst (.bCond .NE off) s =
      if ConditionHolds .NE s.pstate then s.setPC (s.pc + off) else s.advancePC := by rfl

theorem neq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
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

theorem checkZero (p : Program) (s : State) :
    p.evalInst (.cbz .W64 false (r 9) 80) s =
      if get s 9 = 0 then s.setPC (s.pc+80) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq] <;> rfl

private theorem condHI (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, subC, subZ]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega


def postTrace (e : Env) (a : Args) : Outcome → List Event
  | .excess => [row e 92 [⟨false,addr (a.sidecar+40),8⟩],
    row e 96 [⟨false,addr (frameBase e+112),8⟩],
    row e 100,
    row e 104] ++ endTrace e a
  | .mismatch => [row e 92 [⟨false,addr (a.sidecar+40),8⟩],
    row e 96 [⟨false,addr (frameBase e+112),8⟩],
    row e 100,
    row e 104,
    row e 108 [⟨false,addr (a.sidecar+24),8⟩],
    row e 112,
    row e 116] ++ endTrace e a
  | .badProofs => [row e 92 [⟨false,addr (a.sidecar+40),8⟩],
    row e 96 [⟨false,addr (frameBase e+112),8⟩],
    row e 100,
    row e 104,
    row e 108 [⟨false,addr (a.sidecar+24),8⟩],
    row e 112,
    row e 116,
    row e 120 [⟨false,addr (a.sidecar+56),8⟩],
    row e 124,
    row e 128] ++ endTrace e a
  | .valid => [row e 92 [⟨false,addr (a.sidecar+40),8⟩],
    row e 96 [⟨false,addr (frameBase e+112),8⟩],
    row e 100,
    row e 104,
    row e 108 [⟨false,addr (a.sidecar+24),8⟩],
    row e 112,
    row e 116,
    row e 120 [⟨false,addr (a.sidecar+56),8⟩],
    row e 124,
    row e 128,
    row e 132,
    row e 136 [⟨true,addr a.out,8⟩]] ++ endTrace e a
  | _ => endTrace e a

def postPath (m : Lantern.Reference.Memory) (a : Args) : Outcome :=
  if ¬commits m a ≤ limit m a then .excess
  else if ¬cells m a = commits m a then .mismatch
  else if ¬proofs m a = commits m a then .badProofs else .valid

theorem resume (ha : Admit e m a) (hf : a.era = .fulu) (he : Entry m a)
    {s23 : State} (h : Ready e m a s23) (pc23 : s23.pc = wrapperPC e 92)
    (val : s23.mem.read64 (addr (frameBase e+112)) = addr (limit m a)) :
    Runs e m a s23 (if postPath m a = .valid then 1 else 0) (postTrace e a (postPath m a)) := by
  have cm : commits m a < 2^64 := by have := he.commitsBound;omega
  have sp := h.sp
  have run := h.running
  have loaded := h.mem.frame.loaded
  let s24 := (put s23 9 (addr (commits m a))).advancePC
  have arg23 : get s23 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got23 : e.prog.evalInst (field 9 19 (addr 40)) s23 = s24 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      40 (by rw [sideSize hf];decide)
    change s23.mem.canRead _ _ = true at permit
    change s23.mem.read64 _ = _ at read
    rw [← arg23] at permit read
    rw [loadField _ s23 _ _ _ permit,read]
    simp only [s24,commits,hf,ite_true] <;> rfl
  have in23 : get s23 19 + addr 40 = addr (a.sidecar+40) := by
    rw [arg23];exact (BitVec.ofNat_add ..).symm
  have pc24 : s24.pc = wrapperPC e 96 := by
    change s23.pc + 4#64 = _
    rw [pc23,advancePc]
  have f23 : Prefix e s23 s24 [row e 92 [⟨false,addr (a.sidecar+40),8⟩]] := by
    have frag := flatOne (s := s23) (i := (field 9 19 (addr 40))) (off := 92) ha.matching loaded run pc23 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got23
    have ev : e.mkEvent (field 9 19 (addr 40)) s23 = row e 92 [⟨false,addr (a.sidecar+40),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc23,sp,congrArg (fun p => [DataAccess.mk false p 8]) in23,rfl⟩
    rw [ev] at frag
    exact frag

  let s25 := (put s24 10 (addr (limit m a))).advancePC
  have arg24 : s24.sp + (112 : BitVec 64) = addr (frameBase e+112) := by
    change s23.sp + addr 112 = _
    rw [sp,frameAddress]
  have got24 : e.prog.evalInst (.ldr .W64 .X64 false (r 10) (.Offset .sp 112)) s24 = s25 := by
    have aligned := frameSpAligned (s := s24) ha sp
    have perm : s24.mem.canRead (s24.sp+(112 : BitVec 64)) 8 = true := by
      rw [arg24];exact slotCanRead ha h.mem.frame (k:=112) (by decide)
    have rd24 : s24.mem.read64 (s24.sp+(112 : BitVec 64)) = addr (limit m a) := by rw [arg24];exact val
    rw [evalLoadSp _ _ _ _ aligned perm,rd24]
  have pc25 : s25.pc = wrapperPC e 100 := by
    change s24.pc + 4#64 = _
    rw [pc24,advancePc]
  have f24 : Prefix e s24 s25 [row e 96 [⟨false,addr (frameBase e+112),8⟩]] := by
    have frag := flatOne (s := s24) (i := (.ldr .W64 .X64 false (r 10) (.Offset .sp 112))) (off := 96) ha.matching loaded run pc24 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got24
    have ev : e.mkEvent (.ldr .W64 .X64 false (r 10) (.Offset .sp 112)) s24 = row e 96 [⟨false,addr (frameBase e+112),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc24,sp,congrArg (fun p => [DataAccess.mk false p 8]) arg24,rfl⟩
    rw [ev] at frag
    exact frag
  let s26 := (s25.setPState (AddWithCarry64 (addr (commits m a)) (~~~addr (limit m a)) true).2).advancePC
  have got25 : e.prog.evalInst (regOp .SUBS .xzr (r 9) (r 10)) s25 = s26 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,s26]
  have pc26 : s26.pc = wrapperPC e 104 := by
    change s25.pc + 4#64 = _
    rw [pc25,advancePc]
  have f25 : Prefix e s25 s26 [row e 100] := by
    have frag := flatOne (s := s25) (i := (regOp .SUBS .xzr (r 9) (r 10))) (off := 100) ha.matching loaded run pc25 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got25
    have ev : e.mkEvent (regOp .SUBS .xzr (r 9) (r 10)) s25 = row e 100 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc25,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s27 := s26.advancePC
  have got26 : e.prog.evalInst (.bCond .HI 36) s26 = (if ¬commits m a ≤ limit m a then (s26.setPC (s26.pc+36)) else s27) := by
    change (if ConditionHolds .HI (AddWithCarry64 (addr (commits m a)) (~~~addr (limit m a)) true).2 then _ else _) = _
    simp only [condHI,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (limit_lt m a),
      Nat.mod_eq_of_lt cm,Nat.not_le] <;> rfl
  have pc27 : s27.pc = wrapperPC e 108 := by
    change s26.pc + 4#64 = _
    rw [pc26,advancePc]
  have f26 : Prefix e s26 (if ¬commits m a ≤ limit m a then (s26.setPC (s26.pc+36)) else s27) [row e 104] := by
    have frag := flatOne (s := s26) (i := (.bCond .HI 36)) (off := 104) ha.matching loaded run pc26 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got26
    have ev : e.mkEvent (.bCond .HI 36) s26 = row e 104 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc26,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  have H26 : Ready e m a (s26.setPC (s26.pc+36)) := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  have dest26 : (s26.setPC (s26.pc+36)).pc = wrapperPC e 140 := by
    change s26.pc + addr 36 = _
    rw [pc26,wrapperPC,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  let s28 := (put s27 10 (addr (cells m a))).advancePC
  have arg27 : get s27 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got27 : e.prog.evalInst (field 10 19 (addr 24)) s27 = s28 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      24 (by rw [sideSize hf];decide)
    change s27.mem.canRead _ _ = true at permit
    change s27.mem.read64 _ = _ at read
    rw [← arg27] at permit read
    rw [loadField _ s27 _ _ _ permit,read]
    simp only [s28,cells,hf,ite_true] <;> rfl
  have in27 : get s27 19 + addr 24 = addr (a.sidecar+24) := by
    rw [arg27];exact (BitVec.ofNat_add ..).symm
  have pc28 : s28.pc = wrapperPC e 112 := by
    change s27.pc + 4#64 = _
    rw [pc27,advancePc]
  have f27 : Prefix e s27 s28 [row e 108 [⟨false,addr (a.sidecar+24),8⟩]] := by
    have frag := flatOne (s := s27) (i := (field 10 19 (addr 24))) (off := 108) ha.matching loaded run pc27 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got27
    have ev : e.mkEvent (field 10 19 (addr 24)) s27 = row e 108 [⟨false,addr (a.sidecar+24),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc27,sp,congrArg (fun p => [DataAccess.mk false p 8]) in27,rfl⟩
    rw [ev] at frag
    exact frag
  let s29 := (s28.setPState (AddWithCarry64 (addr (cells m a)) (~~~addr (commits m a)) true).2).advancePC
  have got28 : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 9)) s28 = s29 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,s29]
  have pc29 : s29.pc = wrapperPC e 116 := by
    change s28.pc + 4#64 = _
    rw [pc28,advancePc]
  have f28 : Prefix e s28 s29 [row e 112] := by
    have frag := flatOne (s := s28) (i := (regOp .SUBS .xzr (r 10) (r 9))) (off := 112) ha.matching loaded run pc28 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got28
    have ev : e.mkEvent (regOp .SUBS .xzr (r 10) (r 9)) s28 = row e 112 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc28,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s30 := s29.advancePC
  have got29 : e.prog.evalInst (.bCond .NE 24) s29 = (if ¬cells m a = commits m a then (s29.setPC (s29.pc+24)) else s30) := by
    rw [condJump]
    change (if ConditionHolds .NE (AddWithCarry64 (addr (cells m a)) (~~~addr (commits m a)) true).2 then _ else _) = _
    simp only [neq (cells m a) _ (by have := he.cellsBound; omega) cm,decide_eq_true_eq] <;> rfl
  have pc30 : s30.pc = wrapperPC e 120 := by
    change s29.pc + 4#64 = _
    rw [pc29,advancePc]
  have f29 : Prefix e s29 (if ¬cells m a = commits m a then (s29.setPC (s29.pc+24)) else s30) [row e 116] := by
    have frag := flatOne (s := s29) (i := (.bCond .NE 24)) (off := 116) ha.matching loaded run pc29 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got29
    have ev : e.mkEvent (.bCond .NE 24) s29 = row e 116 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc29,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  have H29 : Ready e m a (s29.setPC (s29.pc+24)) := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s29,s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  have dest29 : (s29.setPC (s29.pc+24)).pc = wrapperPC e 140 := by
    change s29.pc + addr 24 = _
    rw [pc29,wrapperPC,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  let s31 := (put s30 10 (addr (proofs m a))).advancePC
  have arg30 : get s30 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [s30,s29,s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got30 : e.prog.evalInst (field 10 19 (addr 56)) s30 = s31 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      56 (by rw [sideSize hf];decide)
    change s30.mem.canRead _ _ = true at permit
    change s30.mem.read64 _ = _ at read
    rw [← arg30] at permit read
    rw [loadField _ s30 _ _ _ permit,read]
    simp only [s31,proofs,hf,ite_true] <;> rfl
  have in30 : get s30 19 + addr 56 = addr (a.sidecar+56) := by
    rw [arg30];exact (BitVec.ofNat_add ..).symm
  have pc31 : s31.pc = wrapperPC e 124 := by
    change s30.pc + 4#64 = _
    rw [pc30,advancePc]
  have f30 : Prefix e s30 s31 [row e 120 [⟨false,addr (a.sidecar+56),8⟩]] := by
    have frag := flatOne (s := s30) (i := (field 10 19 (addr 56))) (off := 120) ha.matching loaded run pc30 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got30
    have ev : e.mkEvent (field 10 19 (addr 56)) s30 = row e 120 [⟨false,addr (a.sidecar+56),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc30,sp,congrArg (fun p => [DataAccess.mk false p 8]) in30,rfl⟩
    rw [ev] at frag
    exact frag
  let s32 := (s31.setPState (AddWithCarry64 (addr (proofs m a)) (~~~addr (commits m a)) true).2).advancePC
  have got31 : e.prog.evalInst (regOp .SUBS .xzr (r 10) (r 9)) s31 = s32 := by
    rw [cmpStep]
    simp (config := {decide := true}) only [s31,s30,s29,s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,s32]
  have pc32 : s32.pc = wrapperPC e 128 := by
    change s31.pc + 4#64 = _
    rw [pc31,advancePc]
  have f31 : Prefix e s31 s32 [row e 124] := by
    have frag := flatOne (s := s31) (i := (regOp .SUBS .xzr (r 10) (r 9))) (off := 124) ha.matching loaded run pc31 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got31
    have ev : e.mkEvent (regOp .SUBS .xzr (r 10) (r 9)) s31 = row e 124 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc31,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s33 := s32.advancePC
  have got32 : e.prog.evalInst (.bCond .NE 12) s32 = (if ¬proofs m a = commits m a then (s32.setPC (s32.pc+12)) else s33) := by
    rw [condJump]
    change (if ConditionHolds .NE (AddWithCarry64 (addr (proofs m a)) (~~~addr (commits m a)) true).2 then _ else _) = _
    simp only [neq (proofs m a) _ (by have := he.proofsBound; omega) cm,decide_eq_true_eq] <;> rfl
  have pc33 : s33.pc = wrapperPC e 132 := by
    change s32.pc + 4#64 = _
    rw [pc32,advancePc]
  have f32 : Prefix e s32 (if ¬proofs m a = commits m a then (s32.setPC (s32.pc+12)) else s33) [row e 128] := by
    have frag := flatOne (s := s32) (i := (.bCond .NE 12)) (off := 128) ha.matching loaded run pc32 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got32
    have ev : e.mkEvent (.bCond .NE 12) s32 = row e 128 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc32,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  have H32 : Ready e m a (s32.setPC (s32.pc+12)) := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s32,s31,s30,s29,s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  have dest32 : (s32.setPC (s32.pc+12)).pc = wrapperPC e 140 := by
    change s32.pc + addr 12 = _
    rw [pc32,wrapperPC,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  have H33 : Ready e m a s33 := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s33,s32,s31,s30,s29,s28,s27,s26,s25,s24,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  unfold postPath
  by_cases c26 : ¬commits m a ≤ limit m a
  · rw [ite_eq_left c26] at f26 ⊢
    exact Runs.prepend ((((f23.append f24).append f25).append f26)) (no ha H26 dest26)
  rw [ite_eq_right c26] at f26 ⊢
  by_cases c29 : ¬cells m a = commits m a
  · rw [ite_eq_left c29] at f29 ⊢
    exact Runs.prepend (((((((f23.append f24).append f25).append f26).append f27).append f28).append f29)) (no ha H29 dest29)
  rw [ite_eq_right c29] at f29 ⊢
  by_cases c32 : ¬proofs m a = commits m a
  · rw [ite_eq_left c32] at f32 ⊢
    exact Runs.prepend ((((((((((f23.append f24).append f25).append f26).append f27).append f28).append f29).append f30).append f31).append f32)) (no ha H32 dest32)
  rw [ite_eq_right c32] at f32 ⊢
  exact Runs.prepend (ys := [row e 132,
    row e 136 [⟨true,addr a.out,8⟩]] ++ endTrace e a) ((((((((((f23.append f24).append f25).append f26).append f27).append f28).append f29).append f30).append f31).append f32)) (yes ha he H33 pc33)

end Lantern.Proofs.ARM64.SidecarFulu
