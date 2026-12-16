import LanternProofs.ARM64.SidecarFulu.Setup

namespace Lantern.Proofs.ARM64.SidecarFulu

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 12000

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false


variable {e : Env} {a : Args} {m : Lantern.Reference.Memory}
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (get r put getPutSame getPutOther getNext getPc regOp cmpStep subC subZ movZ movZStep)
open Lantern.ARM64.SidecarGloas (field loadField getPS apartReg)


def checks (e : Env) (a : Args) : Outcome → List Event
  | .high => [row e 44 [⟨false,addr (a.sidecar+8),8⟩],
    row e 48,
    row e 52]
  | .empty => [row e 44 [⟨false,addr (a.sidecar+8),8⟩],
    row e 48,
    row e 52,
    row e 56 [⟨false,addr (a.sidecar+40),8⟩],
    row e 60]
  | _ => [row e 44 [⟨false,addr (a.sidecar+8),8⟩],
    row e 48,
    row e 52,
    row e 56 [⟨false,addr (a.sidecar+40),8⟩],
    row e 60]

def trace (e : Env) (a : Args) (c : BitVec 64) (xs : List Event) (o : Outcome) :=
  startTrace e a ++ (checks e a o ++
    (if o = .high ∨ o = .empty then endTrace e a else
      setupTrace e a ++ (row e 88 [] (some c) :: xs ++ postTrace e a o)))

def Result (e : Env) (m : Lantern.Reference.Memory) (a : Args) (c : BitVec 64) (xs : List Event) :=
  (outcome m a ≠ .high → outcome m a ≠ .empty → Observed e m a c xs) ∧
  Runs e m a e.state (ref m a).toNat (trace e a c xs (outcome m a))

private theorem postCases (m : Lantern.Reference.Memory) (a : Args) :
    postPath m a ≠ .high ∧ postPath m a ≠ .empty := by
  unfold postPath
  repeat' first | split | decide

theorem execution {c : BitVec 64} (ha : Admit e m a) (l : Layout e a c)
    (hf : a.era = .fulu) (he : Entry m a) : ∃ xs, Result e m a c xs := by
  obtain ⟨s11,pre,h,pc11,source⟩ := start ha he
  have cm : commits m a < 2^64 := by have := he.commitsBound;omega
  have sp := h.sp
  have run := h.running
  have loaded := h.mem.frame.loaded
  let s12 := (put s11 9 (addr (index m a))).advancePC
  have arg11 : get s11 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got11 : e.prog.evalInst (field 9 19 (addr 8)) s11 = s12 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      8 (by rw [sideSize hf];decide)
    change s11.mem.canRead _ _ = true at permit
    change s11.mem.read64 _ = _ at read
    rw [← arg11] at permit read
    rw [loadField _ s11 _ _ _ permit,read]
    simp only [s12,index,hf,ite_true] <;> rfl
  have in11 : get s11 19 + addr 8 = addr (a.sidecar+8) := by
    rw [arg11];exact (BitVec.ofNat_add ..).symm
  have pc12 : s12.pc = wrapperPC e 48 := by
    change s11.pc + 4#64 = _
    rw [pc11,advancePc]
  have f11 : Prefix e s11 s12 [row e 44 [⟨false,addr (a.sidecar+8),8⟩]] := by
    have frag := flatOne (s := s11) (i := (field 9 19 (addr 8))) (off := 44) ha.matching loaded run pc11 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got11
    have ev : e.mkEvent (field 9 19 (addr 8)) s11 = row e 44 [⟨false,addr (a.sidecar+8),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc11,sp,congrArg (fun p => [DataAccess.mk false p 8]) in11,rfl⟩
    rw [ev] at frag
    exact frag

  let s13 := (s12.setPState (AddWithCarry64 (addr (index m a)) (~~~128) true).2).advancePC
  have got12 : e.prog.evalInst (.addSubImm .W64 .SUBS .xzr (r 9) 128 false) s12 = s13 := by
    change (s12.setPState (AddWithCarry64 (get s12 9) (~~~128) true).2).advancePC = _
    simp (config := {decide := true}) only [s13,s12,getNext,getPutSame]
  have pc13 : s13.pc = wrapperPC e 52 := by
    change s12.pc + 4#64 = _
    rw [pc12,advancePc]
  have f12 : Prefix e s12 s13 [row e 48] := by
    have frag := flatOne (s := s12) (i := (.addSubImm .W64 .SUBS .xzr (r 9) 128 false)) (off := 48) ha.matching loaded run pc12 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got12
    have ev : e.mkEvent (.addSubImm .W64 .SUBS .xzr (r 9) 128 false) s12 = row e 48 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc12,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  let s14 := s13.advancePC
  have got13 : e.prog.evalInst (.bCond .CS 88) s13 = (if ¬index m a < 128 then (s13.setPC (s13.pc+88)) else s14) := by
    change (if ConditionHolds .CS (AddWithCarry64 (addr (index m a)) (~~~128) true).2 then _ else _) = _
    have bound : index m a < 2^64 := GetBlobParameters.u64At_lt _ _
    simp only [ConditionHolds,subC,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,Nat.not_lt] <;> rfl
  have pc14 : s14.pc = wrapperPC e 56 := by
    change s13.pc + 4#64 = _
    rw [pc13,advancePc]
  have f13 : Prefix e s13 (if ¬index m a < 128 then (s13.setPC (s13.pc+88)) else s14) [row e 52] := by
    have frag := flatOne (s := s13) (i := (.bCond .CS 88)) (off := 52) ha.matching loaded run pc13 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got13
    have ev : e.mkEvent (.bCond .CS 88) s13 = row e 52 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc13,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  have H13 : Ready e m a (s13.setPC (s13.pc+88)) := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s13,s12,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  have dest13 : (s13.setPC (s13.pc+88)).pc = wrapperPC e 140 := by
    change s13.pc + addr 88 = _
    rw [pc13,wrapperPC,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  let s15 := (put s14 9 (addr (commits m a))).advancePC
  have arg14 : get s14 19 = addr a.sidecar := by
    simp (config := {decide := true}) only [s14,s13,s12,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.side]
  have got14 : e.prog.evalInst (field 9 19 (addr 40)) s14 = s15 := by
    obtain ⟨permit,read⟩ := h.mem.read ha he.sideFit he.sideApart (fun _ h => Or.inl h)
      40 (by rw [sideSize hf];decide)
    change s14.mem.canRead _ _ = true at permit
    change s14.mem.read64 _ = _ at read
    rw [← arg14] at permit read
    rw [loadField _ s14 _ _ _ permit,read]
    simp only [s15,commits,hf,ite_true] <;> rfl
  have in14 : get s14 19 + addr 40 = addr (a.sidecar+40) := by
    rw [arg14];exact (BitVec.ofNat_add ..).symm
  have pc15 : s15.pc = wrapperPC e 60 := by
    change s14.pc + 4#64 = _
    rw [pc14,advancePc]
  have f14 : Prefix e s14 s15 [row e 56 [⟨false,addr (a.sidecar+40),8⟩]] := by
    have frag := flatOne (s := s14) (i := (field 9 19 (addr 40))) (off := 56) ha.matching loaded run pc14 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got14
    have ev : e.mkEvent (field 9 19 (addr 40)) s14 = row e 56 [⟨false,addr (a.sidecar+40),8⟩] := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc14,sp,congrArg (fun p => [DataAccess.mk false p 8]) in14,rfl⟩
    rw [ev] at frag
    exact frag
  let s16 := s15.advancePC
  have got15 : e.prog.evalInst (.cbz .W64 false (r 9) 80) s15 = (if commits m a = 0 then (s15.setPC (s15.pc+80)) else s16) := by
    rw [checkZero]
    have z : get s15 9 = 0 ↔ commits m a = 0 := by
      simp [s15,getNext,getPutSame,sameNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt cm]
    simp only [z,s16]
  have pc16 : s16.pc = wrapperPC e 64 := by
    change s15.pc + 4#64 = _
    rw [pc15,advancePc]
  have f15 : Prefix e s15 (if commits m a = 0 then (s15.setPC (s15.pc+80)) else s16) [row e 60] := by
    have frag := flatOne (s := s15) (i := (.cbz .W64 false (r 9) 80)) (off := 60) ha.matching loaded run pc15 (by decide)
      (by cases a.preset <;> decide) (by cases a.preset <;> decide) rfl rfl got15
    have ev : e.mkEvent (.cbz .W64 false (r 9) 80) s15 = row e 60 := by
      rw [ha.matching.mkEvent]
      exact Event.mk.injEq .. |>.mpr ⟨pc15,sp,rfl,rfl⟩
    rw [ev] at frag
    exact frag
  have H15 : Ready e m a (s15.setPC (s15.pc+80)) := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s15,s14,s13,s12,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]
  have dest15 : (s15.setPC (s15.pc+80)).pc = wrapperPC e 140 := by
    change s15.pc + addr 80 = _
    rw [pc15,wrapperPC,BitVec.add_assoc,← BitVec.ofNat_add]; rfl
  have H16 : Ready e m a s16 := by
    refine ⟨sp,run,h.mem,h.fp,?_,?_,?_⟩
    all_goals simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getM,getPS,getPc,getPutSame,getPutOther,h.platform,h.side,h.output]

  by_cases hi : index m a < 128
  · rw [ite_eq_right (fun hn => hn hi)] at f13
    by_cases hz : commits m a = 0
    · rw [ite_eq_left hz] at f15
      have way : outcome m a = .empty := by rw [outcome,ite_eq_left hi,ite_eq_left hz]
      refine ⟨[],fun _ h => (h way).elim,?_⟩
      rw [result_fulu he hf,way]
      exact Runs.prepend pre (Runs.prepend (((((f11.append f12).append f13).append f14).append f15)) (no ha H15 dest15))
    rw [ite_eq_right hz] at f15
    have src : get s16 20 = addr a.source := by
      simp (config := {decide := true}) only [s16,s15,s14,s13,s12,getNext,getM,getPS,getPc,getPutSame,getPutOther,source]
    obtain ⟨s22,init,h22,pc22,x,y,z,ep⟩ := setup ha hf he H16 pc16 src
    obtain ⟨s23,xs,hw,h23,pc23,val,obs⟩ := invoke ha l he hf pc22 h22 x y z ep
    have way : outcome m a = postPath m a := by
      rw [outcome,ite_eq_left hi,ite_eq_right hz]
      simp only [postPath,ite_not]
    have post := resume ha hf he h23 pc23 val
    refine ⟨xs,fun _ _ => obs,?_⟩
    rw [result_fulu he hf,way]
    have w := Runs.prepend pre (Runs.prepend (((((f11.append f12).append f13).append f14).append f15)) (Runs.prepend init (Runs.prepend hw post)))
    cases p : postPath m a <;> rw [p] at w
    · exact ((postCases m a).1 p).elim
    · exact ((postCases m a).2 p).elim
    all_goals exact w
  · rw [ite_eq_left hi] at f13
    have way : outcome m a = .high := by rw [outcome,ite_eq_right hi]
    refine ⟨[],fun h => (h way).elim,?_⟩
    rw [result_fulu he hf,way]
    exact Runs.prepend pre (Runs.prepend (((f11.append f12).append f13)) (no ha H13 dest13))

end Lantern.Proofs.ARM64.SidecarFulu
