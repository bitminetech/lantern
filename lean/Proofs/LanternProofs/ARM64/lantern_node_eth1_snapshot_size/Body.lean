import LanternProofs.ARM64.lantern_node_eth1_snapshot_size.Loop

namespace Lantern.Proofs.ARM64.lantern_node_eth1_snapshot_size

open Arm64 Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1SnapshotSize Lantern.Models
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision

set_option maxRecDepth 4096
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false


variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State}

def baseTrace (e : Env) (a : Args) :=
  [quietEvent e 0,quietEvent e 1,quietEvent e 2,quietEvent e 3,readEvent e 4 a.view,quietEvent e 5,
    quietEvent e 6]

def activeTrace (e : Env) (a : Args) :=
  [readEvent e 7 (a.view+1088),readEvent e 8 (a.view+1104),readEvent e 9 (a.view+40),
    quietEvent e 10,quietEvent e 11,quietEvent e 12,quietEvent e 13,quietEvent e 14,
    readEvent e 15 (a.view+1120)]

def readTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  baseTrace e a ++ if active m a then activeTrace e a else []

theorem lowWord {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) (f : PState)
    (carry : f.c = (AddWithCarry64 (addr x) (~~~addr y) true).2.c) :
    (if f.c then addr x - addr y else 0) = addr (x-y) := by
  have vx : (addr x).toNat = x := Nat.mod_eq_of_lt hx
  have vy : (addr y).toNat = y := Nat.mod_eq_of_lt hy
  rw [carry,subC,vx,vy]
  by_cases h : y ≤ x
  · rw [decide_eq_true h,ite_eq_left rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by change (addr y).toNat ≤ (addr x).toNat;omega),vx,vy,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  · rw [decide_eq_false h,show x-y = 0 by omega];rfl

private theorem wordDiff (x y : Word) : x-y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· + y) h
    rw [BitVec.sub_add_cancel] at this
    exact this.trans (BitVec.zero_add y)
  · intro h
    rw [h,BitVec.sub_self];rfl

theorem upperWord {x : Nat} (hx : x < 2^64) (p : Preset) :
    let f := (AddWithCarry64 (addr x) (~~~16) true).2
    (if f.c && !f.z then (16 : Word) else addr x) = addr (min x (cap p)) := by
  dsimp only
  rw [subC,subZ,cap_eq,show (addr x).toNat = x from Nat.mod_eq_of_lt hx,
    show (16:Word).toNat = 16 from rfl]
  have zero : (addr x - 16 == 0) = decide (x = 16) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,wordDiff,← BitVec.toNat_inj,
      show (addr x).toNat = x from Nat.mod_eq_of_lt hx]
    rfl
  rw [zero]
  by_cases lo : x < 16
  · rw [decide_eq_false (Nat.not_le.mpr lo),Nat.min_eq_left (by omega)];rfl
  · rw [decide_eq_true (Nat.le_of_not_lt lo),Nat.min_eq_right (by omega)]
    by_cases eq : x = 16
    · rw [eq];rfl
    · rw [decide_eq_false eq];rfl

theorem statusEq (m : Lantern.Reference.Memory) (a : Args) :
    (AddWithCarry64 (addr (field m a 0)) (~~~1) true).2.z = decide (active m a) := by
  rw [subZ]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,wordDiff,← BitVec.toNat_inj,
    show (addr (field m a 0)).toNat = field m a 0 from Nat.mod_eq_of_lt (fieldLt ..)]
  rfl

private theorem readActive (he : Entry m a) (ha : admitted e m a) (p7 : At e s 7)
    (ptr : get s 0 = addr a.view) :
    ∃ t, At e t 16 ∧ get t 5 = addr (field m a 1088) ∧
      get t 2 = addr (min (pending m a) (cap a.preset)) ∧
      get t 3 = addr (field m a 1120) ∧ get t 4 = addr (field m a 40) ∧
      Fragment e s t (activeTrace e a) := by
  let s7 := s
  let s8 := (put s7 5 (addr (field m a 1088))).advancePC
  have p8 : At e s8 8 := (p7.write (d := 5) (by decide) _).next
  have w7 : Fragment e s7 s8 [readEvent e 7 (a.view+1088)] :=
    readWordStep (i := ⟨7,by decide⟩) ha p7 (ptr) rfl
      (readPerm ha (off := 0) (fieldFit he (d := 1088) (by unfold word;decide)) (by decide)
        (fun _ hw => ⟨1088,by unfold word;decide,hw⟩))
  let s9 := (put s8 10 (addr (field m a 1104))).advancePC
  have p9 : At e s9 9 := (p8.write (d := 10) (by decide) _).next
  have w8 : Fragment e s8 s9 [readEvent e 8 (a.view+1104)] :=
    readWordStep (i := ⟨8,by decide⟩) ha p8 (by simp (config := {decide := true}) only [s8,s7,getNext,getFlags,getPutSame,getPutOther,ptr]) rfl
      (readPerm ha (off := 0) (fieldFit he (d := 1104) (by unfold word;decide)) (by decide)
        (fun _ hw => ⟨1104,by unfold word;decide,hw⟩))
  let s10 := (put s9 4 (addr (field m a 40))).advancePC
  have p10 : At e s10 10 := (p9.write (d := 4) (by decide) _).next
  have w9 : Fragment e s9 s10 [readEvent e 9 (a.view+40)] :=
    readWordStep (i := ⟨9,by decide⟩) ha p9 (by simp (config := {decide := true}) only [s9,s8,s7,getNext,getFlags,getPutSame,getPutOther,ptr]) rfl
      (readPerm ha (off := 0) (fieldFit he (d := 40) (by unfold word;decide)) (by decide)
        (fun _ hw => ⟨40,by unfold word;decide,hw⟩))
  let s11 := ((put s10 2 (get s10 10 - get s10 4)).setPState ((AddWithCarry64 (get s10 10) (~~~get s10 4) true).2)).advancePC
  have p11 : At e s11 11 := ((p10.write (d := 2) (by decide) _).flags _).next
  have w10 := quietStep (i := ⟨10,by decide⟩) ha p10.frame p10.pc rfl rfl
    (show eval a.preset e.prog 10 s10 = s11 from subsRegStep _ _ 2 10 4) ⟨rfl,rfl⟩
  let s12 := (put s11 2 (if s11.pstate.c then get s11 2 else 0)).advancePC
  have p12 : At e s12 12 := (p11.write (d := 2) (by decide) _).next
  have w11 := quietStep (i := ⟨11,by decide⟩) ha p11.frame p11.pc rfl rfl
    (show eval a.preset e.prog 11 s11 = s12 from lowerStep ..) ⟨rfl,rfl⟩
  have pendingEq : get s12 2 = addr (pending m a) := by
    have x : get s10 10 = addr (field m a 1104) := by simp (config := {decide := true}) only [s10,s9,getNext,getFlags,getPutSame,getPutOther]
    have y : get s10 4 = addr (field m a 40) := by simp (config := {decide := true}) only [s10,getNext,getFlags,getPutSame,getPutOther]
    rw [show get s12 2 = _ from (getNext (put s11 2 (if s11.pstate.c then get s11 2 else 0)) 2).trans
      (getPutSame _ _ _ (by decide))]
    have sub : get s11 2 = get s10 10 - get s10 4 := by simp (config := {decide := true}) only [s11,getNext,getFlags,getPutSame,getPutOther]
    rw [sub,x,y]
    exact lowWord (fieldLt m a 1104) (fieldLt m a 40) s11.pstate (by rw [← x,← y];rfl)
  let s13 := (put s12 9 (16)).advancePC
  have p13 : At e s13 13 := (p12.write (d := 9) (by decide) _).next
  have w12 := quietStep (i := ⟨12,by decide⟩) ha p12.frame p12.pc rfl rfl
    (show eval a.preset e.prog 12 s12 = s13 from movZStep _ _ 9 16) ⟨rfl,rfl⟩
  let s14 := (s13.setPState ((AddWithCarry64 (get s13 2) (~~~get s13 9) true).2)).advancePC
  have p14 : At e s14 14 := (p13.flags _).next
  have w13 := quietStep (i := ⟨13,by decide⟩) ha p13.frame p13.pc rfl rfl
    (show eval a.preset e.prog 13 s13 = s14 from cmpStep _ _ 2 9) ⟨rfl,rfl⟩
  let s15 := (put s14 2 (if s14.pstate.c && !s14.pstate.z then get s14 9 else get s14 2)).advancePC
  have p15 : At e s15 15 := (p14.write (d := 2) (by decide) _).next
  have w14 := quietStep (i := ⟨14,by decide⟩) ha p14.frame p14.pc rfl rfl
    (show eval a.preset e.prog 14 s14 = s15 from upperStep ..) ⟨rfl,rfl⟩
  have capEq : get s15 2 = addr (min (pending m a) (cap a.preset)) := by
    have x : get s13 2 = addr (pending m a) := by simp (config := {decide := true}) only [s13,getNext,getFlags,getPutSame,getPutOther,pendingEq]
    have y : get s13 9 = 16 := by simp (config := {decide := true}) only [s13,getNext,getFlags,getPutSame,getPutOther]
    have lt : pending m a < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le ..) (fieldLt ..)
    have f : s14.pstate = (AddWithCarry64 (get s13 2) (~~~get s13 9) true).2 := rfl
    have z : get s15 2 = (if s14.pstate.c && !s14.pstate.z then get s13 9 else get s13 2) := by
      simp (config := {decide := true}) only [s15,s14,getNext,getFlags,getPutSame,getPutOther]
    rw [z,f,x,y]
    exact upperWord lt a.preset
  let s16 := (put s15 3 (addr (field m a 1120))).advancePC
  have p16 : At e s16 16 := (p15.write (d := 3) (by decide) _).next
  have w15 : Fragment e s15 s16 [readEvent e 15 (a.view+1120)] :=
    readWordStep (i := ⟨15,by decide⟩) ha p15 (by simp (config := {decide := true}) only [s15,s14,s13,s12,s11,s10,s9,s8,s7,getNext,getFlags,getPutSame,getPutOther,ptr]) rfl
      (readPerm ha (off := 0) (fieldFit he (d := 1120) (by unfold word;decide)) (by decide)
        (fun _ hw => ⟨1120,by unfold word;decide,hw⟩))
  refine ⟨s16,p16,?_,?_,?_,?_,?_⟩
  · simp (config := {decide := true}) only [s16,s15,s14,s13,s12,s11,s10,s9,s8,getNext,getFlags,getPutSame,getPutOther]
  · simp (config := {decide := true}) only [s16,getNext,getFlags,getPutSame,getPutOther,capEq]
  · simp (config := {decide := true}) only [s16,getNext,getFlags,getPutSame,getPutOther]
  · simp (config := {decide := true}) only [s16,s15,s14,s13,s12,s11,s10,getNext,getFlags,getPutSame,getPutOther]
  · exact fragmentAppend w7 (fragmentAppend w8 (fragmentAppend w9 (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 (fragmentAppend w13 (fragmentAppend w14 (w15))))))))

theorem counts (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 16 ∧ get t 5 = addr (blocks m a) ∧ get t 2 = addr (deposits m a) ∧
      get t 3 = addr (leaves m a) ∧ get t 4 = addr (first m a) ∧
      Fragment e e.state t (readTrace e m a) := by
  let s0 := e.state
  have p0 : At e s0 0 := ⟨CoreFrame.refl _, by
    change e.state.pc = e.base + addr 0
    simpa only [ha.1.offset] using ha.2.pc⟩
  have base : get s0 0 = addr a.view := ha.2.argRegs 0 (by simp [argsList])
  let s1 := (put s0 5 (0)).advancePC
  have p1 : At e s1 1 := (p0.write (d := 5) (by decide) _).next
  have w0 := quietStep (i := ⟨0,by decide⟩) ha p0.frame p0.pc rfl rfl
    (show eval a.preset e.prog 0 s0 = s1 from movZStep _ _ 5 0) ⟨rfl,rfl⟩
  let s2 := (put s1 2 (0)).advancePC
  have p2 : At e s2 2 := (p1.write (d := 2) (by decide) _).next
  have w1 := quietStep (i := ⟨1,by decide⟩) ha p1.frame p1.pc rfl rfl
    (show eval a.preset e.prog 1 s1 = s2 from movZStep _ _ 2 0) ⟨rfl,rfl⟩
  let s3 := (put s2 3 (0)).advancePC
  have p3 : At e s3 3 := (p2.write (d := 3) (by decide) _).next
  have w2 := quietStep (i := ⟨2,by decide⟩) ha p2.frame p2.pc rfl rfl
    (show eval a.preset e.prog 2 s2 = s3 from movZStep _ _ 3 0) ⟨rfl,rfl⟩
  let s4 := (put s3 4 (0)).advancePC
  have p4 : At e s4 4 := (p3.write (d := 4) (by decide) _).next
  have w3 := quietStep (i := ⟨3,by decide⟩) ha p3.frame p3.pc rfl rfl
    (show eval a.preset e.prog 3 s3 = s4 from movZStep _ _ 4 0) ⟨rfl,rfl⟩
  let s5 := (put s4 9 (addr (field m a 0))).advancePC
  have p5 : At e s5 5 := (p4.write (d := 9) (by decide) _).next
  have w4 : Fragment e s4 s5 [readEvent e 4 (a.view+0)] :=
    readWordStep (i := ⟨4,by decide⟩) ha p4 (by simp (config := {decide := true}) only [s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther,base]) rfl
      (readPerm ha (off := 0) (fieldFit he (d := 0) (by unfold word;decide)) (by decide)
        (fun _ hw => ⟨0,by unfold word;decide,hw⟩))
  let s6 := (s5.setPState ((AddWithCarry64 (get s5 9) (~~~1) true).2)).advancePC
  have p6 : At e s6 6 := (p5.flags _).next
  have w5 := quietStep (i := ⟨5,by decide⟩) ha p5.frame p5.pc rfl rfl
    (show eval a.preset e.prog 5 s5 = s6 from checkStep ..) ⟨rfl,rfl⟩
  have flag : s6.pstate.z = decide (active m a) := by
    change (AddWithCarry64 (get s5 9) (~~~1) true).2.z = _
    rw [show get s5 9 = addr (field m a 0) by simp (config := {decide := true}) only [s5,getNext,getFlags,getPutSame,getPutOther]]
    exact statusEq m a
  have pre := fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 (fragmentAppend w3 (fragmentAppend w4 (w5)))))
  unfold blocks deposits leaves first readTrace
  by_cases live : active m a
  · have step6 : eval a.preset e.prog 6 s6 = s6.advancePC := by
      change e.prog.evalInst (.bCond .NE 40) s6 = _
      rw [conditionNe,flag,decide_eq_true live];rfl
    have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl step6 ⟨rfl,rfl⟩
    obtain ⟨t,P,b,d,l,f,rest⟩ := readActive he ha p6.next (by rw [getNext];simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther,base])
    simp only [ite_eq_left live]
    exact ⟨t,P,b,d,l,f,fragmentAppend (fragmentAppend pre w6) rest⟩
  · have step6 : eval a.preset e.prog 6 s6 = s6.setPC (s6.pc+40) := by
      change e.prog.evalInst (.bCond .NE 40) s6 = _
      rw [conditionNe,flag,decide_eq_false live];rfl
    have w6 := quietStep (i := ⟨6,by decide⟩) ha p6.frame p6.pc rfl rfl step6 ⟨rfl,rfl⟩
    simp only [ite_eq_right live,List.append_nil]
    refine ⟨_,p6.forward 40 (by decide),?_,?_,?_,?_,fragmentAppend pre w6⟩
    all_goals rw [getPc]; simp (config := {decide := true}) only [s6,s5,s4,s3,s2,s1,getNext,getFlags,getPutSame,getPutOther] <;> rfl

def mathTrace (e : Env) :=
  [quietEvent e 16,quietEvent e 17,quietEvent e 18,quietEvent e 19,quietEvent e 20,quietEvent e 21]

def prefixTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  readTrace e m a ++ mathTrace e

theorem prepare (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t 22 ∧ get t 0 = addr (length m a) ∧ get t 5 = addr (blocks m a) ∧
      get t 2 = addr (deposits m a) ∧ get t 3 = addr (leaves m a) ∧ get t 4 = addr (first m a) ∧
      Fragment e e.state t (prefixTrace e m a) := by
  obtain ⟨s16,p16,b,d,l,f,pre⟩ := counts he ha
  let s17 := (put s16 0 (24)).advancePC
  have p17 : At e s17 17 := (p16.write (d := 0) (by decide) _).next
  have w16 := quietStep (i := ⟨16,by decide⟩) ha p16.frame p16.pc rfl rfl
    (show eval a.preset e.prog 16 s16 = s17 from movZStep _ _ 0 24) ⟨rfl,rfl⟩
  let s18 := (put s17 9 (88)).advancePC
  have p18 : At e s18 18 := (p17.write (d := 9) (by decide) _).next
  have w17 := quietStep (i := ⟨17,by decide⟩) ha p17.frame p17.pc rfl rfl
    (show eval a.preset e.prog 17 s17 = s18 from movZStep _ _ 9 88) ⟨rfl,rfl⟩
  let s19 := (put s18 0 (get s18 0 + get s18 5 * get s18 9)).advancePC
  have p19 : At e s19 19 := (p18.write (d := 0) (by decide) _).next
  have w18 := quietStep (i := ⟨18,by decide⟩) ha p18.frame p18.pc rfl rfl
    (show eval a.preset e.prog 18 s18 = s19 from scaleStep _ _ 5) ⟨rfl,rfl⟩
  let s20 := (put s19 9 (200)).advancePC
  have p20 : At e s20 20 := (p19.write (d := 9) (by decide) _).next
  have w19 := quietStep (i := ⟨19,by decide⟩) ha p19.frame p19.pc rfl rfl
    (show eval a.preset e.prog 19 s19 = s20 from movZStep _ _ 9 200) ⟨rfl,rfl⟩
  let s21 := (put s20 0 (get s20 0 + get s20 2 * get s20 9)).advancePC
  have p21 : At e s21 21 := (p20.write (d := 0) (by decide) _).next
  have w20 := quietStep (i := ⟨20,by decide⟩) ha p20.frame p20.pc rfl rfl
    (show eval a.preset e.prog 20 s20 = s21 from scaleStep _ _ 2) ⟨rfl,rfl⟩
  let s22 := (put s21 0 (get s21 0 + (get s21 3 <<< (5:Nat)))).advancePC
  have p22 : At e s22 22 := (p21.write (d := 0) (by decide) _).next
  have w21 := quietStep (i := ⟨21,by decide⟩) ha p21.frame p21.pc rfl rfl
    (show eval a.preset e.prog 21 s21 = s22 from leafStep ..) ⟨rfl,rfl⟩
  refine ⟨s22,p22,?_,?_,?_,?_,?_,fragmentAppend pre (fragmentAppend w16 (fragmentAppend w17 (fragmentAppend w18 (fragmentAppend w19 (fragmentAppend w20 (w21))))))⟩
  · rw [← lengthWord]
    simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getFlags,getPutSame,getPutOther,b,d,l]
    rw [BitVec.add_comm (24:Word)]
  all_goals simp (config := {decide := true}) only [s22,s21,s20,s19,s18,s17,getNext,getFlags,getPutSame,getPutOther,b,d,l,f]

end Lantern.Proofs.ARM64.lantern_node_eth1_snapshot_size
