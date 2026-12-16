import LanternProofs.ARM64.SeenAddBlock.Epilogue

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}




def goodTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  copy4Trace e a m ++ (atStep e a 46 :: epilogue e a 47)

def fullTrace (e : Env) (a : Args) :=
  atStep e a 49 :: epilogue e a 50

def appendTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  countTrace e a ++ (copy0Trace e a m ++ (copy2Trace e a m ++
    (atStep e a 43 :: goodTrace e m a)))

def tailTrace (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  dispatchTrace e a ++
    (if found m a = missing then
      limitTrace e a ++ (atStep e a 34 :: atStep e a 35 ::
        if a.count < capacity a then appendTrace e m a else fullTrace e a)
    else goodTrace e m a)

def Post (e : Env) (m : Lantern.Reference.Memory) (a : Args) (f : State) :=
  result m a (f.readReg64 (argReg 0)).toNat f.mem.read8 ∧ Unchanged (stack e) m a f.mem.read8

theorem commit (v : Admit e m a) (ent : Entry m a)
    (c : Cursor e m a s 44) (loc : Locals e m a s) (pr : Progress (stack e) m a 4 s.mem.read8)
    (dst : s.readReg64 (.gpr 0#5) = addr (dest m a)) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (goodTrace e m a) ∧ Returned e f ∧ Post e m a f := by
  obtain ⟨s1,c1,p1,_,g1⟩ := copy4 v ent c loc pr dst
  obtain ⟨s2,c2,p2,m2,_,x2,_⟩ := assign (x:=i46) (d:=0#5) (z:=0#64) (ac:=[])
    v c1 ⟨by decide,dec46⟩ rfl rfl rfl (by decide) (lantern_app_store_slot.movZStep e.prog s1 0 0)
  obtain ⟨f,w,mf,xf,ret⟩ := endCall v c2 ⟨by decide,dec47⟩ ⟨by decide,dec48⟩
  refine ⟨f,p1 _ _ (p2 _ _ w),ret,?_⟩
  unfold Post
  rw [xf,mf,m2]
  change result m a (s2.readReg64 (.gpr 0#5)).toNat _ ∧ _
  rw [x2];exact ⟨g1.finish,g1.stable⟩

theorem afterCall (v : Admit e m a) (ent : Entry m a) (r : Resume e m a s) :
    ∃ f, DWalk e.prog e.mkEvent 0 s f (tailTrace e m a) ∧ Returned e f ∧ Post e m a f := by
  have loc : Locals e m a s := ⟨r.payload,r.slot⟩
  obtain ⟨s1,c1,p1,m1,d1⟩ := dispatch v ent r
  unfold pathPC at c1
  unfold tailTrace
  by_cases miss : found m a = missing
  · rw [ite_eq_left miss] at c1 ⊢
    obtain ⟨s2,c2,p2,m2,seen,key,tab,cnt,cap,stride⟩ := limit v ent c1 (m1.symm ▸ r.frame)
      (by rw [m1];exact r.seen) (by rw [m1];exact r.root)
    obtain ⟨s3,c3,p3,m3,r3⟩ := checkSpace v ent c2 cnt cap
    have mem := m3.trans (m2.trans m1)
    unfold capPC at c3
    by_cases ok : a.count < capacity a
    · rw [ite_eq_left ok] at c3 ⊢
      obtain ⟨s4,c4,p4,k4,g4,d4,x4⟩ := increment v ent c3 (loc.same mem) miss (.inr ok)
        ((r3 _).trans seen) ((r3 _).trans key) ((r3 _).trans tab) ((r3 _).trans cnt) ((r3 _).trans stride)
      obtain ⟨s5,c5,p5,k5,g5,d5,x5⟩ := copy0 v ent c4 k4 g4 d4 x4 miss
      obtain ⟨s6,c6,p6,k6,g6,d6,_⟩ := copy2 v ent c5 k5 g5 d5 x5 miss
      have mv : e.prog.evalInst i43 s6 = (s6.writeReg64 (.gpr 0#5) (addr (dest m a))).advancePC := by
        simp [i43,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
          State.readReg,State.writeReg,show s6.readReg64 .xzr = 0 from rfl,BitVec.zero_or,d6]
      obtain ⟨s7,c7,p7,m7,_,d7,_⟩ := assign (x:=i43) (ac:=[]) (d:=0#5) v c6
        ⟨by decide,dec43⟩ rfl rfl rfl (by decide) mv
      obtain ⟨f,w,ret,res⟩ := commit v ent c7 (k6.same m7) (by rw [m7];exact g6) d7
      exact ⟨f,p1 _ _ (p2 _ _ (p3 _ _ (p4 _ _ (p5 _ _ (p6 _ _ (p7 _ _ w)))))),ret,res⟩
    · rw [ite_eq_right ok] at c3 ⊢
      have fail : ¬sufficient m a := by simp [sufficient,miss,ok]
      obtain ⟨s4,c4,p4,m4,_,x4,_⟩ := assign (x:=i49) (d:=0#5) (z:=1#64) (ac:=[])
        v c3 ⟨by decide,dec49⟩ rfl rfl rfl (by decide) (lantern_app_store_slot.movZStep e.prog s3 0 1)
      obtain ⟨f,w,mf,xf,ret⟩ := endCall v c4 ⟨by decide,dec50⟩ ⟨by decide,dec51⟩
      refine ⟨f,p1 _ _ (p2 _ _ (p3 _ _ (p4 _ _ w))),ret,?_⟩
      unfold Post
      rw [xf,mf,m4]
      change result m a (s4.readReg64 (.gpr 0#5)).toNat _ ∧ _
      rw [x4];exact ⟨fullResult fail,c3.outside⟩
  · rw [ite_eq_right miss] at c1 ⊢
    rw [selection,ite_eq_right miss] at d1
    have same : Unchanged (stack e) m a s.mem.read8 := fun q ns _ => r.frame.preserved q ns
    have pr := startHit ent miss (fun q rd =>
      r.frame.preserved q (fun st => (v.entry.stackApart q st).2.1 rd)) same
    obtain ⟨f,w,ret,res⟩ := commit v ent c1 (loc.same m1) (by rw [m1];exact pr) d1
    exact ⟨f,p1 _ _ w,ret,res⟩

end Lantern.Proofs.ARM64.SeenAddBlock
