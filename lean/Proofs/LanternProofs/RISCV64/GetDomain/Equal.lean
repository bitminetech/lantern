import LanternProofs.RISCV64.GetDomain.Tail

noncomputable section
namespace Lantern.Proofs.RISCV64.GetDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
open ComputeDomain (Walk Run)
open ForkDataRoot (byteIn)

theorem Transfer.bytesEq (h : Transfer e m a v t) (w : Bool) (l : List Event) :
    dataBytes e w l = dataBytes (sub e v t) w l := by
  unfold dataBytes
  refine congrArg (fun pred => List.filter pred _) (funext fun q => ?_)
  by_cases sk : stack e q
  · simp [sk,(h.stackEq q).mpr sk]
  · simp only [sk,mt (h.stackEq q).mp sk,decide_false]
    rfl

theorem frontReads (b : Bool) (he : Entry m a) (q : Reference.Address) (hq : q ∈ dataBytes e false (front e a b)) :
    Readable a q := by
  obtain ⟨x,hx,hw⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
  have data : (front e a b).flatMap Event.accesses = [DataAccess.mk false (addr a.epoch) 8,DataAccess.mk false (addr (a.state+64)) 8] := by cases b <;> rfl
  rw [data] at hx
  change x ∈ [DataAccess.mk false (addr a.epoch) 8,DataAccess.mk false (addr (a.state+64)) 8] at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr (.inl (byteIn he.epochFit (List.mem_range.mp hj)))
  · obtain rfl := List.mem_singleton.mp hx
    exact he.forkReadable (byteIn he.forkFit (List.mem_range.mp hj))


theorem stackBound (l : List Event) (h : Transfer e m a v t) (bound : stackUse (sub e v t) l ≤ 560) :
    stackUse e (front e a (early m a) ++ l) ≤ 560 := by
  have st (b : Bool) : stackUse e (front e a b ++ l) = stackUse e l := by
    simp only [stackUse,List.map_append,List.foldl_append]
    have hz : ((front e a b).map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
      cases b <;> simp only [front,before,first,quiet,row,rwEvent,atSP,ite_true,ite_false,
        Bool.false_eq_true,List.cons_append,List.nil_append,List.map_cons,List.map_nil,BitVec.sub_self] <;> rfl
    rw [hz]
  rw [st]
  simpa only [stackUse,sub,h.sp] using bound

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨v,t,h⟩ := prepare he ha
  obtain ⟨f,l,w,g,⟨⟨pc,saved⟩,ra,sys⟩⟩ := ComputeDomain.realize he.childEntry (h.admissible he ha)
  have ret : machine.returned e f :=
    ⟨⟨pc.trans h.ra,fun r hr => (saved r hr).trans (h.preserved r hr)⟩,ra.trans h.ra,h.path.2.trans sys⟩
  have path : Run e f (front e a (early m a) ++ l) := h.path.1 w
  have bs := stackBound l h g.stack
  have silent : calls e (front e a (early m a)) = [] := by cases early m a <;> rfl
  have noWrites : dataBytes e true (front e a (early m a)) = [] := by cases early m a <;> rfl
  have rs := frontReads (e := e) (early m a) he
  have len : (front e a (early m a)).length ≤ 9 := by cases early m a <;> exact Nat.le_of_ble_eq_true rfl
  generalize front e a (early m a) = xs at path bs silent noWrites rs len
  refine ⟨f,xs ++ l,path,⟨fromChild g.result,?_,?_,?_,fun _ _ no => no.elim,
    fun _ => rfl,?_,bs,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (xs ++ l) at hq
    rw [ForkDataRoot.bytesAppend,h.bytesEq true l,noWrites,
      List.nil_append] at hq
    exact g.writes q hq
  · intro q hq
    change q ∈ dataBytes e false (xs ++ l) at hq
    rw [ForkDataRoot.bytesAppend,h.bytesEq false l,List.mem_append] at hq
    rcases hq with pre | post
    · exact .inl (rs q pre)
    · exact (g.reads q post).imp he.readChild id
  · intro q nw ns sk
    exact g.unchanged q nw ns (mt (h.stackEq q).mp sk)
  · intro c hc
    change c ∈ calls e (xs ++ l) at hc
    have eq : calls e (xs ++ l) = calls e (xs) ++ calls e l := List.filterMap_append
    rw [eq,silent,List.nil_append] at hc
    exact List.mem_cons_of_mem _ (g.calls c hc)
  · change (xs ++ l).length ≤ 9 + ComputeDomain.stepBound m (child m a)
    rw [List.length_append]
    exact Nat.add_le_add len g.steps

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change admitted e m a at ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
  refine ⟨⟨f,_,l,ha.1.exec.symm ▸ w,rfl⟩,?_⟩
  rintro ⟨u',s'⟩ run ⟨l',w',rfl⟩
  have eq := Walk.unique w (ha.1.exec ▸ w')
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨g,r⟩

theorem earlyEq {m' : Reference.Memory} (sel : selected m a = selected m' a) :
    early m a = early m' a := by
  unfold selected at sel
  unfold early
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  split at sel <;> split at sel <;> omega

theorem frontEq {e' : Env} (pub : SamePublic e e') (a : Args) (b : Bool) :
    front e a b = front e' a b := by
  simp only [front,before,first,quiet,rwEvent,row,atSP,start,pub.1,pub.2.2.2.2.2.2.1]

theorem joinTraces {e e' : Env} {b b' : Bool} {xs ys tx ty : List Event}
    (pub : SamePublic e e') (hb : b = b') (hx : tx = front e a b ++ xs)
    (hy : ty = front e' a b' ++ ys) (ev : xs = ys) : tx = ty := by
  subst b' ys
  rw [hx,hy,frontEq pub]

theorem nestedPublic {e e' : Env} {z z' : Final} {m m' : Reference.Memory}
    {b b' : ComputeDomain.Args} {l l' : List Event}
    (eq : b = b') (entry : ComputeDomain.Entry m b) (entry' : ComputeDomain.Entry m' b')
    (ad : ComputeDomain.admitted e m b) (ad' : ComputeDomain.admitted e' m' b') (pub : SamePublic e e')
    (w : e.execRun e.sail e.cpu z.sail z.cpu l)
    (w' : e'.execRun e'.sail e'.cpu z'.sail z'.cpu l') : l = l' := by
  subst b'
  exact ComputeDomain.publicEvents (f := z) (f' := z') entry entry' ad ad' pub w w'

theorem splitRun {f : Final} {trace : List Event} (entry : Entry m a) (adm : admitted e m a)
    (w : e.execRun e.sail e.cpu f.sail f.cpu trace) :
    ∃ v t, Transfer e m a v t ∧ ∃ (z : Final) (l : List Event),
      (sub e v t).execRun v t z.sail z.cpu l ∧ trace = front e a (early m a) ++ l := by
  rw [adm.1.exec] at w
  obtain ⟨v,t,h⟩ := prepare entry adm
  have ad := h.admissible entry adm
  obtain ⟨z,l,run,_,_⟩ := ComputeDomain.realize entry.childEntry ad
  have nested : Walk e.base (shaAddress e) e.textBytes v t z.sail z.cpu l := run
  refine ⟨v,t,h,z,l,?_,(w.unique (h.path.1 nested)).2.2⟩
  rw [ad.1.exec]
  exact nested

theorem publicEvents {e e' : Env} {m m' : Reference.Memory} {f f' : Final} {trace trace' : List Event}
    (entry : Entry m a) (entry' : Entry m' a)
    (adm : admitted e m a) (adm' : admitted e' m' a) (pub : SamePublic e e')
    (inputs : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : e.execRun e.sail e.cpu f.sail f.cpu trace)
    (w' : e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace') : trace = trace' := by
  obtain ⟨v,t,h,z,l,run,wt⟩ := splitRun entry adm (f := f) w
  obtain ⟨v',t',h',z',l',run',wt'⟩ := splitRun entry' adm' (f := f') w'
  have eq := publicChild entry inputs
  have sel := congrArg ComputeDomain.Args.version eq
  simp only [child] at sel
  have ev : l = l' := nestedPublic (b := child m a) (b' := child m' a) (m := m) (m' := m') (e := sub e v t) (e' := sub e' v' t') (z := z) (z' := z') eq
    entry.childEntry entry'.childEntry (h.admissible entry adm)
    (h'.admissible entry' adm') (h.samePublic h' pub sel) run run'
  exact joinTraces (a := a) (b := early m a) (b' := early m' a)
    (xs := l) (ys := l') pub (earlyEq (m := m) (m' := m') (a := a) sel) wt wt' ev

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' r r' entry entry' adm adm' pub inputs run run'
  change Env at e e'
  obtain ⟨trace, walk, rfl⟩ := run
  obtain ⟨trace', walk', rfl⟩ := run'
  change admitted e m a at adm
  change admitted e' m' a at adm'
  have eq := publicEvents (f := f) (f' := f') entry entry' adm adm' pub inputs walk walk'
  have stackEq (p : Reference.Address) : stack e p ↔ stack e' p := by
    unfold stack
    rw [pub.2.2.2.1, pub.2.2.2.2.2.2.1]
  have imageEq (p : Reference.Address) : image e p ↔ image e' p := by
    unfold image
    rw [pub.1, pub.2.1]
  have sameData (wr : Bool) : dataBytes e wr trace = dataBytes e' wr trace' := by
    unfold dataBytes
    rw [eq]
    congr 1
    funext p
    have hs : decide (stack e p) = decide (stack e' p) := by
      by_cases hs : stack e p
      · simp [hs, (stackEq p).mp hs]
      · simp [hs, mt (stackEq p).mpr hs]
    have hi : decide (image e p) = decide (image e' p) := by
      by_cases hi : image e p
      · simp [hi, (imageEq p).mp hi]
      · simp [hi, mt (imageEq p).mpr hi]
    rw [hs, hi]
  have sameCalls : calls e trace = calls e' trace' := by
    unfold calls
    rw [eq, adm.1.names, adm'.1.names]
    have sha : shaAddress e = shaAddress e' := by unfold shaAddress; rw [pub.1, pub.2.1]
    rw [sha,ForkDataRoot.start,ForkDataRoot.start,pub.1]
  exact ⟨sameData false, sameData true, sameCalls, rfl, congrArg List.length eq⟩

theorem controlTrace
    (e e' : machine.Env) (m m' : Reference.Memory) (a : Args) (f f' : machine.Final)
    (pcs pcs' : List Reference.Address) (entry : spec.entry m a) (entry' : spec.entry m' a)
    (adm : machine.admissible e m a) (adm' : machine.admissible e' m' a)
    (pub : machine.samePublic e e')
    (inputs : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : ∃ trace, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc)
    (w' : ∃ trace, e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace ∧ pcs' = trace.map Event.pc) :
    pcs = pcs' := by
  obtain ⟨trace, moved, rfl⟩ := w
  obtain ⟨trace', moved', rfl⟩ := w'
  exact congrArg (List.map Event.pc)
    (publicEvents (f := f) (f' := f') entry entry' adm adm' pub inputs moved moved')

end Lantern.Proofs.RISCV64.GetDomain
