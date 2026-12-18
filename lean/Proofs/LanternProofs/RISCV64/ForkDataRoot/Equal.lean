import LanternProofs.RISCV64.ForkDataRoot.Safety

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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
theorem good (he : Entry m a) (ha : admitted e m a) (space : required ≤ a.capacity) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨v,t,h⟩ := prepare he ha space
  obtain ⟨f,l,w,g,ret⟩ := h.tail he ha space
  have hs := goodSafe e a
  have path : Run e f ((fullTicks a).map (observe e) ++ l) := h.path w
  generalize (fullTicks a).map (observe e) = front at hs path
  refine ⟨f,front ++ l,path,⟨tailResult space h.payload g.result,?_,?_,?_,fun _ _ no => no.elim,
    fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · intro q hq
    change q ∈ dataBytes e true (front++l) at hq
    rw [bytesAppend,h.bytesEq true l,List.mem_append] at hq
    rcases hq with pre | post
    · exact Or.inl (hs.access he true q pre space)
    · exact Or.inl (tailWrite (b := t.mem) space q ((g.writes q post).resolve_right id))
  · intro q hq
    change q ∈ dataBytes e false (front++l) at hq
    rw [bytesAppend,h.bytesEq false l,List.mem_append] at hq
    rcases hq with pre | post
    · exact Or.inl (hs.access he false q pre)
    · rcases g.reads q post with hr | hw | no
      · exact Or.inl (tailRead (b := t.mem) space q hr)
      · exact Or.inr (Or.inl (tailWrite (b := t.mem) space q hw))
      · exact no.elim
  · intro q nw _ ns
    have nr := g.unchanged q (fun w => nw (tailWrite (b := t.mem) space q w))
      (fun no => no.elim) (mt (h.stackEq q).mp ns)
    refine nr.trans (h.payload.outside _ (fun hw => nw ?_))
    exact Mutable.wr (a := a) (p := a.work+32) (n := 72) (by unfold Mutable;omega) space q hw
  · intro c hc
    change c ∈ calls e (front++l) at hc
    have silent : calls e front = [] := hs.silent
    have eq : calls e (front++l) = calls e front ++ calls e l := List.filterMap_append
    rw [eq,silent,List.nil_append] at hc
    exact List.mem_cons_of_mem _ (g.calls c hc)
  · change stackUse e (front++l) ≤ 496
    rw [hs.stackUse]
    have bound : stackUse (tailEnv e v t) l ≤ 496 := g.stack
    simpa only [stackUse,tailEnv,h.sp] using bound
  · change (front++l).length ≤ 30 + Lantern.RISCV64.lantern_sr_hash.stepBound m (pair a)
    rw [List.length_append]
    exact Nat.add_le_add (show front.length ≤ 30 from Nat.le_trans hs.steps (by decide)) g.steps

theorem short (he : Entry m a) (ha : admitted e m a) (no : ¬required ≤ a.capacity) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨f,w,status,mem,ret⟩ := shortRun he ha no
  have hs := shortSafe e a
  let front := (shortTicks a).map (observe e)
  refine ⟨f,front,w,⟨?_,?_,fun q hq => Or.inl (hs.access he false q hq),
    fun p _ _ _ => congrFun mem p, fun _ _ h => h.elim,fun _ => rfl,?_,?_,?_,rfl⟩,ret⟩
  · change result m a (f.cpu.reg 10).toNat f.cpu.mem
    rw [result,ite_eq_right no,status]
    exact ⟨rfl,mem⟩
  · intro q hq
    have none : dataBytes e true front = [] := rfl
    exact (List.not_mem_nil (none ▸ (show q ∈ dataBytes e true front from hq))).elim
  · intro c hc
    exact (List.not_mem_nil (hs.silent ▸ (show c ∈ calls e front from hc))).elim
  · change stackUse e front ≤ 496
    have hz := hs.stackUse []
    rw [List.append_nil] at hz
    rw [hz]
    exact Nat.zero_le _
  · exact Nat.le_trans hs.steps (Nat.le_trans (by decide : 5 ≤ 30) (Nat.le_add_right 30 _))


theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change admitted e m a at ha
  obtain ⟨f,l,w,g,r⟩ := Classical.byCases (good he ha) (short he ha)
  refine ⟨⟨f,_,l,ha.1.exec.symm ▸ w,rfl⟩,?_⟩
  rintro ⟨u',s'⟩ run ⟨l',w',rfl⟩
  have eq := Walk.unique w (ha.1.exec ▸ w')
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact ⟨g,r⟩

theorem publicEvents {e e' : Env} {m m' : Reference.Memory} {f f' : Final} {trace trace' : List Event}
    (entry : Entry m a) (entry' : Entry m' a)
    (adm : admitted e m a) (adm' : admitted e' m' a) (pub : SamePublic e e')
    (w : e.execRun e.sail e.cpu f.sail f.cpu trace)
    (w' : e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace') : trace = trace' := by
  rw [adm.1.exec] at w
  rw [adm'.1.exec] at w'
  have eq : observe e = observe e' := by
    funext x
    simp only [observe,row,start,pub.1,pub.2.2.2.2.2.2.1]
  by_cases space : required ≤ a.capacity
  · obtain ⟨v,t,h⟩ := prepare entry adm space
    obtain ⟨v',t',h'⟩ := prepare entry' adm' space
    obtain ⟨z,l,r,_⟩ := h.tail entry adm space
    obtain ⟨z',l',r',_⟩ := h'.tail entry' adm' space
    have ev := lantern_sha256_at.pairedEvents (f := z) (f' := z') (h.ready entry adm space)
      (h'.ready entry' adm' space) (h.samePublic h' pub) r r'
    rw [(w.unique (h.path r)).2.2,(w'.unique (h'.path r')).2.2,eq,ev]
  · obtain ⟨_,r,_⟩ := shortRun entry adm space
    obtain ⟨_,r',_⟩ := shortRun entry' adm' space
    rw [(w.unique r).2.2,(w'.unique r').2.2,eq]

theorem publicTrace : spec.PublicTrace machine := by
  intro e e' m m' a f f' r r' entry entry' adm adm' pub _ run run'
  change Env at e e'
  obtain ⟨trace, walk, rfl⟩ := run
  obtain ⟨trace', walk', rfl⟩ := run'
  change admitted e m a at adm
  change admitted e' m' a at adm'
  have eq := publicEvents (f := f) (f' := f') entry entry' adm adm' pub walk walk'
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
    rw [sha]
  exact ⟨sameData false, sameData true, sameCalls, rfl, congrArg List.length eq⟩

theorem controlTrace
    (e e' : machine.Env) (m m' : Reference.Memory) (a : Args) (f f' : machine.Final)
    (pcs pcs' : List Reference.Address) (entry : spec.entry m a) (entry' : spec.entry m' a)
    (adm : machine.admissible e m a) (adm' : machine.admissible e' m' a)
    (pub : machine.samePublic e e')
    (_ : ∀ p, spec.readable m a p → ¬spec.secret m a p → m p = m' p)
    (w : ∃ trace, e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc)
    (w' : ∃ trace, e'.execRun e'.sail e'.cpu f'.sail f'.cpu trace ∧ pcs' = trace.map Event.pc) :
    pcs = pcs' := by
  obtain ⟨trace, moved, rfl⟩ := w
  obtain ⟨trace', moved', rfl⟩ := w'
  exact congrArg (List.map Event.pc)
    (publicEvents (f := f) (f' := f') entry entry' adm adm' pub moved moved')

end Lantern.Proofs.RISCV64.ForkDataRoot
