import LanternProofs.RISCV64.ComputeDomain.Safety

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeDomain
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
abbrev Run (e : Env) (f : Final) (l : List Event) :=
  Walk e.base (shaAddress e) e.textBytes e.sail e.cpu f.sail f.cpu l

theorem Call.compose (h : Call e m a u s) {mid : List Event} (w : Nested e u s v t mid)
    {f : Final} (after : Walk e.base (shaAddress e) e.textBytes v t f.sail f.cpu (post e a)) :
    Run e f (trace e a mid) := by
  rw [trace,List.append_assoc]
  exact h.path.1 (.call h.pc w after)

theorem pack {l : List Event} {f : CPU}
    (res : result m a (f.reg 10).toNat f.mem)
    (frame : ∀ q, ¬Writable a q → ¬stack e q → f.mem q = m q)
    (acc : ∀ w q, q ∈ dataBytes e w l → allowed a w q)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees)
    (peak : stackUse e l ≤ 560)
    (count : l.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (acc true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,names,peak,count,rfl⟩
  exact fun q hq => (show Readable a q ∨ Writable a q from acc false q hq).imp id Or.inl

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨u,s,h⟩ := before ha
  obtain ⟨v,t,l,w,g,r⟩ := h.run he ha
  obtain ⟨f,z,ret,ra,res,frame⟩ := completed he ha r
  have walk := h.compose (f := f) w z
  refine ⟨f,trace e a l,walk,pack res frame (access he ha h g) (traceCalls ha g)
    (traceStack ha h g.stack) ?_,ret,ra,walk.platform⟩
  · have bound : l.length ≤ ForkDataRoot.stepBound s.mem (fork a (dst e)) := g.steps
    have bound' : l.length ≤ ForkDataRoot.stepBound m (fork a a.out) := by
      unfold ForkDataRoot.stepBound at bound ⊢
      exact bound
    unfold stepBound
    exact Nat.le_trans (lengthBound e a l) (Nat.add_le_add (Nat.le_refl 33) bound')

theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a he ha
  change admitted e m a at ha
  obtain ⟨f,l,w,g,r⟩ := realize he ha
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

  obtain ⟨u,s,h⟩ := before adm
  obtain ⟨u',s',h'⟩ := before adm'
  obtain ⟨v,t,l,run,_,r⟩ := h.run entry adm
  obtain ⟨v',t',l',run',_,r'⟩ := h'.run entry' adm'
  obtain ⟨z,b,_⟩ := completed entry adm r
  obtain ⟨z',b',_⟩ := completed entry' adm' r'
  have eq : dst e = dst e' := by rw [dst,dst,low,low,pub.2.2.2.2.2.2.1]
  have ent := (h'.prepared adm').entry entry'
  have ad := h'.admissible adm'
  rw [← eq] at ent ad
  have ev := ForkDataRoot.publicEvents (f := ⟨v,t⟩) (f' := ⟨v',t'⟩)
    ((h.prepared adm).entry entry) ent (h.admissible adm) ad (h.samePublic h' pub) run run'
  rw [(w.unique (h.compose (f := z) run b)).2.2,(w'.unique (h'.compose (f := z') run' b')).2.2]
  simp only [ComputeDomain.trace,front,opening,linkEvent,post,body,back,chunkTrace,quiet,rwEvent,
    row,start,atSP,ForkDataRoot.start,dst,low,pub.1,pub.2.2.2.2.2.2.1,ev]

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
    rw [sha,ForkDataRoot.start,ForkDataRoot.start,pub.1]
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

end Lantern.Proofs.RISCV64.ComputeDomain
