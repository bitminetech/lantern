import LanternProofs.RISCV64.MerkleRoot.Local

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleRoot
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

theorem pack {l : List Event} {f : CPU}
    (res : result m a (f.reg 10).toNat f.mem)
    (frame : ∀ q, ¬Writable a q → ¬stack e q → f.mem q = m q)
    (acc : ∀ w q, q ∈ dataBytes e w l → allowed a w q)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees)
    (peak : stackUse e l ≤ 752)
    (count : l.length ≤ stepBound m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e f l) := by
  refine ⟨res,fun q hq => Or.inl (acc true q hq),?_,
    fun q nw _ ns => frame q nw ns,fun _ _ no => no.elim,fun _ => rfl,names,peak,count,rfl⟩
  exact fun q hq => (show Readable a q ∨ Writable a q from acc false q hq).imp id Or.inl

theorem realize (he : Entry m a) (ha : admitted e m a) :
    ∃ f l, Run e f l ∧ spec.Guarantees .riscv64 stepBound (stack e) m a (project e f.cpu l) ∧
      machine.returned e f := by
  obtain ⟨u,s,h,path⟩ := before he ha
  obtain ⟨f,l,w,history,ret,ra,z,out,frame⟩ := runLoop he ha h
  have safe := (prefixSafe he ha).join (history.safe he ha)
  have walk : Run e f (prefixEvents e a ++ l) := path.1 w
  have res : result m a (f.cpu.reg 10).toNat f.cpu.mem := by
    refine ⟨?_,?_⟩
    · rw [z];rfl
    · rw [calculate_eq he]
      rw [Args.z,Nat.sub_self,Nat.add_zero] at out
      exact congrArg Except.ok out.symm
  have total : (prefixEvents e a ++ l).length ≤ stepBound m a := by
    rw [List.length_append,show (prefixEvents e a).length = 22 by rfl]
    unfold stepBound
    have := history.length
    omega
  exact ⟨f,_,walk,pack res frame safe.access safe.names (stackUse_le_of_all e _ 752 safe.low) total,
    ret,ra,walk.platform⟩

theorem History.same {e' : Env} {idx cur : Nat} {l l' : List Event}
    (pub : SamePublic e e') (h : History e a p idx n cur l) (h' : History e' a p idx n cur l') :
    l = l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 256) pub.2.2.2.2.2.2.1
  induction h generalizing l' with
  | stop x y hash =>
    cases h' with
    | stop _ _ hash' =>
      have eq := hash.same hash' pub
      simp only [passEvents,prepareEvents,choose,copies,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
        List.flatMap_cons,List.flatMap_nil,copyEvents,setupEvents,linkEvent,postEvents,outEvents,
        back,quiet,rwEvent,row,start,atSP,lo,pub.1,pub.2.2.2.2.2.2.1,eq]
  | @more u s f log p idx n cur tail loc branch hash rest ih =>
    cases h' with
    | @more u' s' f' log' _ _ _ _ tail' _ _ hash' rest' =>
      rw [← lo] at rest'
      have events := ih rest'
      have eq := hash.same hash' pub
      simp only [passEvents,prepareEvents,choose,copies,show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
        List.flatMap_cons,List.flatMap_nil,copyEvents,setupEvents,linkEvent,advanceEvents,quiet,rwEvent,row,
        start,atSP,lo,pub.1,pub.2.2.2.2.2.2.1,events,eq]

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

  obtain ⟨u,s,h,path⟩ := before entry adm
  obtain ⟨u',s',h',path'⟩ := before entry' adm'
  obtain ⟨z,l,walk,hist,_⟩ := runLoop entry adm h
  obtain ⟨z',l',walk',hist',_⟩ := runLoop entry' adm' h'
  rw [(w.unique (path.1 walk)).2.2,(w'.unique (path'.1 walk')).2.2]
  have frontEq : prefixEvents e a = prefixEvents e' a := by
    unfold prefixEvents opening quiet rwEvent row atSP start low
    rw [pub.1,pub.2.2.2.2.2.2.1]
  exact congrArg₂ (fun x y : List Event => x ++ y) frontEq (hist.same pub hist')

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
    rw [sha,pub.1]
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

end Lantern.Proofs.RISCV64.MerkleRoot
