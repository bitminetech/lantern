import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Pre


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem nestedStack (h : Layout g e a c) (v : Valid e m a) (sp : s.regs.get .rsp = low g e)
    (p : Val) (hp : stack (child e c a s) p) :
    stack e p ∧ Within (low g e).toNat 8 p := by
  have eq : stackLow (child e c a s) = low g e := by
    change s.regs.get .rsp + 8 - 8#64 = _
    rw [sp];bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub] at hp
  change _ < 8 at hp
  have fit := lowFit h v
  have big : 8 ≤ depth g := by cases g <;> decide
  unfold Fits at fit
  have r : Within (low g e).toNat 8 p := by unfold Within;omega
  exact ⟨lowStack h v (by unfold Within at *;omega),r⟩

theorem enter (h : Layout g e a c) (v : Valid e m a) (he : Entry m a) (test : high m a = 0) (pre : Pre g e m a c s) :
    Lantern.X86_64.Ancestor.admitted (child e c a s) s.mem.read (inner a (tmp g e)) := by
  have ent := (prepared test h v he pre.cells).2
  have sub := nestedStack h v pre.sp
  have perm : ∀ x, code (child e c a s) x →
      e.authority.readable x ∧ e.authority.executable x ∧ ¬e.authority.writable x := by
    intro x hx
    change (x-c).toNat < (Lantern.X86_64.Ancestor.imageBytes a.shape).size at hx
    rw [leafSize] at hx
    exact h.perm x hx
  have write : ∀ p, Within (inner a (tmp g e)).out 16 p →
      e.authority.readable p ∧ e.authority.writable p := by
    intro p hp
    by_cases st : stack e p
    · exact v.stackPerm p st
    exact v.writePerm p (writeParent h.chosen h v st hp)
  refine ⟨by rw [shape];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  refine {
    valid := trivial
    loaded := ?_
    live := pre.live
    pc := by simp [child,pre.pc]
    memory := fun _ => rfl
    argCount := by simp [argsList]
    argFit := ?_
    argValues := ?_
    direction := pre.df
    aligned := by change (s.regs.get .rsp).toNat % 16 = 8;rw [pre.sp];exact lowAligned h v
    stackFits := ?_
    returnCanonical := ?_
    stackApart := ?_
    dataApart := fun p hp pc => (perm _ pc).2.2 (write p hp).2
    codePerm := fun p hp => ⟨(perm p hp).1,(perm p hp).2.1⟩
    stackPerm := fun p hp => v.stackPerm p (sub p hp).1
    readPerm := ?_
    writePerm := write }
  · have hl := v.loaded
    rw [h.loaded] at hl
    apply bytesLoaded_of_agree hl.2
    intro i
    refine (pre.cells.outside _ ?_).trans (v.memory _).symm
    intro st
    apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
    apply offset_lt (by decide)
    exact Nat.lt_of_lt_of_eq i.isLt (leafSize _)
  · intro x hx
    simp only [argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    have n := ent.nodeFit
    have t := ent.slotFit
    have o := ent.outFits
    unfold Fits at n t o
    rcases hx with rfl|rfl|rfl|rfl
    · rw [store];exact v.argFit _ (by simp [argsList])
    all_goals omega
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => change s.regs.get .rdi = addr (inner a (tmp g e)).store; rw [store];exact pre.store
    | 1 => exact pre.node
    | 2 => exact pre.slot
    | 3 => exact pre.out
    | n+4 => omega
  · change 8 ≤ (s.regs.get .rsp).toNat + 8 ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64
    rw [pre.sp]
    have fit := lowFit h v
    have : 8 ≤ depth g := by cases g <;> decide
    unfold Fits at fit
    omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    have ret := slotRead (d := 0) (val := e.base + addr (resume g))
      (lowFit h v) (by cases g <;> decide) pre.cells.saved (by cases g <;> simp [packed,saved])
    simp [addr] at ret
    rw [pre.sp,ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) (resume g)
      (by rw [linkedSize];cases g <;> decide)
  · intro x hx
    obtain ⟨hs,w⟩ := sub _ hx
    refine ⟨fun pc => (perm _ pc).2.2 (v.stackPerm _ hs).2,fun r => ?_,fun wr => ?_⟩
    · apply (v.stackApart _ hs).2.1
      rcases r with st|nd|sl
      · exact .inl st
      · exact .inr (.inl nd)
      · simp only [Within,inner,tmp,loc] at sl w;omega
    · apply (v.stackApart _ hs).2.2
      exact wr
  · intro x hx
    by_cases st : stack e x
    · exact (v.stackPerm x st).1
    exact v.readPerm _ (readParent h.chosen h v st hx)

end Lantern.Proofs.X86_64.CheckpointBlock
