import LanternProofs.ARM64.CheckpointBlock.Finish


namespace Lantern.Proofs.ARM64.CheckpointBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.CheckpointBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Proofs.ARM64.lantern_app_store_slot (event get put getPutSame getPutOther getPc getNext pcAt advancePcAt)
open BuilderPaymentQuorum (canRead_of_perm_mono canWrite_of_perm_eq codeLoaded_of_mem_eq)
open Lantern.Reference.Ancestor (index target)

variable {g : Bool} {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {c : BitVec 64} {mem : Arm64.Memory} {xs : List (Nat × Lantern.Reference.Address)}

variable {s t : State}

open Lantern.ARM64.Ancestor (floatingState footprint)

def names (m : Lantern.Reference.Memory) (a : Args) : List String :=
  if high m a = 0 then ["lantern_ancestor"] else []

def body (g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64) (s : State) :=
  footprint (child e c a s) s.mem.read8 (inner a (tmp g e))

def trace (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) :=
  if high m a = 0 then before g e a c ++ (body g e a c s ++ ending false g e)
  else early g e a ++ ending true g e

theorem execution (h : Layout g e a c) (v : Valid g e m a) (he : Entry m a) :
    ∃ s f, (high m a = 0 → Pre g e m a c s) ∧
      DWalk e.prog e.mkEvent 0 e.state f (trace g e m a c s) ∧
      Returned e f ∧ floatingState f = floatingState e.state ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      ∀ x, ¬Writable a x → ¬stack e x → f.mem.read8 x = m x := by
  by_cases test : high m a = 0
  · have start : ∃ s, Pre g e m a c s := by
      cases g
      · exact beginfalse h v he test
      · exact begintrue h v he test
    obtain ⟨s,pr⟩ := start
    obtain ⟨inp,entry⟩ := prepared test v he pr.cells
    obtain ⟨t,walk,⟨retOk,run,perm,lazy⟩,post⟩ :=
      Lantern.ARM64.Ancestor.execution _ _ _ entry (enter h v he test pr)
    have z := resume h v pr (t := t) retOk run perm lazy post
    obtain ⟨f,tail,mem,stat,abi,fp⟩ := finish false h v z.toExit z.pc
    refine ⟨s,f,fun _ => pr,?_,abi,fp,?_,?_⟩
    · rw [trace,ite_eq_left test]
      apply pr.lift
      rw [h.events,h.code] at tail
      rw [h.events,h.code]
      exact BuilderPaymentQuorum.dwalk_compose_call (k := 1) (by decide) walk tail
    · rw [stat,mem]
      exact inp.finish he test z.result fun x w => pr.cells.outside x (fun st => (v.stackApart _ st).2.2 w)
    · rw [mem];exact parentFrame h.chosen v pr.cells z.frame
  · have start : ∃ s, Bad g e m a s := by
      cases g
      · exact overfalse h v he test
      · exact overtrue h v he test
    obtain ⟨s,pr⟩ := start
    have z : Exit g e s := ⟨pr.run,pr.sp,pr.kept,pr.fp,pr.cells.saved,pr.cells.perm,pr.cells.lazy,pr.cells.load h v⟩
    obtain ⟨f,tail,mem,stat,abi,fp⟩ := finish true h v z pr.pc
    refine ⟨s,f,fun h0 => (test h0).elim,?_,abi,fp,?_,?_⟩
    · rw [trace,ite_eq_right test]; exact pr.lift _ _ tail
    · rw [stat,mem,pr.status]
      exact overflow he test fun x w => pr.cells.outside x (fun st => (v.stackApart _ st).2.2 w)
    · rw [mem];exact fun x _ => pr.cells.outside x

structure Safe (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (tr : List Event) : Prop where
  invoked : calls e tr = names m a
  bound : tr.length ≤ stepBound m a
  space : stackUse e tr ≤ depth g
  access : ∀ w q, q ∈ dataBytes e w tr → if w then Writable a q else Readable a q

def Allowed (e : Contract.Env) (a : Args) (x : DataAccess) :=
  ∀ j, j < x.bytes → ¬stack e (x.address + addr j) →
    if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

theorem allowedStack (v : Valid g e m a) {d : Nat} (hd : d+8 ≤ depth g) (w : Bool) :
    Allowed e a ⟨w,low g e + addr d,8⟩ :=
  fun j hj hn => False.elim (hn (cellIn v d hd j hj))

theorem allowedSlot (he : Entry m a) : Allowed e a ⟨false,addr a.slot,8⟩ := by
  intro j hj _
  exact Or.inr (Or.inr (addr_within_sub (off := 0) he.slotFit (by decide) hj))

def wrapper (bad g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64) :=
  (if bad then early g e a else before g e a c) ++ ending bad g e

theorem wrapperAccess (v : Valid g e m a) (he : Entry m a) (bad : Bool) (x : DataAccess)
    (hx : x ∈ (wrapper bad g e a c).flatMap Event.accesses) : Allowed e a x := by
  cases g <;> cases bad <;> simp only [wrapper,before,early,ending,Bool.false_eq_true,↓reduceIte,
    List.append_nil,List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    (repeat' rcases hx with rfl|hx) <;>
    (try subst x) <;> first | exact allowedStack v (by decide) _ | exact allowedSlot he

end Lantern.Proofs.ARM64.CheckpointBlock
