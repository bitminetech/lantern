import LanternProofs.ARM64.GetAncestor.Cases


namespace Lantern.Proofs.ARM64.GetAncestor

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetAncestor Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape)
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

def completed (m : Lantern.Reference.Memory) (a : Args) := decide (Ancestor.code (ref m a) = 0)

def body (g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64) (s : State) :=
  footprint (child e c a s) s.mem.read8 (inner a (tmp g e))

def trace (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args)
    (c : BitVec 64) (s : State) :=
  before g e a c ++ (body g e a c s ++ suffix g e a (completed m a))

theorem execution (h : Layout g e a c) (v : Valid g e m a) (he : Entry m a) :
    ∃ s f, Pre g e m a c s ∧
      DWalk e.prog e.mkEvent 0 e.state f (trace g e m a c s) ∧
      Returned e f ∧ floatingState f = floatingState e.state ∧
      result m a (get f 0).toNat f.mem.read8 ∧
      ∀ x, ¬Writable a x → ¬stack e x → f.mem.read8 x = m x := by
  have start : ∃ s, Pre g e m a c s := by
    cases g
    · exact beginfalse h v he
    · exact begintrue h v he
  obtain ⟨s,pr⟩ := start
  obtain ⟨inp,entry⟩ := prepared h.chosen v he pr.cells
  obtain ⟨t,walk,⟨retOk,run,perm,lazy⟩,post⟩ :=
    Lantern.ARM64.Ancestor.execution _ _ _ entry (enter h v he pr)
  have z := resume h v pr (t := t) retOk run perm lazy post
  have ok : Done g e m a t := by
    cases g
    · by_cases test : (get t 0).toNat = 0
      · exact hit h v he pr z test
      · exact miss h v he pr z test
    · exact completeG h v he pr z
  obtain ⟨f,tail,abi,fp,outside⟩ := ok
  have status : (get t 0).toNat = Ancestor.code (ref m a) := z.result.1.trans (congrArg _ (inp.answer he))
  refine ⟨s,f,pr,pr.lift _ _ ?_,abi,fp,outside⟩
  rw [status,h.events,h.code] at tail
  rw [h.events,h.code]
  exact BuilderPaymentQuorum.dwalk_compose_call (k := 1) (by decide) walk tail

structure Safe (g : Bool) (e : Contract.Env) (m : Lantern.Reference.Memory)
    (a : Args) (tr : List Event) : Prop where
  invoked : calls e tr = ["lantern_ancestor"]
  bound : tr.length ≤ stepBound m a
  space : stackUse e tr ≤ depth g
  access : ∀ w q, q ∈ dataBytes e w tr → if w then Writable a q else Readable a q

def Allowed (e : Contract.Env) (a : Args) (x : DataAccess) :=
  ∀ j, j < x.bytes → ¬stack e (x.address + addr j) →
    if x.write then Writable a (x.address + addr j) else Readable a (x.address + addr j)

theorem allowedStack (v : Valid g e m a) {d : Nat} (hd : d+8 ≤ depth g) (w : Bool) :
    Allowed e a ⟨w,low g e + addr d,8⟩ :=
  fun j hj hn => False.elim (hn (cellIn v d hd j hj))

theorem allowedNode (he : Entry m a) : Allowed e a ⟨false,addr a.node,8⟩ := by
  intro j hj _
  exact Or.inr (Or.inl (addr_within_sub (off := 0) he.nodeFit (minWidth a) hj))

theorem allowedOut (he : Entry m a) : Allowed e a ⟨true,addr a.out,8⟩ := by
  intro j hj _
  exact addr_within_sub (off := 0) he.outFits (minWidth a) hj

theorem allowedSlot (he : Entry m a) : Allowed e a ⟨false,addr a.slot,8⟩ := by
  intro j hj _
  exact Or.inr (Or.inr (addr_within_sub (off := 0) he.slotFit (by decide) hj))

theorem wrapperAccess (v : Valid g e m a) (he : Entry m a) (ok : Bool) (x : DataAccess)
    (hx : x ∈ (before g e a c ++ suffix g e a ok).flatMap Event.accesses) : Allowed e a x := by
  cases g <;> cases ok <;> simp only [before,suffix,ending,Bool.false_eq_true,↓reduceIte,
    List.append_nil,List.cons_append,List.nil_append,List.flatMap_cons,List.flatMap_nil,
    List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    (repeat' rcases hx with rfl|hx) <;>
    (try subst x) <;>
    first | exact allowedStack v (by decide) _ | exact allowedNode he | exact allowedSlot he | exact allowedOut he

end Lantern.Proofs.ARM64.GetAncestor
