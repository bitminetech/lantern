import LanternProofs.ARM64.GetAncestor.Enter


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

open Lantern.ARM64.Ancestor (floatingState)

structure Exit (g : Bool) (e : Contract.Env) (s : State) : Prop where
  run : s.status = .Running
  sp : s.sp = low g e
  kept : ∀ j, 18 ≤ j → j ≤ 28 → get s j = get e.state j
  fp : floatingState s = floatingState e.state
  slots : Slots (low g e) s.mem.read8 (saved e)
  perm : ∀ p, s.mem.perm p = e.state.mem.perm p
  lazy : ∀ p, e.state.mem.isLazyFree p = false → s.mem.isLazyFree p = false
  loaded : e.prog.CodeLoaded s.mem

structure Back (g : Bool) (e : Contract.Env) (a : Args) (s t : State) : Prop extends Exit g e t where
  pc : t.pc = pcAt e (site g+1)
  out : g = false → t.mem.read64 (low g e + addr 56) = addr a.out
  result : Ancestor.result s.mem.read8 (inner a (tmp g e)) (get t 0).toNat t.mem.read8
  frame : ∀ x, ¬Within (inner a (tmp g e)).out 16 x → t.mem.read8 x = s.mem.read8 x

theorem resume (h : Layout g e a c) (v : Valid g e m a) (pr : Pre g e m a c s)
    (abi : Returned (child e c a s) t ∧ floatingState t = floatingState s)
    (run : t.status = .Running)
    (perm : ∀ x, t.mem.perm x = s.mem.perm x)
    (lazy : ∀ x, s.mem.isLazyFree x = false → t.mem.isLazyFree x = false)
    (post : Ancestor.Post s.mem.read8 (inner a (tmp g e)) (get t 0).toNat t.mem.read8) :
    Back g e a s t := by
  have slots : Slots (low g e) s.mem.read8 (saved e) := by
    intro x hx
    apply pr.cells.saved
    cases g
    · exact List.mem_append_right _ hx
    · exact hx
  have copy (d : Nat) (hd : d+8 ≤ depth g) (sep : g = false → d+8 ≤ 40 ∨ 56 ≤ d) :
      u64At t.mem.read8 (loc (low g e) d) = u64At s.mem.read8 (loc (low g e) d) := by
    refine word (location (lowFit v) hd).2 (Nat.le_refl _) (Nat.le_refl _) ?_
    intro x hx
    apply post.2
    intro w
    have st : stack e x := by apply lowStack v;unfold Within loc at *;omega
    apply (v.stackApart _ st).2.2
    refine outSpan ?_ w
    intro ng hw
    have eq : g = false := by simp [h.chosen,ng]
    have := sep eq
    unfold Within tmp loc at *
    omega
  refine ⟨⟨run,abi.1.2.1.trans pr.sp,?_,abi.2.trans pr.fp,?_,fun x => (perm x).trans (pr.cells.perm x),
    fun x hx => lazy x (pr.cells.lazy x hx),?_⟩,abi.1.1.trans pr.link,?_,post.1,post.2⟩
  · intro j lo hi
    refine Eq.trans ?_ (pr.saved j lo hi)
    by_cases eq : j = 18
    · subst j; exact abi.1.2.2.2
    exact abi.1.2.2.1 j (by omega) (by omega)
  · intro x hx
    have hd : x.1+8 ≤ 16 := by
      simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp
    exact (copy x.1 (by unfold depth;split <;> omega) (by intro;omega)).trans (slots x hx)
  · refine codeLoaded_of_mem_eq (pr.cells.load h v) (fun i hi => post.2 _ ?_) perm lazy
    have hb : e.prog.base = e.base := by rw [h.code]; rfl
    have hs' : e.prog.code.length = e.textBytes := by
      rw [h.code,ofWords_code_length,Array.length_toList,length,h.text]
    rw [hs'] at hi
    have hp := v.placed
    have im : image e (e.prog.base + BitVec.ofNat 64 i) := by
      unfold image Within
      rw [hb,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
        Nat.mod_eq_of_lt (by omega)]
      omega
    intro w
    exact v.dataApart _ (writeParent h.chosen v (fun st => (v.stackApart _ st).1 im) w) im
  · intro eq; subst eq
    have savedOut : Slots (low false e) t.mem.read8 [(56,addr a.out)] := by
      intro x hx
      rw [List.mem_singleton.mp hx]
      exact (copy 56 (by decide) (by simp)).trans
        (pr.cells.saved (56,addr a.out) (by simp [packed]))
    exact slotRead (lowFit v) (by decide : 56+8 ≤ depth false) savedOut (by simp)

end Lantern.Proofs.ARM64.GetAncestor
