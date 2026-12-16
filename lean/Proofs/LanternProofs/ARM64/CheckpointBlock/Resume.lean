import LanternProofs.ARM64.CheckpointBlock.Enter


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
    exact List.mem_cons_of_mem _ hx
  have copy (d : Nat) (hd : d+8 ≤ depth g) :
      u64At t.mem.read8 (loc (low g e) d) = u64At s.mem.read8 (loc (low g e) d) := by
    refine word (location (lowFit v) hd).2 (Nat.le_refl _) (Nat.le_refl _) ?_
    intro x hx
    apply post.2
    intro w
    have st : stack e x := by apply lowStack v;unfold Within loc at *;omega
    apply (v.stackApart _ st).2.2
    exact w
  refine ⟨⟨run,abi.1.2.1.trans pr.sp,?_,abi.2.trans pr.fp,?_,fun x => (perm x).trans (pr.cells.perm x),
    fun x hx => lazy x (pr.cells.lazy x hx),?_⟩,abi.1.1.trans pr.link,post.1,post.2⟩
  · intro j lo hi
    refine Eq.trans ?_ (pr.saved j lo hi)
    by_cases eq : j = 18
    · subst j; exact abi.1.2.2.2
    exact abi.1.2.2.1 j (by omega) (by omega)
  · intro x hx
    have hd : x.1+8 ≤ 16 := by
      simp only [saved,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> simp
    exact (copy x.1 (by unfold depth;omega)).trans (slots x hx)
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

end Lantern.Proofs.ARM64.CheckpointBlock
