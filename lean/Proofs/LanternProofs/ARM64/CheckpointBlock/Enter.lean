import LanternProofs.ARM64.CheckpointBlock.Pre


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

theorem migrate (h : Layout g e a c) (v : Valid g e m a) (pr : Pre g e m a c s) :
    (child e c a s).prog.CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq h.loaded (fun i hi => ?_) pr.cells.perm pr.cells.lazy
  rw [v.memory]
  apply pr.cells.outside
  apply (h.images _ ?_).1
  have len : (child e c a s).prog.code.length = 80 := by
    simp only [child,ofWords_code_length,Array.length_toList]
    cases a.shape <;> rfl
  rw [len] at hi
  have fit := h.fits
  unfold Fits at fit
  change Within c.toNat 80 (c + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem enter (h : Layout g e a c) (v : Valid g e m a) (he : Entry m a)
    (test : high m a = 0) (pr : Pre g e m a c s) :
    Lantern.ARM64.Ancestor.admitted (child e c a s) s.mem.read8 (inner a (tmp g e)) := by
  have ce := (prepared test v he pr.cells).2
  refine ⟨⟨rfl,rfl,?_,rfl⟩,migrate h v pr,h.fits,pr.run,?_,fun _ => rfl,by simp [argsList],?_,?_,
    ?_,rfl,Nat.zero_le _,?_,?_,?_,?_,?_⟩
  · rw [shape]; rfl
  · change s.pc = c + 0#64; rw [pr.pc,BitVec.add_zero]
  · intro i hi
    change i < 4 at hi
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · change get s 0 = addr (inner a (tmp g e)).store
      rw [store];exact pr.x0
    · exact pr.x1
    · exact pr.x2
    · exact pr.x3
  · intro x hx
    have st := ce.storeFit
    have no := ce.nodeFit
    have sl := ce.slotFit
    have ot := ce.outFits
    have sz : 2224 ≤ (inner a (tmp g e)).extent := by rw [extent];exact room he
    simp only [argsList,List.mem_cons,List.not_mem_nil,or_false] at hx
    unfold Fits at st no sl ot
    rcases hx with rfl|rfl|rfl|rfl <;> omega
  · change s.sp.toNat % 16 = 0
    rw [pr.sp]; exact lowAligned v
  · intro q hq; change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hq; omega
  · intro q w im
    obtain ⟨ns,nw,_⟩ := h.images q im
    exact nw (writeParent h.chosen v ns w)
  · intro q hq; change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at hq; omega
  · intro q r
    apply canRead_of_perm_mono pr.cells.perm pr.cells.lazy
    by_cases hs : stack e q
    · exact (v.stackPerm q hs).1
    exact v.readPerm q (readParent h.chosen v hs r)
  · intro q w
    have ok : e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true := by
      by_cases hs : stack e q
      · exact v.stackPerm q hs
      exact v.writePerm q (writeParent h.chosen v hs w)
    exact ⟨canRead_of_perm_mono pr.cells.perm pr.cells.lazy _ _ ok.1,
      (canWrite_of_perm_eq pr.cells.perm q 1).trans ok.2⟩

end Lantern.Proofs.ARM64.CheckpointBlock
