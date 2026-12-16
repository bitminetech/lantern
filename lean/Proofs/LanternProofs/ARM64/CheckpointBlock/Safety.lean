import LanternProofs.ARM64.CheckpointBlock.Execution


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

theorem wrapperSP (g : Bool) (e : Contract.Env) (a : Args) (c : BitVec 64)
    (ok : Bool) (x : Event) (hx : x ∈ wrapper ok g e a c) :
    x.low = e.state.sp ∨ x.low = low g e := by
  cases g <;> cases ok <;>
    simp only [wrapper,before,early,ending,Bool.false_eq_true,↓reduceIte,List.append_nil,
      List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx <;>
    (repeat' rcases hx with rfl|hx) <;> (try subst x) <;> first | exact .inl rfl | exact .inr rfl

theorem safety (h : Layout g e a c) (v : Valid g e m a) (he : Entry m a)
    (pr : high m a = 0 → Pre g e m a c s) : Safe g e m a (trace g e m a c s) := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold trace names
    split
    · rename_i test
      have ce := (prepared test v he (pr test).cells).2
      have no : calls e (body g e a c s) = [] :=
        (Lantern.ARM64.Ancestor.safety (child e c a s) s.mem.read8 _ ce).silent
      unfold calls at no
      simp [calls,List.filterMap_append,before,ending,no,h.name]
    · rfl
  · unfold trace
    split
    · rename_i test
      have ce := (prepared test v he (pr test).cells).2
      have u := (Lantern.ARM64.Ancestor.safety (child e c a s) s.mem.read8 _ ce).steps
      have bound : (body g e a c s).length ≤ 8*a.size+10 := u
      simp [before,ending,stepBound];omega
    · simp [early,ending,stepBound];omega
  · apply stackUse_le_of_all
    intro x hx
    have both : x.low = e.state.sp ∨ x.low = low g e := by
      unfold trace at hx
      split at hx
      · rename_i test
        simp only [List.mem_append] at hx
        rcases hx with u|u|u
        · exact wrapperSP g e a c false x (List.mem_append.mpr (.inl u))
        · have ce := (prepared test v he (pr test).cells).2
          have ok := Lantern.ARM64.Ancestor.safety (child e c a s) s.mem.read8 _ ce
          exact .inr ((ok.sp _ u).trans (pr test).sp)
        · exact wrapperSP g e a c false x (List.mem_append.mpr (.inr u))
      · exact wrapperSP g e a c true x hx
    rcases both with z|z
    · rw [z,BitVec.sub_self];exact Nat.zero_le _
    · rw [z,low]
      cases g <;> simp [depth,addr] <;> bv_omega
  · intro w q hq
    have ns : ¬stack e q := by
      have z := (List.mem_filter.mp hq).2
      simp only [Bool.and_eq_true,Bool.not_eq_true,decide_eq_false_iff_not] at z
      simpa using z.1
    obtain ⟨x,hx,atq⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp atq
    have jlt := List.mem_range.mp hj
    unfold trace at hx
    split at hx
    · rename_i test
      have ce := (prepared test v he (pr test).cells).2
      have ok := Lantern.ARM64.Ancestor.safety (child e c a s) s.mem.read8 _ ce
      by_cases sub : x ∈ (body g e a c s).flatMap Event.accesses
      · rcases ok.accesses x sub with ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
        · exact writeParent h.chosen v ns (addr_within_sub ce.outFits hd jlt)
        · exact readParent h.chosen v ns (.inl (addr_within_sub ce.storeFit hd jlt))
        · exact readParent h.chosen v ns (.inr (.inl (addr_within_sub ce.nodeFit hd jlt)))
        · exact readParent h.chosen v ns (.inr (.inr (addr_within_sub ce.slotFit hd jlt)))
      · apply wrapperAccess v he false (c := c) x _ j jlt ns
        simpa only [wrapper,Bool.false_eq_true,↓reduceIte,List.flatMap_append,List.mem_append,sub,false_or] using hx
    · exact wrapperAccess v he true (c := c) x hx j jlt ns

end Lantern.Proofs.ARM64.CheckpointBlock
