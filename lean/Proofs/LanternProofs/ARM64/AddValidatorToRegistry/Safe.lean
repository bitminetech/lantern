import LanternProofs.ARM64.AddValidatorToRegistry.Execution
import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.ARM64.AddValidatorToRegistry.Basic

namespace Lantern.Proofs.ARM64.AddValidatorToRegistry

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Proofs.ARM64.lantern_get_total_active_balance (mkEvent)
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
open Lantern.Proofs.AddBuilderToRegistry (first diff byte64 written)
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)
open Lantern.ARM64

abbrev allowed (a : Args) (w : Bool) (q : Reference.Address) :=
  if w then Writable a q else Readable a q ∨ Writable a q

structure Safe (e : Env) (a : Args) (l : List Event) : Prop where
  access : ∀ w q, q ∈ dataBytes e w l → allowed a w q
  low : ∀ x ∈ l, (e.state.sp-x.low).toNat ≤ 0
  names : ∀ c ∈ calls e l, c ∈ spec.callees

variable {l r : List Event}

theorem callsApp (e : Env) (x y : List Event) : calls e (x++y) = calls e x ++ calls e y :=
  List.filterMap_append

theorem Safe.join (h : Safe e a l) (k : Safe e a r) : Safe e a (l++r) := by
  constructor
  · intro w q hq
    rw [ForkDataRoot.bytesAppend,List.mem_append] at hq
    exact hq.elim (h.access w q) (k.access w q)
  · exact fun x hx => (List.mem_append.mp hx).elim (h.low x) (k.low x)
  · intro c hc
    rw [callsApp,List.mem_append] at hc
    exact hc.elim (h.names c) (k.names c)

def Permitted (e : Env) (a : Args) (x : DataAccess) :=
  ∀ q ∈ x.addresses, ¬stack e q → allowed a x.write q

theorem localSafe (_ha : admitted e m a)
    (whereSP : ∀ x ∈ l, x.low = e.state.sp)
    (rw : ∀ x ∈ l.flatMap Event.accesses, Permitted e a x)
    (names : ∀ c ∈ calls e l, c ∈ spec.callees) : Safe e a l := by
  refine ⟨?_,?_,names⟩
  · intro w q hq
    obtain ⟨raw,filt⟩ := List.mem_filter.mp hq
    have ns : ¬stack e q := by intro sk;simp [sk] at filt
    obtain ⟨x,hx,inside⟩ := List.mem_flatMap.mp raw
    obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
    rw [← beq_iff_eq.mp hw]
    exact rw x hx q inside ns
  · intro x hx
    rw [whereSP x hx,BitVec.sub_self];decide

theorem readPerm (fit : Fits p n) (read : ∀ q, Within p n q → Readable a q) :
    Permitted e a ⟨false,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact Or.inl (read _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj)))



theorem writePerm (fit : Fits p n) (dest : ∀ q, Within p n q → Writable a q) :
    Permitted e a ⟨true,addr p,n⟩ := by
  intro q hq _
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact dest _ (ForkDataRoot.byteIn fit (List.mem_range.mp hj))






theorem safeEnd (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    Safe e a (endLog e m a) := by
  have he' := constructorEntry he hs m
  have z := lantern_get_validator_from_deposit.safety (enter e e.state a) m a.deposit he'
  apply localSafe ha z.sp
  · intro d hd
    rcases z.accesses d hd with ⟨p,hp,rfl⟩|⟨p,n,hp,rfl⟩
    · exact writePerm (hp.fits he') (fun q hq => constructorWritable he hs q (hp.wr q hq))
    · exact readPerm (hp.fits he') (fun q hq => Or.inr (hp.rd q hq))
  · intro c h
    have q : calls e (endLog e m a) = [] := z.silent
    erw [q] at h
    contradiction

theorem okLimit (ha : admitted e m a) (he : Entry m a) :
    Safe e a (pathLimitLog e a) := by
  apply localSafe ha
  · simp [pathLimitLog,ev,rd,wr]
  · intro d hd
    simp only [pathLimitLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (countLoc he).fit (countLoc he).rd
  · simp [pathLimitLog,ev,rd,wr,calls]

theorem okValidators (ha : admitted e m a) (he : Entry m a) :
    Safe e a (pathValidatorsLog e a) := by
  apply localSafe ha
  · simp [pathValidatorsLog,ev,rd,wr]
  · intro d hd
    simp only [pathValidatorsLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact readPerm (valLoc he).fit (valLoc he).rd
    · exact readPerm (balLoc he).fit (balLoc he).rd
  · simp [pathValidatorsLog,ev,rd,wr,calls]

theorem okBalances (ha : admitted e m a) (he : Entry m a) :
    Safe e a (pathBalancesLog e a) := by
  apply localSafe ha
  · simp [pathBalancesLog,ev,rd,wr]
  · intro d hd
    simp only [pathBalancesLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (prevLoc he).fit (prevLoc he).rd
  · simp [pathBalancesLog,ev,rd,wr,calls]

theorem okChoose (ha : admitted e m a) (_he : Entry m a) :
    Safe e a (pathChooseLog e a) := by
  apply localSafe ha
  · simp [pathChooseLog,ev,rd,wr]
  · intro d hd
    simp only [pathChooseLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [pathChooseLog,ev,rd,wr,calls]

theorem okPrevious (ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    Safe e a (pathPreviousLog e a) := by
  apply localSafe ha
  · simp [pathPreviousLog,ev,rd,wr]
  · intro d hd
    simp only [pathPreviousLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (currLoc he hf).fit (currLoc he hf).rd
  · simp [pathPreviousLog,ev,rd,wr,calls]

theorem okCurrent (ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    Safe e a (pathCurrentLog e a) := by
  apply localSafe ha
  · simp [pathCurrentLog,ev,rd,wr]
  · intro d hd
    simp only [pathCurrentLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (scoreLoc he hf).fit (scoreLoc he hf).rd
  · simp [pathCurrentLog,ev,rd,wr,calls]

theorem okScores (ha : admitted e m a) (he : Entry m a) (hf : flags a) :
    Safe e a (pathScoresLog e a) := by
  apply localSafe ha
  · simp [pathScoresLog,ev,rd,wr]
  · intro d hd
    simp only [pathScoresLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact readPerm (stopLoc he hf).fit (stopLoc he hf).rd
  · simp [pathScoresLog,ev,rd,wr,calls]

theorem okPrevWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (pathPrevWriteLog e a) := by
  apply localSafe ha
  · simp [pathPrevWriteLog,ev,rd,wr]
  · intro d hd
    simp only [pathPrevWriteLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact writePerm (previousLoc he hs hf).fit (previousLoc he hs hf).wr
    · exact writePerm (prevCountLoc he hf).fit (prevCountLoc he hf).wr
  · simp [pathPrevWriteLog,ev,rd,wr,calls]

theorem okCurrWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (pathCurrWriteLog e a) := by
  apply localSafe ha
  · simp [pathCurrWriteLog,ev,rd,wr]
  · intro d hd
    simp only [pathCurrWriteLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact writePerm (currentLoc he hs hf).fit (currentLoc he hs hf).wr
    · exact writePerm (currCountLoc he hf).fit (currCountLoc he hf).wr
  · simp [pathCurrWriteLog,ev,rd,wr,calls]

theorem okScoreWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) (hf : flags a) :
    Safe e a (pathScoreWriteLog e a) := by
  apply localSafe ha
  · simp [pathScoreWriteLog,ev,rd,wr]
  · intro d hd
    simp only [pathScoreWriteLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact writePerm (inactivityLoc he hs hf).fit (inactivityLoc he hs hf).wr
    · exact writePerm (scoreCountLoc he hf).fit (scoreCountLoc he hf).wr
  · simp [pathScoreWriteLog,ev,rd,wr,calls]

theorem okBalanceWrite (ha : admitted e m a) (he : Entry m a) (hs : sufficient a) :
    Safe e a (pathBalanceWriteLog e a) := by
  apply localSafe ha
  · simp [pathBalanceWriteLog,ev,rd,wr]
  · intro d hd
    simp only [pathBalanceWriteLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl
    · exact readPerm he.amountFit (fun _ hq => Or.inr (.inr (.inr hq)))
    · exact writePerm (balanceLoc he hs).fit (balanceLoc he hs).wr
    · exact writePerm (balCountLoc he).fit (balCountLoc he).wr
  · simp [pathBalanceWriteLog,ev,rd,wr,calls]

theorem okRecord (ha : admitted e m a) (he : Entry m a) :
    Safe e a (pathRecordLog e a) := by
  apply localSafe ha
  · simp [pathRecordLog,ev,rd,wr]
  · intro d hd
    simp only [pathRecordLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl
    · exact writePerm (countLoc he).fit (countLoc he).wr
  · simp [pathRecordLog,ev,rd,wr,calls]

theorem okSmall (ha : admitted e m a) (_he : Entry m a) :
    Safe e a (pathSmallLog e a) := by
  apply localSafe ha
  · simp [pathSmallLog,ev,rd,wr]
  · intro d hd
    simp only [pathSmallLog,ev,rd,wr,List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  · simp [pathSmallLog,ev,rd,wr,calls]

end Lantern.Proofs.ARM64.AddValidatorToRegistry
