import LanternProofs.ARM64.ProduceSlashed.Execute

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

def Good (e : Env) (a : Args) (d : DataAccess) :=
  ∀ q ∈ d.addresses, stack e q ∨ Within a.out 8 q ∨ (d.write = false ∧ Readable a q)

def Valid (e : Env) (a : Args) (ev : Event) :=
  (ev.low = low e ∨ ev.low = e.state.sp) ∧ (ev.target = none ∨ ev.target = some (target e)) ∧
    ∀ d ∈ ev.accesses, Good e a d

def Safe (e : Env) (a : Args) (l : List Event) := ∀ ev ∈ l, Valid e a ev

theorem safeApp {l r : List Event} : Safe e a (l++r) ↔ Safe e a l ∧ Safe e a r := by
  simp [Safe]
  grind

theorem safeCons {x : Event} {l : List Event} : Safe e a (x::l) ↔ Valid e a x ∧ Safe e a l := by
  simp [Safe]

theorem nilSafe : Safe e a [] := by simp [Safe]
theorem silentOK : Valid e a (quiet e i) := ⟨.inl rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩
theorem callOK : Valid e a (callEvent e) := ⟨.inl rfl,.inr rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem goodOut (he : Entry m a) (w : Bool) : Good e a ⟨w,addr a.out,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inr (.inl (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) (List.mem_range.mp hj)))

theorem goodIn (sp : Span a p 8) : Good e a ⟨false,addr p,8⟩ := by
  intro q hq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inr (.inr ⟨rfl,sp.add (List.mem_range.mp hj)⟩)

theorem outOK (he : Entry m a) (w : Bool) : Valid e a (rwEvent e i w a.out) :=
  ⟨.inl rfl,.inl rfl,fun _ h => (List.mem_singleton.mp h).symm ▸ goodOut he w⟩

theorem readOK (sp : Span a p 8) : Valid e a (rd e i p) :=
  ⟨.inl rfl,.inl rfl,fun _ h => (List.mem_singleton.mp h).symm ▸ goodIn sp⟩

theorem pairOK (ha : admitted e m a) {n : Nat} (hn : n+16 ≤ 96)
    {sp : BitVec 64} (hs : sp = low e ∨ sp = e.state.sp) (w : Bool) :
    Valid e a ⟨e.base+addr (4*i),sp,pairAccess e w n,none⟩ := by
  refine ⟨hs,.inl rfl,?_⟩
  intro d hd q hq
  left
  change d ∈ pairAccess e w n at hd
  simp only [pairAccess,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl <;> obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  · exact stackWordByte ha n j (by omega) (List.mem_range.mp hj)
  · exact stackWordByte ha (n+8) j (by omega) (List.mem_range.mp hj)

theorem safeFrame (ha : admitted e m a) : Safe e a (saveEvents e) ∧ Safe e a (restoreEvents e a) := by
  constructor
  · refine safeCons.mpr ⟨pairOK (i := 0) (n := 0) ha (by decide) (Or.inr rfl) true,?_⟩
    refine safeCons.mpr ⟨silentOK,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 2) (n := 16) ha (by decide) (Or.inl rfl) true,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 3) (n := 32) ha (by decide) (Or.inl rfl) true,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 4) (n := 48) ha (by decide) (Or.inl rfl) true,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 5) (n := 64) ha (by decide) (Or.inl rfl) true,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 6) (n := 80) ha (by decide) (Or.inl rfl) true,?_⟩
    exact nilSafe
  · refine safeCons.mpr ⟨pairOK (i := 39) (n := 80) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 40) (n := 64) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 41) (n := 48) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 42) (n := 32) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 43) (n := 16) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨pairOK (i := 44) (n := 0) ha (by decide) (Or.inl rfl) false,?_⟩
    refine safeCons.mpr ⟨⟨.inr rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩,?_⟩
    exact nilSafe

theorem nestedSafety (he : Entry m a) (cur : Cursor m a p (z::rs)) (hk : z.kind = 6) :
    Safe e a (nestedLog e m a p z) ∧
    (nestedLog e m a p z).length ≤ 8*(z.first.length+z.second.length)+38 := by
  let b := nested e {e.state with sp := low e}
  let d := child a p z
  have ent := (cur.invoke he (Input.initial ..) hk).1
  have hs := ProduceInSlashing.safety b m d ent
  refine ⟨?_,hs.steps⟩
  intro ev hev
  refine ⟨.inl (hs.sp ev hev),.inl ?_,?_⟩
  · cases eq : ev.target with
    | none => rfl
    | some t =>
      have bad : b.calleeName t ∈ calls b (nestedLog e m a p z) :=
        List.mem_filterMap.mpr ⟨ev,hev,by rw [eq];rfl⟩
      exact (List.not_mem_nil (hs.silent ▸ bad)).elim
  · intro x hx
    rcases hs.accesses x (List.mem_flatMap.mpr ⟨ev,hev,hx⟩) with rfl | rfl | ⟨off,n,hd,rfl⟩
    · exact goodOut he true
    · exact goodIn he.index
    · intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      have lt : j < n := List.mem_range.mp hj
      have fit : d.record + Lantern.Reference.ProduceInSlashing.extent d ≤ 2^64 := ent.recordFit
      refine .inr (.inr ⟨rfl,cur.covers he hk (.inr ?_)⟩)
      change Within d.record (Lantern.Reference.ProduceInSlashing.extent d) (addr (d.record+off) + addr j)
      rw [wordPlus]
      simp only [Within,addr,BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega

theorem safeTest (he : Entry m a) (cur : Cursor m a p (z::rs)) :
    Safe e a (testEvents e m a p z) ∧
      (testEvents e m a p z).length ≤ 64 + (if z.kind = 6 then 10*(z.first.length+z.second.length) else 0) := by
  unfold testEvents
  by_cases hk : z.kind = 5
  · rw [ite_eq_left hk]
    unfold propEvents
    split <;>
      simp only [safeApp,safeCons,silentOK,readOK (cur.kind he),readOK he.index,
        readOK (cur.proposer he hk),nilSafe,true_and,List.length_append,List.length_cons,List.length_nil] <;> omega
  rw [ite_eq_right hk]
  by_cases six : z.kind = 6
  · obtain ⟨safe,steps⟩ := nestedSafety (e := e) he cur six
    simp only [ite_eq_left six,attEvents,safeApp,safeCons,silentOK,callOK,safe,readOK (cur.kind he),
      show Valid e a (rd e 26 a.out) from outOK he false,nilSafe,true_and,
      List.length_append,List.length_cons,List.length_nil]
    omega
  simp only [ite_eq_right six,safeApp,safeCons,silentOK,readOK (cur.kind he),nilSafe,true_and,
    List.length_append,List.length_cons,List.length_nil]
  decide

theorem safeTrace (he : Entry m a) (cur : Cursor m a p rs) :
    Safe e a (trace e m a p rs) ∧ (trace e m a p rs).length ≤ 3 + cost rs := by
  induction rs generalizing p with
  | nil => simp [trace,safeCons,silentOK,nilSafe,cost]
  | cons z rs ih =>
    obtain ⟨safe,steps⟩ := safeTest (e := e) he cur
    obtain ⟨next,tail⟩ := ih cur.next
    rw [trace,cost]
    split <;> simp only [advanceEvents,safeApp,safeCons,silentOK,readOK (cur.size he),nilSafe,
      safe,next,true_and,List.length_append,List.length_cons,List.length_nil] <;> omega

theorem safety (he : Entry m a) (ha : admitted e m a) :
    Safe e a (events e m a) ∧ (events e m a).length ≤ budget a := by
  obtain ⟨safe,steps⟩ := safeTrace (e := e) he (Cursor.startAt he)
  obtain ⟨enter,leave⟩ := safeFrame ha
  have nin : (saveEvents e).length = 7 := rfl
  have nout : (restoreEvents e a).length = 7 := rfl
  simp only [events,initEvents,finalEvents,safeApp,safeCons,silentOK,readOK he.length,outOK he true,
    nilSafe,safe,enter,leave,true_and,List.length_append,List.length_cons,List.length_nil,nin,nout,budget]
  omega

end Lantern.ARM64.ProduceSlashed
