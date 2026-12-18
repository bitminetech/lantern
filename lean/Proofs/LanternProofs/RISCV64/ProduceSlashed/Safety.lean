import LanternProofs.RISCV64.ProduceSlashed.Execute

noncomputable section
namespace Lantern.Proofs.RISCV64.ProduceSlashed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {z : Record} {rs : List Record}

def Good (e : Env) (a : Args) (d : DataAccess) :=
  ∀ q ∈ d.addresses, stack e q ∨ Within a.out 8 q ∨ (d.write = false ∧ Readable a q)

def Valid (e : Env) (a : Args) (ev : Event) :=
  (ev.sp = low e ∨ ev.sp = e.cpu.reg 2) ∧ (ev.target = none ∨ ev.target = some (target e)) ∧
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

theorem pairOK (ha : admitted e m a) (hn : 8*n+8 ≤ 96) (w : Bool) :
    Valid e a (pairEvent e i w n) := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  intro d hd q hq
  obtain rfl := List.mem_singleton.mp hd
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  exact .inl (slotByte ha hn (List.mem_range.mp hj))

theorem unframed : Valid e a (row e i (e.cpu.reg 2) []) :=
  ⟨.inr rfl,.inl rfl,fun _ h => (List.not_mem_nil h).elim⟩

theorem safeFrame (ha : admitted e m a) : Safe e a (prologue e) ∧ Safe e a (restoreEvents e) := by
  constructor
  · refine safeCons.mpr ⟨unframed,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 0) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 1) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 2) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 3) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 4) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 5) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 6) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 7) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 8) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 9) ha (by decide) true,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 10) ha (by decide) true,?_⟩
    exact nilSafe
  · refine safeCons.mpr ⟨pairOK (n := 0) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 1) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 2) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 3) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 4) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 5) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 6) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 7) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 8) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 9) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨pairOK (n := 10) ha (by decide) false,?_⟩
    refine safeCons.mpr ⟨silentOK,?_⟩
    refine safeCons.mpr ⟨unframed,?_⟩
    exact nilSafe

theorem nestedSafety (he : Entry m a) (cur : Cursor m a p (z::rs)) (hk : z.kind = 6) :
    Safe e a (nestedLog e m a p z) ∧
    (nestedLog e m a p z).length ≤ 10*(z.first.length+z.second.length)+36 := by
  let b := view e
  let d := child a p z
  have ent := (cur.invoke he (Input.initial ..) hk).1
  have hs := ProduceInSlashing.safety b m d ent
  refine ⟨?_,hs.steps⟩
  intro ev hev
  refine ⟨.inl ((hs.sp ev hev).trans (viewSp e)),.inl ?_,?_⟩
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
      rw [show addr (d.record+off) + addr j = addr (d.record+off+j) from (BitVec.ofNat_add ..).symm]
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
      show Valid e a (rd e 124 a.out) from outOK he false,nilSafe,true_and,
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
  have nin : (prologue e).length = 12 := rfl
  have nout : (restoreEvents e).length = 13 := rfl
  simp only [events,initEvents,finalEvents,safeApp,safeCons,silentOK,readOK he.length,outOK he true,
    nilSafe,safe,enter,leave,true_and,List.length_append,List.length_cons,List.length_nil,nin,nout,budget]
  omega

end Lantern.Proofs.RISCV64.ProduceSlashed
