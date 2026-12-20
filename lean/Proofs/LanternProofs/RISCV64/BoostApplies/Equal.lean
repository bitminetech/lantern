import LanternProofs.RISCV64.BoostApplies.Blocks

noncomputable section
namespace Lantern.Proofs.RISCV64.BoostApplies

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BoostApplies
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

def routeLog (m : Lantern.Reference.Memory) (a : Args) := path m a .riscv64 ++ [((match ref m a with | .applyBoost => 156 | .suppress => 168 | .overflow => 176 | .invalidIndex => 184),Touch.none)]
def footprint (e : Env) (m : Lantern.Reference.Memory) (a : Args) := (routeLog m a).map (observe e)

structure Replay (e : Env) (m : Lantern.Reference.Memory) (a : Args) where
  final : Final
  walk : SailWalk e.canRead e.sail e.cpu final.sail final.cpu (footprint e m a)
  returnAbi : Returned e final ∧ SystemRegistersAgree e.sail final.sail
  written : (spec).result m a (final.cpu.reg 10).toNat final.cpu.mem
  frame : ∀ q, ¬(spec).writable m a q → final.cpu.mem q = m q
  board : ScalarBoard final.sail
  agree : StateAgrees e.canRead final.sail final.cpu




private theorem preserved : ∀ k : Fin Lantern.Models.RISCV64.lp64dPreservedRegs.length,
    Keep (BitVec.ofNat 5 Lantern.Models.RISCV64.lp64dPreservedRegs[k.val]) := by decide

theorem replay (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (ha : admitted e m a) (he : Entry m a) : Nonempty (Replay e m a) := by
  have h := ha.2.1
  let s0 := e.cpu
  let m0 := e.sail
  have ag0 : StateAgrees e.canRead m0 s0 := by rw [← ha.1.view]; exact h.view
  have bd0 : ScalarBoard m0 := ha.1.board ▸ h.board
  have code : Placed a.preset e.canRead e.base e.cpu.mem := ha.1.placed ▸ h.placed
  have pc0 : s0.pc = pcAt e 0 := by rw [show s0.pc = _ from h.pc, ha.1.entryOffset]; rfl

  have start : (backend e m a).start ⟨m0,s0⟩ :=
    ⟨⟨⟨pc0,code,ag0,bd0⟩,fun _ _ => rfl,fun q _ => h.memory q⟩,
      h.argRegs 0 (by simp [argsList]),h.argRegs 1 (by simp [argsList]),
      h.argRegs 2 (by simp [argsList]),h.argRegs 3 (by simp [argsList]),
      funext h.memory⟩
  obtain ⟨⟨u,s⟩,⟨hs,val⟩,res,frame,seg⟩ := (blocks ha he).run start
  let j := (match ref m a with | .applyBoost => 156 | .suppress => 168 | .overflow => 176 | .invalidIndex => 184)
  change Live e m a j u s at hs
  change s.reg 10 = addr ((ref m a).status) at val
  have off : j = 156 ∨ j = 168 ∨ j = 176 ∨ j = 184 := by unfold j;cases ref m a <;> simp
  have even : (s.reg 1).toNat % 2 = 0 := by
    rw [hs.held 1 (by decide)];exact h.raEven
  obtain ⟨v,rt,bd,ag,sys⟩ := retireEnd u s hs.ready.agree hs.ready.board even
  have dec : Dec32 a.preset u j return32 := by
    rcases off with hh | hh | hh | hh <;> rw [hh]
    · exact decode156 _ _ hs.ready.board
    · exact decode168 _ _ hs.ready.board
    · exact decode176 _ _ hs.ready.board
    · exact decode184 _ _ hs.ready.board
  have wide : isRVC (half a.preset j) = false := by
    rcases off with hh | hh | hh | hh <;> rw [hh]
    · exact wide156 _
    · exact wide168 _
    · exact wide176 _
    · exact wide184 _
  have step := step32 hs.ready.agree hs.ready.board hs.ready.code j (by omega) (by omega)
    hs.ready.pc return32 wide dec rt
  let f : Final := ⟨v,cpuStep s return32⟩
  have last : SailWalk e.canRead u s f.sail f.cpu [quiet e j] := by
    have ev : (⟨s.pc,s.reg 2,accesses s return32,none⟩ : Event) = quiet e j := by
      rw [hs.ready.pc,hs.sp];rfl
    rw [← ev]
    exact .last rfl step rfl ag
  change Prefix e ⟨m0,s0⟩ ⟨u,s⟩ _ at seg
  refine ⟨⟨f,?_,⟨⟨?_,?_⟩,seg.2.trans sys⟩,?_,hs.memory,bd,ag⟩⟩
  · rw [footprint,routeLog,List.map_append]
    exact seg.1 last
  · change s.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
    rw [lantern_store_size.evenMask _ even,hs.held 1 (by decide)]
  · intro k hk
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hk
    exact hs.held _ (preserved ⟨i,hi⟩)
  · change result m a (s.reg 10).toNat s.mem
    rw [val,addrNat (show (ref m a).status < cap by cases ref m a <;> decide)]
    exact res

theorem allowed (e : Env) (he : Entry m a) (w : Bool) (q : Lantern.Reference.Address)
    (h : q ∈ dataBytes e w (footprint e m a)) :
    if w then spec.writable m a q else spec.readable m a q := by
  obtain ⟨xx,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ev,hev,hxx⟩ := List.mem_flatMap.mp hx
  obtain ⟨⟨i,k⟩,hi,rfl⟩ := List.mem_map.mp hev
  have ok : Safe a (routeLog m a) := safeAppend (pathSafe .riscv64 he).1 (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    subst x;trivial)
  have good := ok _ hi
  cases k with
  | none => cases hxx
  | read p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a false p from good) (List.mem_range.mp hj)
  | write p =>
    obtain rfl := List.mem_singleton.mp hxx
    exact Grant.byte (show Grant a true p from good) (List.mem_range.mp hj)

theorem lengthBound (e : Env) (he : Entry m a) : (footprint e m a).length ≤ stepBound m a := by
  have b := (pathSafe .riscv64 he).2
  simp only [stepBound,footprint,List.length_map,routeLog,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem callFree (e : Env) (m : Lantern.Reference.Memory) (a : Args) : calls e (footprint e m a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c h
  obtain ⟨v,hv,hc⟩ := List.mem_filterMap.mp h
  obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
  cases u <;> cases hc

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) : stackUse e (footprint e m a) = 0 := by
  have allSp : ∀ ev ∈ footprint e m a, ev.sp = e.cpu.reg 2 := by
    intro ev hv
    obtain ⟨⟨i,u⟩,_,rfl⟩ := List.mem_map.mp hv
    cases u <;> rfl
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons,List.foldl_cons,h ev (List.mem_cons_self ..),BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

private theorem samePath {e f : Env} (a : Args) {m₁ m₂ : Lantern.Reference.Memory}
    (he : Entry m₁ a) (hm : Same m₁ m₂ a) (hb : e.base = f.base)
    (hs : e.cpu.reg 2 = f.cpu.reg 2) : footprint e m₁ a = footprint f m₂ a := by
  obtain ⟨route,out⟩ := sameResult .riscv64 he hm
  unfold footprint routeLog
  rw [route,out]
  apply List.map_congr_left
  rintro ⟨i,k⟩ _
  cases k <;> simp only [observe,row,low,hb,hs]

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    (spec).Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (allowed e he true q hq),
    fun q hq => Or.inl (allowed e he false q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, ?_, ?_, rfl⟩
  · intro c hc
    change c ∈ calls e (footprint e m a) at hc
    rw [callFree e m a] at hc
    exact (List.not_mem_nil hc).elim
  · exact Nat.le_of_eq (stackZero e m a)
  · exact lengthBound e he

private theorem expectedRun (e : Env) (m : Lantern.Reference.Memory) (a : Args) (ha : admitted e m a)
    (r : Replay e m a) {f : Final} {run : Lantern.Contract.Run} (hx : Exec e f run) :
    f = r.final ∧ run = project e r.final.cpu (footprint e m a) := by
  obtain ⟨es, hw, he⟩ := hx
  rw [ha.1.execRun] at hw
  obtain ⟨hs, hc, ht⟩ := GenericSailWalk.unique hw r.walk
  have hfinal : f = r.final := by
    calc
      f = ⟨f.sail, f.cpu⟩ := by cases f; rfl
      _ = ⟨r.final.sail, r.final.cpu⟩ := by rw [hs, hc]
      _ = r.final := by cases r.final; rfl
  exact ⟨hfinal, by rw [he, hfinal, ht]⟩

theorem equal : (spec).Equal .riscv64 stepBound (machine) := by
  intro e m a he ha
  obtain ⟨r⟩ := replay e m a ha he
  let es := footprint e m a
  have hw : e.execRun e.sail e.cpu r.final.sail r.final.cpu es := by
    rw [ha.1.execRun]
    exact r.walk
  refine ⟨⟨r.final, project e r.final.cpu es, ⟨es, hw, rfl⟩⟩, ?_⟩
  intro f run hx
  obtain ⟨hf, hrun⟩ := expectedRun e m a ha r hx
  exact ⟨hrun.symm ▸ projectedGuarantees e m a he r, hf.symm ▸ r.returnAbi⟩

theorem publicTrace : (spec).PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have pathEq := samePath a he₁ hmem hb hp
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    rw [pathEq]
    simp only [dataBytes,stack,image,hb,ht,hk,hp]
  refine ⟨hd false,hd true,?_,?_,?_⟩
  · exact (callFree e₁ m₁ a).trans (callFree e₂ m₂ a).symm
  · rfl
  · exact congrArg List.length pathEq

def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.BoostApplies.ControlTrace (machine) controlExecution

theorem controlTrace : ControlTrace := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ pcs₁ pcs₂ he₁ he₂ ha₁ ha₂ hpub hmem hex₁ hex₂
  obtain ⟨es₁, hw₁, rfl⟩ := hex₁
  obtain ⟨es₂, hw₂, rfl⟩ := hex₂
  obtain ⟨r₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨r₂⟩ := replay e₂ m₂ a ha₂ he₂
  rw [ha₁.1.execRun] at hw₁
  rw [ha₂.1.execRun] at hw₂
  have h₁ := (GenericSailWalk.unique hw₁ r₁.walk).2.2
  have h₂ := (GenericSailWalk.unique hw₂ r₂.walk).2.2
  change Env at e₁ e₂
  rw [h₁, h₂]
  obtain ⟨hb, _, _, _, _, _, hp, _⟩ := hpub
  rw [samePath a he₁ hmem hb hp]

end Lantern.Proofs.RISCV64.BoostApplies
