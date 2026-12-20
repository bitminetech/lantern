import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.CommitteeFind.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.CommitteeFind

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.CommitteeFind
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 700000

set_option linter.unusedSimpArgs false



private structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, x = ⟨true, addr a.out, 8⟩ ∨ (∃ d, d+8 ≤ a.count*a.stride ∧ x = ⟨false,addr (a.table+d),8⟩) ∨
      ∃ d, d+8 ≤ 128 ∧ x = ⟨false,addr (a.query+d),8⟩) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,xs,none⟩ :: l) (fuel+1) := by
  refine ⟨?_,?_,?_,Nat.succ_le_succ h.steps⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact h.sp x hx
  · exact h.silent
  · intro x hx
    rw [List.flatMap_cons,List.mem_append] at hx
    exact hx.elim (ok x) (h.accesses x)

private theorem Safe.skip {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) : Safe e a (quiet e i :: l) (fuel+1) :=
  h.add i [] (by simp)


private theorem Safe.query {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ 128) :
    Safe e a (readLog e i (a.query+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inr ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem Safe.row {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i d : Nat) (ok : d+8 ≤ a.count*a.stride) :
    Safe e a (readLog e i (a.table+d) :: l) (fuel+1) :=
  h.add i _ (fun _ hx => Or.inr (Or.inl ⟨d,ok,List.mem_singleton.mp hx⟩))

private theorem safeFinish (e : Env) (a : Args) (i : Nat) :
    Safe e a (finishLog e a i) 3 := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have tail := (nil.skip (i+6)).skip (i+4)
  exact tail.add i [⟨true,addr a.out,8⟩] (by simp)

private theorem safe (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (d k : Nat) (fit : d+k ≤ a.count) :
    Safe e a (scan e m a d k) (62*k+6) := by
  induction k generalizing d with
  | zero =>
    rw [scan]
    exact (((safeFinish e a 16).skip 12).skip 8).query 4 16 (by decide)
  | succ k ih =>
    have tail := ih (d+1) (by omega)
    have extend {l : List Event} {fuel : Nat} (h : Safe e a l fuel) :=
      (((((((((((((((((((((((((((((((((((((((((((((((((((((((((h.skip 244).skip 240).skip 236).query 232 112 (by decide)).row 228 (d*a.stride+112)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 224).skip 220).query 216 104 (by decide)).row 212 (d*a.stride+104)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 208).skip 204).query 200 96 (by decide)).row 196 (d*a.stride+96)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 192).skip 188).query 184 88 (by decide)).row 180 (d*a.stride+88)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 176).skip 172).query 168 80 (by decide)).row 164 (d*a.stride+80)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 160).skip 156).query 152 72 (by decide)).row 148 (d*a.stride+72)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 144).skip 140).query 136 64 (by decide)).row 132 (d*a.stride+64)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 128).skip 124).query 120 56 (by decide)).row 116 (d*a.stride+56)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 112).skip 108).query 104 48 (by decide)).row 100 (d*a.stride+48)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 96).skip 92).query 88 40 (by decide)).row 84 (d*a.stride+40)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 80).skip 76).query 72 32 (by decide)).row 68 (d*a.stride+32)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 64).skip 60).query 56 24 (by decide)).row 52 (d*a.stride+24)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 48).skip 44).query 40 8 (by decide)).row 36 (d*a.stride+8)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 32).query 28 0 (by decide)).row 24 (d*a.stride+0)
        (by have := fitAt he (by omega : d < a.count); omega)).skip 8).query 4 16 (by decide)
    rw [scan]
    split
    · rw [show atIndex a d+8 = a.table + (d*a.stride+8) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (d*a.stride+24) from Nat.add_assoc ..,
          show atIndex a d+32 = a.table + (d*a.stride+32) from Nat.add_assoc ..,
          show atIndex a d+40 = a.table + (d*a.stride+40) from Nat.add_assoc ..,
          show atIndex a d+48 = a.table + (d*a.stride+48) from Nat.add_assoc ..,
          show atIndex a d+56 = a.table + (d*a.stride+56) from Nat.add_assoc ..,
          show atIndex a d+64 = a.table + (d*a.stride+64) from Nat.add_assoc ..,
          show atIndex a d+72 = a.table + (d*a.stride+72) from Nat.add_assoc ..,
          show atIndex a d+80 = a.table + (d*a.stride+80) from Nat.add_assoc ..,
          show atIndex a d+88 = a.table + (d*a.stride+88) from Nat.add_assoc ..,
          show atIndex a d+96 = a.table + (d*a.stride+96) from Nat.add_assoc ..,
          show atIndex a d+104 = a.table + (d*a.stride+104) from Nat.add_assoc ..,
          show atIndex a d+112 = a.table + (d*a.stride+112) from Nat.add_assoc ..]
      have done := extend (safeFinish e a 248)
      exact ⟨done.sp,done.silent,done.accesses,Nat.le_trans done.steps (by omega)⟩
    · rw [show atIndex a d+8 = a.table + (d*a.stride+8) from Nat.add_assoc ..,
          show atIndex a d+24 = a.table + (d*a.stride+24) from Nat.add_assoc ..,
          show atIndex a d+32 = a.table + (d*a.stride+32) from Nat.add_assoc ..,
          show atIndex a d+40 = a.table + (d*a.stride+40) from Nat.add_assoc ..,
          show atIndex a d+48 = a.table + (d*a.stride+48) from Nat.add_assoc ..,
          show atIndex a d+56 = a.table + (d*a.stride+56) from Nat.add_assoc ..,
          show atIndex a d+64 = a.table + (d*a.stride+64) from Nat.add_assoc ..,
          show atIndex a d+72 = a.table + (d*a.stride+72) from Nat.add_assoc ..,
          show atIndex a d+80 = a.table + (d*a.stride+80) from Nat.add_assoc ..,
          show atIndex a d+88 = a.table + (d*a.stride+88) from Nat.add_assoc ..,
          show atIndex a d+96 = a.table + (d*a.stride+96) from Nat.add_assoc ..,
          show atIndex a d+104 = a.table + (d*a.stride+104) from Nat.add_assoc ..,
          show atIndex a d+112 = a.table + (d*a.stride+112) from Nat.add_assoc ..]
      rw [show 62*(k+1)+6 = 62*k+6+62 by omega]
      exact extend ((((tail.skip 268).skip 264).skip 260).query 256 120 (by decide))

private theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) :=
  (safe e m a he 0 a.count (by omega)).skip 0

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with rfl | ⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩
  · exact addr_within_sub he.outFits (by decide : 0 + 8 ≤ 8) (List.mem_range.mp hj)
  · exact Or.inl (addr_within_sub he.tableFit hd (List.mem_range.mp hj))
  · exact Or.inr (addr_within_sub he.queryFit hd (List.mem_range.mp hj))

theorem sameFootprintAt {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (base : e₁.base = e₂.base) (sp : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (agree : ∀ i, i < a.count → (hit m₁ a i ↔ hit m₂ a i)) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by
  have aux (k d : Nat) (fit : d+k ≤ a.count) :
      scan e₁ m₁ a d k = scan e₂ m₂ a d k := by
    induction k generalizing d with
    | zero => simp only [scan,readLog,quiet,finishLog,pcAt,base,sp]
    | succ k ih =>
      have same := ih (d+1) (by omega)
      have eq := agree d (by omega)
      simp only [scan,readLog,quiet,finishLog,pcAt,base,sp,eq,same]
  have all := aux a.count 0 (by omega)
  simp only [footprint,all,quiet,pcAt,base,sp]

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have agree (i : Nat) (lt : i < a.count) : hit m₁ a i ↔ hit m₂ a i := by
    have fields (p n d : Nat) (ok : d+8 ≤ n) (fit : Fits p n)
        (region : ∀ q, Within p n q → contract.readable m₁ a q) :
        u64At m₁ (p+d) = u64At m₂ (p+d) := by
      apply GetMaxPayloadGasLimit.u64At_congr
      intro j hj
      apply hm _ _ (fun h => h)
      rw [show addr (p+d+j) = addr (p+d) + addr j from BitVec.ofNat_add ..]
      exact region _ (addr_within_sub fit ok hj)
    have col (d : Nat) (ok : d+8 ≤ 120) :
        u64At m₁ (atIndex a i+d) = u64At m₂ (atIndex a i+d) := by
      unfold atIndex
      rw [Nat.add_assoc]
      exact fields a.table _ (i*a.stride+d) (by have := fitAt he lt;omega) he.tableFit (fun _ h => Or.inl h)
    have key (d : Nat) (ok : d+8 ≤ 128) := fields a.query _ d ok he.queryFit (fun _ h => Or.inr h)
    unfold hit
    rw [col 8 (by decide),
        col 24 (by decide),
        col 32 (by decide),
        col 40 (by decide),
        col 48 (by decide),
        col 56 (by decide),
        col 64 (by decide),
        col 72 (by decide),
        col 80 (by decide),
        col 88 (by decide),
        col 96 (by decide),
        col 104 (by decide),
        col 112 (by decide),
        key 8 (by decide),
        key 24 (by decide),
        key 32 (by decide),
        key 40 (by decide),
        key 48 (by decide),
        key 56 (by decide),
        key 64 (by decide),
        key 72 (by decide),
        key 80 (by decide),
        key 88 (by decide),
        key 96 (by decide),
        key 104 (by decide),
        key 112 (by decide)]
    have r0 := col 0 (by decide)
    have k0 := key 0 (by decide)
    simp only [Nat.add_zero] at r0 k0
    rw [r0,k0]
  exact sameFootprintAt hp.1 hp.2.2.2.2.2.2.1 agree

private theorem stackZero (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) : stackUse e (footprint e m a) = 0 := by
  have allSp := (safety e m a he).sp
  have fold (l : List Event) (h : ∀ ev ∈ l, ev.sp = e.cpu.reg 2) :
      (l.map fun ev => (e.cpu.reg 2 - ev.sp).toNat).foldl max 0 = 0 := by
    induction l with
    | nil => rfl
    | cons ev rest ih =>
      simp only [List.map_cons, List.foldl_cons, h ev (List.mem_cons_self ..), BitVec.sub_self]
      change (rest.map _).foldl max 0 = _
      exact ih (fun ev hm => h ev (List.mem_cons_of_mem _ hm))
  exact fold _ allSp

attribute [local irreducible] footprint

private theorem projectedGuarantees (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (he : Entry m a) (r : Replay e m a) :
    spec.Guarantees .riscv64 stepBound (stack e) m a (project e r.final.cpu (footprint e m a)) := by
  refine ⟨r.written,
    fun q hq => Or.inl (access he (safety e m a he) true q hq),
    fun q hq => Or.inl (access he (safety e m a he) false q hq), fun q hq _ _ => r.frame q hq,
    fun _ _ h => h.elim, fun _ => rfl, ?_, Nat.le_of_eq (stackZero e m a he), (safety e m a he).steps, rfl⟩
  intro c hc
  change c ∈ calls e (footprint e m a) at hc
  rw [(safety e m a he).silent] at hc
  exact (List.not_mem_nil hc).elim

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

theorem equal : spec.Equal .riscv64 stepBound (machine) := by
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

theorem publicTrace : contract.PublicTrace (machine) := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ he₁ he₂ ha₁ ha₂ hpub hmem ex₁ ex₂
  obtain ⟨rep₁⟩ := replay e₁ m₁ a ha₁ he₁
  obtain ⟨rep₂⟩ := replay e₂ m₂ a ha₂ he₂
  obtain ⟨_, hr₁⟩ := expectedRun e₁ m₁ a ha₁ rep₁ ex₁
  obtain ⟨_, hr₂⟩ := expectedRun e₂ m₂ a ha₂ rep₂ ex₂
  rw [hr₁, hr₂]
  change Env at e₁ e₂
  have same := sameLog he₁ hpub hmem
  obtain ⟨hb, ht, _, hk, _, _, hp, _⟩ := hpub
  have hd (w : Bool) : dataBytes e₁ w (footprint e₁ m₁ a) = dataBytes e₂ w (footprint e₂ m₂ a) := by
    simp only [dataBytes,same,stack,image,hb,ht,hk,hp]
  exact ⟨hd false,hd true,(safety e₁ m₁ a he₁).silent.trans (safety e₂ m₂ a he₂).silent.symm,
    rfl,congrArg List.length same⟩


def controlExecution (e : Env) (f : Final)
    (pcs : List Lantern.Reference.Address) : Prop :=
  ∃ trace : List (Event), e.execRun e.sail e.cpu f.sail f.cpu trace ∧ pcs = trace.map Event.pc

/-- The two genuine, return-delimited traces retire the same instruction addresses. -/
abbrev ControlTrace := Lantern.Reference.CommitteeFind.ControlTrace machine controlExecution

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
  exact congrArg (List.map Event.pc) (sameLog he₁ hpub hmem)

private theorem rangePairwise (a n : Nat) :
    (List.range' a n).Pairwise (fun x y => (x == y) = false) := by
  induction n generalizing a with
  | zero => exact .nil
  | succ n ih =>
    refine .cons (fun y hy => ?_) (ih (a + 1))
    rw [List.mem_range'] at hy
    simp [show a ≠ y by omega]

private def base : Addr := 0x8018f2b0
private def wArgs : Args := ⟨.mainnet, 0x8018f340, 0x8018f400, 0x8018f500, 0, 0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f2b0 ≤ p.toNat ∧ p.toNat < 0x8018f2b0 + 272 then linkedByte (p.toNat - 0x8018f2b0)
  else if p.toNat = 0x8018f400 then 1 else 0
private def wAddresses : List Nat := List.range' 0x8018f2b0 (0x8018f580 - 0x8018f2b0)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f2b0 ≤ p.toNat ∧ p.toNat + n ≤ 0x8018f580)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x8018f590 else if i = 2 then 0x8018f580
    else if i = 10 then addr wArgs.table else if i = 11 then addr wArgs.query
    else if i = 12 then addr wArgs.out else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 272
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 272 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 272 q) : wPerm q 1 = true := by
  change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 272 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, contract.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f2b0 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f2b0, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 272, (wMemory) (base + addr i) = linkedByte i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f2b0 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f2b0 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f2b0 + i < 0x8018f2b0 + 272 by omega]
  refine ⟨(wEnv), (wMemory), wArgs, ?_, ?_⟩
  · change Entry (wMemory) wArgs
    constructor
    all_goals first | (unfold Fits; decide) | (unfold Apart; decide) | (decide +kernel)
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q hq => ?_, rfl⟩,
      { board := scalarStateInit_board _ _ _
        view := ⟨scalarStateInit_regsAgree (wCpu) _, hram⟩
        placed := ⟨by decide, by decide, hcode, wImage⟩
        imageRead := wImage
        memory := fun _ => rfl
        pc := rfl
        argCount := by decide
        argRegs := ?_
        argFit := by decide
        spAligned := by decide
        stackBound := rfl
        stackRAM := by decide
        raEven := by decide
        stackApart := ?_
        dataApart := ?_
        stackPerm := ?_
        readPerm := ?_
        writePerm := ?_ }, by decide, by decide, by decide⟩
    · have h : 0x8018f2b0 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x8018f580 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 | 2 => rfl
      | _ + 3 => change _ < 3 at hi; omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq h
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      change 0x8018f2b0 ≤ q.toNat ∧ q.toNat < 0x8018f2b0 + 272 at h
      omega
    · intro q hq
      change 0x8018f580 - 0 ≤ q.toNat ∧ q.toNat < 0x8018f580 at hq
      omega
    · intro q hq
      change (0x8018f340 ≤ q.toNat ∧ q.toNat < 0x8018f340 + 0) ∨
        (0x8018f400 ≤ q.toNat ∧ q.toNat < 0x8018f400 + 128) at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change 0x8018f500 ≤ q.toNat ∧ q.toNat < 0x8018f500 + 8 at hq
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.CommitteeFind

namespace Lantern.RISCV64.CommitteeFind

abbrev machine := Lantern.Proofs.RISCV64.CommitteeFind.machine
abbrev stepBound := Lantern.Proofs.RISCV64.CommitteeFind.stepBound
abbrev controlExecution := Lantern.Proofs.RISCV64.CommitteeFind.controlExecution

export Lantern.Proofs.RISCV64.CommitteeFind (equal controlTrace publicTrace nonVacuity)

end Lantern.RISCV64.CommitteeFind
