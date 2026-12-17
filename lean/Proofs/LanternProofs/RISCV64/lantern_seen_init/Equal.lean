import LanternReference.GetMaxPayloadGasLimit
import LanternProofs.RISCV64.lantern_seen_init.Replay

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_seen_init

open Lantern.Proofs.SeenSize (loopCount)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenInit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

set_option linter.unusedSimpArgs false

structure Safe (e : Env) (a : Args) (l : List Event) (fuel : Nat) : Prop where
  sp : ∀ ev ∈ l, ev.sp = e.cpu.reg 2
  silent : calls e l = []
  accesses : ∀ x ∈ l.flatMap Event.accesses,
    (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)
  steps : l.length ≤ fuel

private theorem Safe.add {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (xs : List DataAccess)
    (ok : ∀ x ∈ xs, (∃ p n, (∀ j, j < n → Writable a (addr p+addr j)) ∧ x = ⟨true,addr p,n⟩) ∨
      (∃ p n, (∀ j, j < n → Readable a (addr p+addr j)) ∧ x = ⟨false,addr p,n⟩)) :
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
private theorem addrIn {x n i : Nat} (fit : Fits x n) (h : i < n) :
    Within x n (addr (x + i)) := by
  unfold Fits at fit
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega
private theorem Safe.io {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (i : Nat) (w : Bool) (p n : Nat)
    (perm : ∀ j, j < n → if w then Writable a (addr p + addr j) else Readable a (addr p + addr j)) :
    Safe e a (⟨pcAt e i,e.cpu.reg 2,[⟨w,addr p,n⟩],none⟩ :: l) (fuel+1) := by
  apply h.add
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  cases w
  · exact .inr ⟨p,n,perm,rfl⟩
  · exact .inl ⟨p,n,perm,rfl⟩
private theorem Safe.raise {e : Env} {a : Args} {l : List Event} {u v : Nat}
    (h : Safe e a l u) (le : u ≤ v) : Safe e a l v :=
  ⟨h.sp,h.silent,h.accesses,Nat.le_trans h.steps le⟩


private theorem Safe.choose {e : Env} {a : Args} {l : List Event} {fuel : Nat}
    (h : Safe e a l fuel) (bad : Safe e a (failure e) 2) (cond : Prop) [Decidable cond]
    (le : 2 ≤ fuel) : Safe e a (if cond then failure e else l) fuel := by
  split
  · exact bad.raise le
  · exact h

set_option maxHeartbeats 8000000 in
theorem safety (e : Env) (m : Lantern.Reference.Memory) (a : Args) (he : Entry m a) :
    Safe e a (footprint e m a) (stepBound m a) := by
  have nil : Safe e a [] 0 := ⟨by simp,rfl,by simp,by simp⟩
  have bad : Safe e a (failure e) 2 := (nil.skip 272).skip 268
  have hb := he.bounds
  have rd (p : Nat) (hp : a.room ≤ p ∧ p+8 ≤ a.room+40 ∨ p = a.seen) :
      ∀ j, j < 8 → if false then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
    intro j hj;change Readable a _;rw [← BitVec.ofNat_add]
    unfold Readable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  have out : Safe e a (path144 e a) (23+4*(words a+tail a)) := by
    unfold path144
    split
    · exact ((bad.skip 148).io 144 false a.seen 8 (rd _ (by omega))).raise (by omega)
    rename_i fit
    have hz := sizes (Nat.not_lt.mp fit)
    have wr (p n : Nat) (hp : a.seen ≤ p ∧ p+n ≤ a.seen+a.extent) :
        ∀ j, j < n → if true then Writable a (addr p + addr j) else Readable a (addr p + addr j) := by
      intro j hj;change Writable a _;rw [← BitVec.ofNat_add]
      unfold Writable Within;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
    have last (n i : Nat) (len : i+n = bytes a) : Safe e a (suffix e a i n) (2+4*n) := by
      induction n generalizing i with
      | zero => exact (nil.skip 264).skip 260
      | succ n ih =>
        have t := ih (i+1) (by omega)
        exact ((((t.skip 256).skip 252).skip 248).io 244 true (base a+ i) 1
          (wr _ _ (by unfold base;omega))).raise (by omega)
    have full (n i : Nat) (len : i+8*n+tail a = bytes a) :
        Safe e a (wipe e a i n) (3+4*(n+tail a)) := by
      induction n generalizing i with
      | zero => exact ((last (tail a) i (by omega)).skip 240).raise (by omega)
      | succ n ih =>
        have t := ih (i+8) (by omega)
        exact ((((t.skip 236).skip 232).skip 228).io 224 true (base a+ i) 8
          (wr _ _ (by unfold base;omega))).raise (by omega)
    have t224 := full (words a) 0 (by omega)
    have t220 := t224.skip 220
    have t216 := t220.skip 216
    have t212 := t216.skip 212
    have t208 := t212.skip 208
    have t204 := t208.io 204 true (a.seen+104) 8 (wr _ _ (by omega))
    have t200 := t204.io 200 true (a.seen+96) 8 (wr _ _ (by omega))
    have t196 := t200.io 196 true (a.seen+88) 8 (wr _ _ (by omega))
    have t192 := t196.io 192 true (a.seen+80) 8 (wr _ _ (by omega))
    have t188 := t192.io 188 true (a.seen+72) 8 (wr _ _ (by omega))
    have t184 := t188.io 184 true (a.seen+64) 8 (wr _ _ (by omega))
    have t180 := t184.io 180 true (a.seen+56) 8 (wr _ _ (by omega))
    have t176 := t180.io 176 true (a.seen+48) 8 (wr _ _ (by omega))
    have t172 := t176.io 172 true (a.seen+40) 8 (wr _ _ (by omega))
    have t168 := t172.io 168 true (a.seen+32) 8 (wr _ _ (by omega))
    have t164 := t168.io 164 true (a.seen+24) 8 (wr _ _ (by omega))
    have t160 := t164.io 160 true (a.seen+16) 8 (wr _ _ (by omega))
    have t156 := t160.io 156 true (a.seen+8) 8 (wr _ _ (by omega))
    have t152 := t156.skip 152
    have t148 := t152.skip 148
    have t144 := t148.io 144 false (a.seen) 8 (rd _ (by omega))
    exact t144.raise (by omega)
  have t140 := (out.choose bad (2^64 ≤ need a) (by omega)).skip 140
  have t136 := t140.skip 136
  have t132 := t136.io 132 false (a.room+24) 8 (rd _ (by omega))
  have t128 := (t132.choose bad (2^64 ≤ headersAt a) (by omega)).skip 128
  have t124 := t128.skip 124
  have t120 := t124.skip 120
  have t116 := (t120.choose bad (2^64 ≤ a.roots*128) (by omega)).skip 116
  have t112 := t116.skip 112
  have t108 := t112.io 108 false (a.room+32) 8 (rd _ (by omega))
  have t104 := (t108.choose bad (2^64 ≤ rootsAt a) (by omega)).skip 104
  have t100 := t104.skip 100
  have t96 := t100.skip 96
  have t92 := (t96.choose bad (2^64 ≤ a.blocks*48) (by omega)).skip 92
  have t88 := t92.skip 88
  have t84 := t88.skip 84
  have t80 := t84.io 80 false (a.room+16) 8 (rd _ (by omega))
  have t76 := (t80.choose bad (2^64 ≤ blocksAt a) (by omega)).skip 76
  have t72 := t76.skip 72
  have t68 := t72.skip 68
  have t64 := (t68.choose bad (2^64 ≤ a.bits*320) (by omega)).skip 64
  have t60 := t64.skip 60
  have t56 := t60.skip 56
  have t52 := t56.io 52 false (a.room+8) 8 (rd _ (by omega))
  have t48 := t52.skip 48
  have t44 := t48.skip 44
  have t40 := t44.skip 40
  have t36 := t40.skip 36
  have t32 := t36.skip 32
  have scans (n : Nat) : Safe e a (scan e (path32 e a) n)
      (52+3*n+4*(words a+tail a)) := by
    induction n with
    | zero => exact (t32.skip 20).raise (by omega)
    | succ n ih => exact (((ih.skip 28).skip 24).skip 20).raise (by omega)
  have top := scans (loopCount a.keys)
  have t16 := top.skip 16
  have t12 := t16.skip 12
  have t8 := (t12.choose bad (2^31 ≤ a.keys) (by omega)).skip 8
  have t4 := t8.skip 4
  have t0 := t4.io 0 false (a.room) 8 (rd _ (by omega))
  exact t0.raise (by unfold stepBound;omega)

private theorem access {e : Env} {m : Lantern.Reference.Memory} {a : Args} (_he : Entry m a)
    {l : List Event} (hs : Safe e a l (stepBound m a))
    (w : Bool) (q : Lantern.Reference.Address) (h : q ∈ dataBytes e w l) :
    if w then contract.writable m a q else contract.readable m a q := by
  obtain ⟨x,hx,hq⟩ := List.mem_flatMap.mp (List.mem_filter.mp h).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  rcases hs.accesses _ hx with ⟨d,n,hd,rfl⟩ | ⟨d,n,hd,rfl⟩
  · exact hd _ (List.mem_range.mp hj)
  · exact hd _ (List.mem_range.mp hj)

private theorem sameLog {e₁ e₂ : Env} {m₁ m₂ : Lantern.Reference.Memory} {a : Args}
    (_he : Entry m₁ a) (hp : SamePublic e₁ e₂)
    (_hm : ∀ p, contract.readable m₁ a p → ¬contract.secret m₁ a p → m₁ p = m₂ p) :
    footprint e₁ m₁ a = footprint e₂ m₂ a := by

  have last (i n : Nat) : suffix e₁ a i n = suffix e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [suffix,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [suffix,suffix,ih]
      simp only [quiet,byteLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have same (i n : Nat) : wipe e₁ a i n = wipe e₂ a i n := by
    induction n generalizing i with
    | zero => simp only [wipe,last,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [wipe,wipe,ih]
      simp only [quiet,writeLog,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  have loop (l : List Event) (n : Nat) : scan e₁ l n = scan e₂ l n := by
    induction n with
    | zero => simp only [scan,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
    | succ n ih =>
      rw [scan,scan,ih]
      simp only [quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]
  simp only [footprint,path32,path80,path108,path132,path144,failure,success,loop,same,readLog,writeLog,quiet,pcAt,hp.1,hp.2.2.2.2.2.2.1]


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
abbrev ControlTrace := Lantern.Reference.SeenInit.ControlTrace machine controlExecution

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

private def base : Addr := 0x8018f280
private def wArgs : Args := ⟨.minimal,0x80190000,0x80198800,121,0,0,0,0,0⟩
private def wMemory : Memory := fun p =>
  if 0x8018f280 ≤ p.toNat ∧ p.toNat < 0x8018f280 + 276 then linkedByte .minimal (p.toNat - 0x8018f280)
  else if p = 0x80198800 then 121 else 0
private def wAddresses : List Nat := List.range' 0x8018f280 (0x80198a00 - 0x8018f280)
private def wPerm (p : Addr) (n : Nat) : Bool :=
  decide (0x8018f280 ≤ p.toNat ∧ p.toNat + n ≤ 0x80198a00)
private def wCpu : CPU := {
  pc := base
  regs := fun i => if i = 1 then 0x80198a10 else if i = 2 then 0x80198a00
    else if i = 10 then addr wArgs.room else if i = 11 then addr wArgs.seen else 0
  mem := (wMemory)
}
private def wRam := Std.ExtHashMap.ofList (wAddresses.map fun q => (q, (wMemory) (addr q)))
private def wSail : SailMachine := scalarStateInit base (wCpu).regs (wRam)
private def wEnv : Env := {
  sail := (wSail)
  cpu := (wCpu)
  base := base
  textBytes := 276
  entryOffset := 0
  bound := 0
  calleeName := fun _ => ""
  view := StateAgrees wPerm (wSail) (wCpu)
  board := ScalarBoard (wSail)
  placed := Placed .minimal wPerm base (wMemory)
  imageRead := ∀ q, Within base.toNat 276 q → wPerm q 1 = true
  canRead := wPerm
  canWrite := wPerm
  execRun := SailWalk wPerm
}

private theorem wImage (q : Addr) (hq : Within base.toNat 276 q) : wPerm q 1 = true := by
  change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 276 at hq
  exact decide_eq_true (by omega)

theorem nonVacuity : ∃ e m a, spec.entry m a ∧ (machine).admissible e m a := by
  have hram : RAMAgrees wPerm (wMemory) (wSail) := by
    intro p hp
    have hrange : 0x8018f280 ≤ p.toNat ∧ p.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hp
    have hmemIn : p.toNat ∈ wAddresses := List.mem_range'.mpr ⟨p.toNat - 0x8018f280, by omega, by omega⟩
    have hkv : (p.toNat, (wMemory) p) ∈ wAddresses.map (fun q => (q, (wMemory) (addr q))) :=
      List.mem_map.mpr ⟨p.toNat, hmemIn, by simp [addr]⟩
    have hpair : (wAddresses.map (fun q => (q, (wMemory) (addr q)))).Pairwise
        (fun x y => (x.1 == y.1) = false) := by
      rw [List.pairwise_map]
      exact rangePairwise _ _
    change (wRam)[p.toNat]? = some ((wMemory) p)
    exact Std.ExtHashMap.getElem?_ofList_of_mem (beq_self_eq_true p.toNat) hpair hkv
  have hcode : ∀ i < 276, (wMemory) (base + addr i) = linkedByte .minimal i := by
    intro i hi
    have hpc : (base + addr i).toNat = 0x8018f280 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show base.toNat = 0x8018f280 from rfl,
        Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    simp [wMemory, hpc, show 0x8018f280 + i < 0x8018f280 + 276 by omega]
  have ent : Entry wMemory wArgs := by
    constructor
    all_goals first
      | (unfold Fits; decide)
      | (unfold Apart; decide)
      | (intro i hi;change i < 0 at hi;omega)
      | (decide +kernel)
  refine ⟨(wEnv), (wMemory), wArgs, ent, ?_⟩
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
        writePerm := ?_ }, by decide, by decide⟩
    · have h : 0x8018f280 ≤ q.toNat ∧ q.toNat + 1 ≤ 0x80198a00 := decide_eq_true_eq.mp hq
      exact ⟨by omega, by omega⟩
    · intro i hi
      match i with
      | 0 | 1 => rfl
      | _ + 2 => change _ < 2 at hi; omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq h
      change Writable wArgs q at hq
      have hw : Within 0x80198800 121 q := hq
      unfold Within at hw
      change 0x8018f280 ≤ q.toNat ∧ q.toNat < 0x8018f280 + 276 at h
      omega
    · intro q hq
      change 0x80198a00 - 0 ≤ q.toNat ∧ q.toNat < 0x80198a00 at hq
      omega
    · intro q hq
      change Within 0x80190000 40 q ∨ Within 0x80198800 8 q at hq
      unfold Within at hq
      exact decide_eq_true (by omega)
    · intro q hq
      change Writable wArgs q at hq
      have hw : Within 0x80198800 121 q := hq
      unfold Within at hw
      have h : wPerm q 1 = true := decide_eq_true (by omega)
      exact ⟨h, h⟩

end Lantern.Proofs.RISCV64.lantern_seen_init

namespace Lantern.RISCV64.lantern_seen_init

abbrev machine := Lantern.Proofs.RISCV64.lantern_seen_init.machine
abbrev stepBound := Lantern.Proofs.RISCV64.lantern_seen_init.stepBound

theorem equal : Lantern.Reference.SeenInit.spec.Equal .riscv64 stepBound machine :=
  Lantern.Proofs.RISCV64.lantern_seen_init.equal

theorem publicTrace : Lantern.Reference.SeenInit.spec.PublicTrace machine :=
  Lantern.Proofs.RISCV64.lantern_seen_init.publicTrace

theorem nonVacuity : ∃ e m a, Lantern.Reference.SeenInit.spec.entry m a ∧ machine.admissible e m a :=
  Lantern.Proofs.RISCV64.lantern_seen_init.nonVacuity

theorem controlTrace : Lantern.Proofs.RISCV64.lantern_seen_init.ControlTrace :=
  Lantern.Proofs.RISCV64.lantern_seen_init.controlTrace

end Lantern.RISCV64.lantern_seen_init
