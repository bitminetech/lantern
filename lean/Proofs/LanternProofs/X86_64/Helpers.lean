import LanternProofs.X86_64.Contract

/-!
Reusable x86-64 (`x86-64-v1`) proof helpers for `LanternProofs`:
- Image loading and instruction fetch (`bytesLoaded`, `fetchAt`, `fetchAt_of_loaded`)
- 64-bit register/value lemmas (`trunc_q`, `uval_q`, `getReg_q`, `setReg_q_same`, `setReg_q_ne`)
- Deterministic trace closing (`closes_unique_d`, `closes_unique`, `closes_append_ret`)
- Trace projection helpers (`observe_append`, `observe_mem_snd`, `run_foldl_eq`,
  `dataBytes_append`, `dataBytes_eq_nil_of_no_access`, `calls_append`,
  `calls_eq_nil_of_no_call`, `stackUse_eq_of_const`, `stackUse_le_of_all`,
  `ret_accesses_filtered`)
-/
namespace Lantern.Proofs.X86_64.Helpers

open X86
open Lantern.Models.X86_64
open Lantern.Proofs.X86_64.Contract

/-! ### Code Loading & Instruction Fetch -/

def bytesLoaded (bytes : ByteArray) (base : Val) (mem : Mem) : Prop :=
  base.toNat + bytes.size ≤ 2 ^ 64 ∧
  ∀ k : Fin bytes.size,
    canonical (base + BitVec.ofNat 64 k.val) = true ∧
    mem.read (base + BitVec.ofNat 64 k.val) = BitVec.ofNat 8 bytes[k.val].toNat

def fetchAt (bytes : ByteArray) (instrAt : Nat → Option Instr) (base : Val) (s : Cpu) :
    Option Instr :=
  let off := (s.rip - base).toNat
  match instrAt off with
  | some i =>
    if off + i.len ≤ bytes.size ∧
      (List.range i.len).all (fun k =>
        s.mem.read (s.rip + BitVec.ofNat 64 k) ==
          BitVec.ofNat 8 (bytes[off + k]!).toNat)
    then some i else none
  | none => none

theorem bytesLoaded_canonical_at {bytes : ByteArray} {base : Val} {mem : Mem}
    (hload : bytesLoaded bytes base mem) (k : Nat) (hk : k < bytes.size) :
    canonical (base + BitVec.ofNat 64 k) = true :=
  (hload.2 ⟨k, hk⟩).1

theorem fetchAt_of_loaded (bytes : ByteArray) (instrAt : Nat → Option Instr)
    (base : Val) (s : Cpu) (off : Nat) (i : Instr)
    (hload : bytesLoaded bytes base s.mem)
    (hrip : s.rip = base + BitVec.ofNat 64 off)
    (hinstr : instrAt off = some i)
    (hfit : off + i.len ≤ bytes.size)
    (hoff_lt : off < 2 ^ 64 := by omega) :
    fetchAt bytes instrAt base s = some i := by
  obtain ⟨hbound, hbytes⟩ := hload
  have hdelta : (s.rip - base).toNat = off := by
    rw [hrip, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hoff_lt]
  have hall : (List.range i.len).all (fun k =>
      s.mem.read (s.rip + BitVec.ofNat 64 k) ==
        BitVec.ofNat 8 (bytes[off + k]!).toNat) = true := by
    rw [List.all_eq_true]
    intro k hk
    have hklt : k < i.len := List.mem_range.mp hk
    have hidx : off + k < bytes.size := by omega
    have hadd : s.rip + BitVec.ofNat 64 k = base + BitVec.ofNat 64 (off + k) := by
      rw [hrip, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hadd, (hbytes ⟨off + k, hidx⟩).2, getElem!_pos bytes (off + k) hidx]
    simp
  unfold fetchAt
  dsimp only
  rw [hdelta, hinstr]
  dsimp only
  simp only [hfit, hall, and_self, ↓reduceIte]

/-! ### Value & Register Helpers -/

theorem trunc_q (x : Val) : Value.trunc .q x = x := by
  unfold Value.trunc Size.mask
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 64 - 1) = x.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]

theorem uval_q (x : Val) : Value.uval .q x = x.toNat := by
  unfold Value.uval
  rw [trunc_q]

theorem getReg_q (s : Cpu) (r : GPR) :
    s.getReg .q r = s.regs.get r := by
  simp [Cpu.getReg]

theorem setReg_q_same (s : Cpu) (r : GPR) (v : Val) :
    (s.setReg .q r v).regs.get r = v := by
  cases r <;> rfl

theorem setReg_q_ne (s : Cpu) (r r' : GPR) (v : Val) (hne : r' ≠ r) :
    (s.setReg .q r v).regs.get r' = s.regs.get r' := by
  simp [Cpu.setReg]; exact Regs.get_set_ne s.regs r r' v hne.symm

/-! ### Trace, Closing, Data Access & Stack Helpers -/

theorem closes_unique_d {fetch : Cpu → Option Instr} {d : Nat} {s : Cpu}
    {t1 t2 : List (Val × Instr)} {f1 f2 : Cpu}
    (r1 : Run fetch s t1 f1) (c1 : closes d t1 = true)
    (r2 : Run fetch s t2 f2) (c2 : closes d t2 = true) :
    t1 = t2 ∧ f1 = f2 := by
  induction r1 generalizing d t2 f2 with
  | nil s => simp [closes] at c1
  | @step s i rest f1 live1 fetched1 restRun ih =>
    cases r2 with
    | nil => simp [closes] at c2
    | @step _ i2 rest2 f2 live2 fetched2 restRun2 =>
      rw [fetched1] at fetched2
      cases fetched2
      by_cases hret : isReturn i = true
      · cases d with
        | zero =>
          simp only [closes, hret, ↓reduceIte, List.isEmpty_iff] at c1 c2
          subst c1; subst c2
          cases restRun; cases restRun2
          exact ⟨rfl, rfl⟩
        | succ d' =>
          simp only [closes, hret, ↓reduceIte] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 restRun2 c2
          exact ⟨by rw [ht], hf⟩
      · have hretf : isReturn i = false := Bool.eq_false_iff.mpr hret
        by_cases hcall : isCall i = true
        · simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcall] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 restRun2 c2
          exact ⟨by rw [ht], hf⟩
        · have hcallf : isCall i = false := Bool.eq_false_iff.mpr hcall
          simp only [closes, hretf, Bool.false_eq_true, ↓reduceIte, hcallf] at c1 c2
          obtain ⟨ht, hf⟩ := ih c1 restRun2 c2
          exact ⟨by rw [ht], hf⟩

theorem closes_unique {fetch : Cpu → Option Instr} {s : Cpu}
    {t1 t2 : List (Val × Instr)} {f1 f2 : Cpu}
    (r1 : Run fetch s t1 f1) (c1 : closes 0 t1 = true)
    (r2 : Run fetch s t2 f2) (c2 : closes 0 t2 = true) :
    t1 = t2 ∧ f1 = f2 :=
  closes_unique_d r1 c1 r2 c2

theorem closes_append_ret {t : List (Val × Instr)} {pc : Val} {i : Instr}
    (ht : ∀ p ∈ t, isCall p.2 = false ∧ isReturn p.2 = false)
    (hret : isReturn i = true) :
    closes 0 (t ++ [(pc, i)]) = true := by
  induction t with
  | nil => simp [closes, hret]
  | cons x xs ih =>
    obtain ⟨hc, hr⟩ := ht x (List.mem_cons_self ..)
    simp only [List.cons_append, closes, hr, hc, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun p hp => ht p (List.mem_cons_of_mem _ hp))

theorem observe_append (s : Cpu) (t1 t2 : List Instr) :
    observe s (t1 ++ t2) = observe s t1 ++ observe (t1.foldl (fun st i => X86.step i st) s) t2 := by
  induction t1 generalizing s with
  | nil => rfl
  | cons x xs ih => simp [observe, List.foldl_cons, ih]

theorem observe_mem_snd {s : Cpu} {l : List Instr} {y : Cpu × Instr}
    (hy : y ∈ observe s l) : y.2 ∈ l := by
  induction l generalizing s with
  | nil => simp [observe] at hy
  | cons hd tl ih =>
    simp only [observe, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hy)

theorem run_foldl_eq {fetch : Cpu → Option Instr} {a b : Cpu} {tr : List (Val × Instr)}
    (hr : Run fetch a tr b) :
    (tr.map Prod.snd).foldl (fun st i => X86.step i st) a = b := by
  induction hr with
  | nil => rfl
  | step _ _ _ ih => exact ih

theorem dataBytes_append (e : Contract.Env) (b : Bool) (l1 l2 : List (Cpu × Instr)) :
    Contract.dataBytes e b (l1 ++ l2) =
      Contract.dataBytes e b l1 ++ Contract.dataBytes e b l2 := by
  unfold Contract.dataBytes
  simp only [accessList, List.flatMap_append, List.filter_append]

theorem dataBytes_eq_nil_of_no_access (e : Contract.Env) (b : Bool) (l : List (Cpu × Instr))
    (h : ∀ x ∈ accessList l, x.addresses = []) :
    Contract.dataBytes e b l = [] := by
  unfold Contract.dataBytes
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp only [List.mem_flatMap, List.mem_filter] at hp
  rcases hp with ⟨acc, ⟨ha, _⟩, hpa⟩
  rw [h acc ha] at hpa
  simp at hpa

theorem callName_none_of_not_call (e : Contract.Env) (s : Cpu) (ins : Instr)
    (h : isCall ins = false) : Contract.callName e s ins = none := by
  unfold Contract.callName
  cases hop : ins.op <;> simp_all [isCall]

theorem calls_append (e : Contract.Env) (l1 l2 : List (Cpu × Instr)) :
    Contract.calls e (l1 ++ l2) = Contract.calls e l1 ++ Contract.calls e l2 := by
  unfold Contract.calls
  exact List.filterMap_append

theorem calls_eq_nil_of_no_call (e : Contract.Env) (l : List (Cpu × Instr))
    (h : ∀ x ∈ l, isCall x.2 = false) :
    Contract.calls e l = [] := by
  unfold Contract.calls
  rw [List.filterMap_eq_nil_iff]
  intro x hx
  exact callName_none_of_not_call e x.1 x.2 (h x hx)

theorem stackUse_eq_of_const (e : Contract.Env) (l : List (Cpu × Instr)) (k : Nat)
    (hl : ∀ x ∈ l, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = k)
    (hne : l ≠ []) :
    Contract.stackUse e l = k := by
  have hfold : ∀ (xs : List (Cpu × Instr)) (acc : Nat),
      (∀ x ∈ xs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat = k) →
      xs ≠ [] → acc ≤ k →
      xs.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc = k := by
    intro xs acc hxs hne' hle
    induction xs generalizing acc with
    | nil => exact absurd rfl hne'
    | cons y ys ih =>
      have hy := hxs y (List.mem_cons_self ..)
      rw [List.foldl_cons, hy, Nat.max_eq_right hle]
      cases ys with
      | nil => rfl
      | cons z zs =>
        exact ih k (fun w hw => hxs w (List.mem_cons_of_mem _ hw)) (by simp) (Nat.le_refl _)
  unfold Contract.stackUse
  exact hfold l 0 hl hne (Nat.zero_le _)

theorem stackUse_le_of_all (e : Contract.Env) (l : List (Cpu × Instr)) (bound : Nat)
    (hl : ∀ x ∈ l, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ bound) :
    Contract.stackUse e l ≤ bound := by
  have hfold : ∀ (xs : List (Cpu × Instr)) (acc : Nat),
      (∀ x ∈ xs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ bound) →
      acc ≤ bound →
      xs.foldl (fun a x => max a (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat) acc ≤ bound := by
    intro xs acc hxs hacc
    induction xs generalizing acc with
    | nil => exact hacc
    | cons y ys ih =>
      rw [List.foldl_cons]
      exact ih _ (fun w hw => hxs w (List.mem_cons_of_mem _ hw))
        (Nat.max_le.mpr ⟨hacc, hxs y (List.mem_cons_self ..)⟩)
  unfold Contract.stackUse
  exact hfold l 0 hl (Nat.zero_le _)

theorem ret_accesses_filtered (e : Contract.Env) (s : Cpu) (i : Instr) (hi : i.op = .ret)
    (hbound : 8 ≤ e.bound) (hbound_lt : e.bound < 2 ^ 64)
    (hrsp : s.regs.get .rsp = e.cpu.regs.get .rsp) :
    ((accessOf i s).filter (·.write == false) |>.flatMap DataAccess.addresses |>.filter
      fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = [] ∧
    ((accessOf i s).filter (·.write == true) |>.flatMap DataAccess.addresses |>.filter
      fun p => !(decide (Contract.stack e p)) && !(decide (Contract.code e p))) = [] := by
  have hacc : accessOf i s = [⟨false, s.regs.get .rsp, 8⟩] := by
    simp [accessOf, dataAccesses, hi]
  rw [hacc]
  refine ⟨?_, by simp⟩
  simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, DataAccess.addresses,
    List.filter_eq_nil_iff, List.mem_map, List.mem_range]
  rintro p ⟨j, hj, rfl⟩
  have hstk : Contract.stack e (s.regs.get .rsp + BitVec.ofNat 64 j) := by
    unfold Contract.stack Contract.stackLow
    rw [hrsp]
    have heq : e.cpu.regs.get .rsp + BitVec.ofNat 64 j -
        (e.cpu.regs.get .rsp + 8 - BitVec.ofNat 64 e.bound) =
        BitVec.ofNat 64 (e.bound - 8 + j) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (8 : BitVec 64) = BitVec.ofNat 64 8 := rfl
      have hsub : BitVec.ofNat 64 e.bound - BitVec.ofNat 64 8 + BitVec.ofNat 64 j =
          BitVec.ofNat 64 (e.bound - 8 + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      rw [← hsub]
      congr 1
      bv_omega
    rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  simp [hstk]

end Lantern.Proofs.X86_64.Helpers
