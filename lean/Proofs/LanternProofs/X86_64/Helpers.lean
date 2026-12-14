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

/-! ### Non-Vacuity Code Memory Constructor -/

def mkCodeMem (base : Val) (bytes : ByteArray) : Mem :=
  { bytes := (List.finRange bytes.size).map fun i =>
      (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes[i.val].toNat) }

private theorem find?_finRange_bytes {bytes : ByteArray} {base : Val}
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (l : List (Fin bytes.size)) (k : Fin bytes.size) (hk : k ∈ l) :
    (l.map fun i => (base + BitVec.ofNat 64 i.val, BitVec.ofNat 8 bytes[i.val].toNat)).find?
      (fun p => p.1 == base + BitVec.ofNat 64 k.val) =
      some (base + BitVec.ofNat 64 k.val, BitVec.ofNat 8 bytes[k.val].toNat) := by
  induction l with
  | nil => cases hk
  | cons a as ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases heq : a = k
    · subst heq; simp
    · have hne : (base + BitVec.ofNat 64 a.val == base + BitVec.ofNat 64 k.val) = false := by
        apply beq_false_of_ne
        intro haddr
        apply heq
        apply Fin.ext
        have ht := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp haddr)
        have ha : a.val < 2 ^ 64 := by have := a.isLt; omega
        have hk' : k.val < 2 ^ 64 := by have := k.isLt; omega
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hk'] using ht
      rw [hne]
      exact ih (by
        rcases List.mem_cons.mp hk with rfl | hmem
        · exact absurd rfl heq
        · exact hmem)

theorem mkCodeMem_bytesLoaded (base : Val) (bytes : ByteArray)
    (hfit : base.toNat + bytes.size ≤ 2 ^ 64)
    (hcanon : base.toNat + bytes.size ≤ 2 ^ 47) :
    bytesLoaded bytes base (mkCodeMem base bytes) := by
  refine ⟨hfit, fun k => ⟨?_, ?_⟩⟩
  · have hsum : (base + BitVec.ofNat 64 k.val).toNat = base.toNat + k.val := by
      have hk : k.val < 2 ^ 64 := by have := k.isLt; omega
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega)]
    have hlt47 : (base + BitVec.ofNat 64 k.val).toNat < 2 ^ 47 := by
      have := k.isLt; omega
    have hsh : (base + BitVec.ofNat 64 k.val) >>> 47 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt47]
      rfl
    simp [canonical, hsh]
  · simp only [Mem.read, mkCodeMem]
    rw [find?_finRange_bytes hfit (List.finRange bytes.size) k (List.mem_finRange k)]

/-! ### Reusable Byte/Qword Memory & Register Lemmas (`Helpers.Mem`) -/

namespace Mem

open Lantern.Reference

theorem addr_add_nat (a k : Nat) (hk : a + k < 2 ^ 64) :
    addr a + BitVec.ofNat 64 k = addr (a + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt hk]

theorem addr_add_one (a : Nat) (h : a + 1 < 2 ^ 64) : addr a + 1 = addr (a + 1) := by
  simpa using addr_add_nat a 1 h

theorem within_of_add {a n j : Nat} (hfit : Fits a n) (hj : j < n) :
    Within a n (addr a + BitVec.ofNat 64 j) := by
  rw [addr_add_nat a j (by unfold Fits at hfit; omega)]
  dsimp only [Within, addr]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold Fits at hfit; omega)]
  omega

theorem writeN_read_outside (mem : Mem) (a v p : Val) (n : Nat)
    (hp : ∀ i, i < n → p ≠ a + BitVec.ofNat 64 i) :
    (mem.writeN a v n).read p = mem.read p := by
  induction n generalizing mem a v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    have hp0 : p ≠ a := by simpa using hp 0 (by omega)
    have hrest : ∀ i, i < n → p ≠ (a + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have hne := hp (i + 1) (by omega)
      have heq : a + BitVec.ofNat 64 (i + 1) = (a + 1) + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add]; omega
      rwa [← heq]
    rw [ih _ (a + 1) (v >>> 8) hrest]
    exact Mem.read_write_ne mem a p _ hp0

theorem writeN_read_outside_within (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (p : Val) (_hp : ¬Within a n p),
      (mem.writeN (addr a) v n).read p = mem.read p
  | 0, _, _, _, _ => rfl
  | 1, a, h, p, hp => by
    have hNe : p ≠ addr a := by
      intro heq
      apply hp
      rw [heq, addr]
      change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_refl _, by omega⟩
    simp [Mem.writeN, Mem.read_write_ne _ _ _ _ hNe]
  | n + 2, a, h, p, hp => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    have hp1 : ¬Within (a + 1) (n + 1) p := by
      intro ⟨h1, h2⟩; exact hp ⟨by omega, by omega⟩
    have hNe : p ≠ addr a := by
      intro heq
      apply hp
      rw [heq, addr]
      change a ≤ (BitVec.ofNat 64 a).toNat ∧ (BitVec.ofNat 64 a).toNat < a + (n + 2)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact ⟨Nat.le_refl _, by omega⟩
    rw [Mem.writeN, hAdd, writeN_read_outside_within _ (v >>> 8) (n + 1) (a + 1) (by omega) p hp1,
      Mem.read_write_ne _ _ _ _ hNe]

theorem writeN_read_inside (mem : Mem) (v : Val) :
    ∀ (n a : Nat) (_h : a + n ≤ 2 ^ 64) (i : Nat) (_hi : i < n),
      (mem.writeN (addr a) v n).read (addr (a + i)) = ((v >>> (8 * i)).setWidth 8)
  | 0, _, _, _, hi => by omega
  | 1, a, h, 0, _ => by
    simp [Mem.writeN]
  | 1, a, h, i + 1, hi => by omega
  | n + 2, a, h, 0, _ => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    have hp : ¬Within (a + 1) (n + 1) (addr (a + 0)) := by
      intro ⟨h1, _⟩
      simp only [Nat.add_zero, addr, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      omega
    rw [Mem.writeN, hAdd, writeN_read_outside_within _ (v >>> 8) (n + 1) (a + 1) (by omega) _ hp]
    simp
  | n + 2, a, h, i + 1, hi => by
    have hAdd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
    have hIdx : a + (i + 1) = (a + 1) + i := by omega
    rw [Mem.writeN, hAdd, hIdx, writeN_read_inside _ (v >>> 8) (n + 1) (a + 1) (by omega) i (by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ, Nat.add_comm]

theorem writeSize_q_unchanged (mem : Mem) (a : Nat) (v : Val)
    (hfit : Fits a 8) (p : Val) (hnw : ¬Within a 8 p) :
    (mem.writeSize .q (addr a) v).read p = mem.read p := by
  change (mem.writeN (addr a) v 8).read p = mem.read p
  exact writeN_read_outside_within mem v 8 a hfit p hnw

theorem readLE_lt (m : Lantern.Reference.Memory) (a n : Nat) :
    readLE m a n < 256 ^ n := by
  induction n generalizing a with
  | zero => simp [readLE]
  | succ n ih =>
    unfold readLE
    have h1 : (byteAt m a).toNat < 256 := (byteAt m a).toBitVec.isLt
    have h2 := ih (a + 1)
    rw [Nat.pow_succ']
    omega

theorem u64At_lt (m : Lantern.Reference.Memory) (a : Nat) :
    u64At m a < 2 ^ 64 := by
  simpa [u64At, show (256 : Nat) ^ 8 = 2 ^ 64 by decide] using readLE_lt m a 8

theorem readN_toNat_eq_readLE (mem : Mem) (m : Lantern.Reference.Memory) (a n : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    (mem.readN (addr a) n).toNat = readLE m a n := by
  induction n generalizing a with
  | zero => simp [Mem.readN, readLE]
  | succ n ih =>
    have ih' : (mem.readN (addr a + 1) n).toNat = readLE m (a + 1) n := by
      cases n with
      | zero => simp [Mem.readN, readLE]
      | succ k =>
        have h1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
        have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
        rw [hadd]
        exact ih (a + 1) h1 (by omega)
    have htail_lt : readLE m (a + 1) n < 256 ^ n := readLE_lt m (a + 1) n
    have hpow : 256 ^ n ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    have h256 : (256 : Nat) ^ 7 = 2 ^ 56 := by decide
    have hhi_lt : (mem.readN (addr a + 1) n).toNat < 2 ^ 56 := by omega
    have hlo_lt : (mem.read (addr a)).toNat < 256 := (mem.read (addr a)).isLt
    have hbyte : (mem.read (addr a)).toNat = (byteAt m a).toNat := by
      simp [byteAt, hm (addr a), addr]
    unfold Mem.readN readLE
    let hi := mem.readN (addr a + 1) n
    let lo := (mem.read (addr a)).setWidth 64
    have hlo_val : lo.toNat = (mem.read (addr a)).toNat := by
      dsimp [lo]
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hlo_lt (by decide : 256 < 2 ^ 64))]
    have hshl : (hi <<< 8).toNat = hi.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi_lt (by decide)) (by decide)
    have hdisj : (hi <<< 8) &&& lo = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k _
      rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
      by_cases hk : k < 8
      · have : (hi <<< 8).getLsbD k = false := by simp [BitVec.getLsbD_shiftLeft, hk]
        simp [this]
      · have hlo_bit : lo.getLsbD k = false := by
          change lo.toNat.testBit k = false
          rw [hlo_val]
          have hpow' : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlo_lt (Nat.le_trans (by decide : 256 ≤ 2 ^ 8) hpow'))
        simp [hlo_bit]
    have hor : (hi <<< 8 ||| lo).toNat = hi.toNat * 256 + lo.toNat := by
      have hadd_or := BitVec.add_eq_or_of_and_eq_zero (x := hi <<< 8) (y := lo) hdisj
      rw [← hadd_or, BitVec.toNat_add, hshl, hlo_val, Nat.mod_eq_of_lt]
      have : hi.toNat < 2 ^ 56 := hhi_lt
      omega
    show (hi <<< 8 ||| lo).toNat = (byteAt m a).toNat + 256 * readLE m (a + 1) n
    rw [hor, hlo_val, ih', hbyte]
    omega

theorem readSize_q_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    (mem.readSize .q (addr a)).toNat = u64At m a := by
  unfold Mem.readSize Size.bytes u64At
  exact readN_toNat_eq_readLE mem m a 8 hm hfit (by omega)

theorem readSize_q_eq_ofNat_u64At (mem : Mem) (m : Lantern.Reference.Memory) (a : Nat)
    (hm : ∀ p, mem.read p = m p) (hfit : Fits a 8) :
    mem.readSize .q (addr a) = BitVec.ofNat 64 (u64At m a) := by
  apply BitVec.eq_of_toNat_eq
  rw [readSize_q_u64At mem m a hm hfit, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (u64At_lt m a)]

theorem readLE_writeN (mem : Mem) (a n : Nat) (v : Val)
    (hfit : a + n ≤ 2 ^ 64) (hn : n ≤ 8) :
    readLE (mem.writeN (addr a) v n).read a n = v.toNat % 256 ^ n := by
  induction n generalizing mem a v with
  | zero => simp [readLE, Nat.mod_one]
  | succ n ih =>
    cases n with
    | zero =>
      unfold Mem.writeN readLE byteAt
      change (((mem.write (addr a) (v.setWidth 8)).read (addr a)).toNat + 256 * 0) = v.toNat % 256 ^ 1
      rw [Mem.read_write_same, BitVec.toNat_setWidth]
      simp
    | succ k =>
      have hfit1 : a + 1 + (k + 1) ≤ 2 ^ 64 := by omega
      have hadd : addr a + 1 = addr (a + 1) := addr_add_one a (by omega)
      unfold Mem.writeN readLE
      have hlow : (byteAt ((mem.write (addr a) (v.setWidth 8)).writeN (addr (a + 1)) (v >>> 8) (k + 1)).read a).toNat =
          v.toNat % 256 := by
        unfold byteAt
        have hnot : ∀ i, i < k + 1 → addr a ≠ addr (a + 1) + BitVec.ofNat 64 i := by
          intro i hi heq
          have h1 := congrArg BitVec.toNat heq
          simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : a + 1 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : a + 1 + i < 2 ^ 64)] at h1
          omega
        rw [writeN_read_outside _ _ _ _ _ hnot, Mem.read_write_same]
        simp [BitVec.toNat_setWidth]
      rw [hadd, ih (mem.write (addr a) (v.setWidth 8)) (a + 1) (v >>> 8) hfit1 (by omega), hlow]
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2 ^ 8 : Nat) = 256 by decide]
      let P := 256 ^ (k + 1)
      have hPpos : 0 < P := Nat.pow_pos (by decide)
      have hdiv1 := Nat.div_add_mod v.toNat 256
      have hdiv2 := Nat.div_add_mod (v.toNat / 256) P
      have hlt1 : v.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      have hlt2 : (v.toNat / 256) % P < P := Nat.mod_lt _ hPpos
      have hsum_lt : v.toNat % 256 + 256 * ((v.toNat / 256) % P) < 256 * P := by
        have hle : 256 * ((v.toNat / 256) % P + 1) ≤ 256 * P := Nat.mul_le_mul_left 256 hlt2
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      have hv_eq : v.toNat = (256 * P) * ((v.toNat / 256) / P) +
          (v.toNat % 256 + 256 * ((v.toNat / 256) % P)) := by
        have h1 : v.toNat = 256 * (P * ((v.toNat / 256) / P) + (v.toNat / 256) % P) + v.toNat % 256 := by
          rw [hdiv2]; exact hdiv1.symm
        rw [Nat.mul_add, ← Nat.mul_assoc] at h1
        omega
      have hrhs : v.toNat % (256 * P) = v.toNat % 256 + 256 * ((v.toNat / 256) % P) := by
        calc v.toNat % (256 * P)
            = ((256 * P) * ((v.toNat / 256) / P) +
                (v.toNat % 256 + 256 * ((v.toNat / 256) % P))) % (256 * P) := congrArg (· % (256 * P)) hv_eq
          _ = v.toNat % 256 + 256 * ((v.toNat / 256) % P) := by
            rw [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hsum_lt]
      simpa [P, Nat.pow_succ'] using hrhs.symm

theorem readLE_write8 (mem : Mem) (a : Nat) (v : Val) (hfit : Fits a 8) :
    readLE (mem.writeN (addr a) v 8).read a 8 = v.toNat := by
  rw [readLE_writeN mem a 8 v hfit (by omega), show (256 : Nat) ^ 8 = 2 ^ 64 by decide,
    Nat.mod_eq_of_lt v.isLt]

theorem regs_set_ne (regs : Regs) (g g' : GPR) (hne : g ≠ g') (v : Val) :
    (regs.set g v).get g' = regs.get g' := by
  cases g <;> cases g' <;> simp_all [Regs.get, Regs.set]

theorem regs_set_same (regs : Regs) (g : GPR) (v : Val) :
    (regs.set g v).get g = v := by
  cases g <;> simp [Regs.get, Regs.set]

end Mem

end Lantern.Proofs.X86_64.Helpers
