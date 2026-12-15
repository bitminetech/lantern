import LanternReference.RlpHeader
import EthLib.Execution.Blocks.Requests
import EthLib.Base.Proofs.ByteOrder

namespace Lantern.Reference.E1AbiCheck

open Lantern.Contract Lantern.Models


abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList
open EthLib.Execution.Blocks EthLib.Base.ByteOrder

structure Entry (_ : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view DEPOSIT_EVENT_LENGTH
  outFits : Fits a.out 8
  apart : Apart a.view DEPOSIT_EVENT_LENGTH a.out 8

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view DEPOSIT_EVENT_LENGTH p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p

/-- Group the canonical big-endian ABI words into little-endian 8-byte loads. -/
def uintWords (offset n : Nat) : List (Nat × Nat) :=
  (List.range 4).map fun j =>
    (offset + 8*j, ofLE (Vector.ofFn fun i : Fin 8 => (toBE 32 n)[8*j+i.val]!))

/-- ETHLIB supplies the five field offsets and lengths. Lantern also checks the
    zero padding up to the next ABI word, including the final field. -/
def layout : List (Nat × Nat) :=
  (DEPOSIT_EVENT_FIELDS.zipIdx.flatMap fun ((off,_),j) => uintWords (32*j) off) ++
  (DEPOSIT_EVENT_FIELDS.flatMap fun (off,n) =>
    uintWords off n ++ (List.range ((32-n%32)%32/8)).map fun j => (off+32+n+8*j,0))

def ref (m : Memory) (a : Args) : Nat :=
  if layout.all (fun (d,n) => u64At m (a.view+d) == n) then 1 else 0

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_e1_abi_check"
  entry := Entry
  readable := readable
  writable := writable
  state _ _ _ := False
  resourceFootprint _ _ _ := False
  result := result
  sufficient _ _ := True
  secret _ _ _ := False
  callees := []
  effects _ _ _ effs := effs = []
  stackBound isa _ _ := stackBytes isa

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a status m' _ _ hr
  change result m a status m' at hr
  rw [hr.1];decide

private theorem readLE_congr {m₁ m₂ : Memory} {base n : Nat}
    (h : ∀ i, i < n → m₁ (addr (base + i)) = m₂ (addr (base + i))) :
    readLE m₁ base n = readLE m₂ base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readLE
    have b0 : byteAt m₁ base = byteAt m₂ base := by
      unfold byteAt
      congr 1
      simpa using h 0 (by omega)
    have tail : readLE m₁ (base + 1) k = readLE m₂ (base + 1) k := by
      apply ih
      intro i hi
      simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega)
    rw [b0, tail]


variable {m m₁ m₂ : Memory} {a : Args} {d j : Nat}




theorem readHeader (he : Entry m a) (hd : d+8 ≤ 576) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj

def schedule : List (Nat × Nat) :=
  [(0,0),(8,0),(16,0),(24,40960),
   (32,0),(40,0),(48,0),(56,1),
   (64,0),(72,0),(80,0),(88,16385),
   (96,0),(104,0),(112,0),(120,32769),
   (128,0),(136,0),(144,0),(152,2),
   (160,0),(168,0),(176,0),(184,12288),
   (240,0),(248,0),(256,0),(264,0),
   (272,0),(280,8192),(320,0),(328,0),
   (336,0),(344,2048),(360,0),(368,0),
   (376,0),(384,0),(392,0),(400,0),
   (408,24576),(512,0),(520,0),(528,0),
   (536,2048),(552,0),(560,0),(568,0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem layout_eq : layout = schedule.map (fun (d,v) => (d,v*2^48)) := by decide

def update (m : Memory) (a : Args) (acc : Address) (p : Nat × Nat) : Address :=
  acc ||| (addr (u64At m (a.view+p.1)) - addr (p.2*2^48))

def total (m : Memory) (a : Args) := schedule.foldl (update m a) 0

theorem schedule_bounds : ∀ p ∈ schedule, p.1+8 ≤ 576 ∧ p.2 < 65536 := by decide

theorem ref_eq (m : Memory) (a : Args) : ref m a = if total m a = 0 then 1 else 0 := by
  have aux (l : List (Nat × Nat)) (h : ∀ p ∈ l, p.2 < 65536) (x : Address) :
      l.foldl (update m a) x = 0#64 ↔ x = 0#64 ∧
        l.all (fun (d,v) => u64At m (a.view+d) == v*2^48) = true := by
    induction l generalizing x with
    | nil => simp
    | cons p l ih =>
      have small := h p (by simp)
      have eq : addr (u64At m (a.view+p.1)) - addr (p.2*2^48) = 0#64 ↔
          u64At m (a.view+p.1) = p.2*2^48 := by
        rw [show ∀ x y : Address, x-y = 0#64 ↔ x=y from by intros;bv_omega,
          ← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (DbSize.u64At_lt _ _),Nat.mod_eq_of_lt (by omega)]
      rw [List.foldl_cons,ih (fun q hq => h q (by simp [hq])),update,BitVec.or_eq_zero_iff,eq]
      simp [and_assoc]
  have iff := aux schedule (fun p hp => (schedule_bounds p hp).2) 0
  change total m a = 0 ↔ (0#64 = 0#64) ∧ _ at iff
  simp only [eq_self,true_and] at iff
  rw [ref,layout_eq,List.all_map]
  simp only [Function.comp_def,total] at iff ⊢
  simp only [iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem sameFold (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    (l : List (Nat × Nat)) (h : ∀ p ∈ l, p.1+8 ≤ 576) (x : Address) :
      l.foldl (update m₁ a) x = l.foldl (update m₂ a) x := by
    induction l generalizing x with
    | nil => simp only [List.foldl_nil]
    | cons p l ih =>
      have eq : u64At m₁ (a.view+p.1) = u64At m₂ (a.view+p.1) := by
        apply readLE_congr
        intro j hj
        rw [show addr (a.view+p.1+j) = addr (a.view+p.1) + addr j from BitVec.ofNat_add ..]
        exact agree _ (readHeader he (h p (by simp)) hj)
      rw [List.foldl_cons,List.foldl_cons,ih (fun q hq => h q (by simp [hq]))]
      simp only [update,eq]

theorem publicValue (he : Entry m₁ a) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    total m₁ a = total m₂ a := by
  unfold total
  exact sameFold he agree schedule (fun p hp => (schedule_bounds p hp).1) 0

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.E1AbiCheck
