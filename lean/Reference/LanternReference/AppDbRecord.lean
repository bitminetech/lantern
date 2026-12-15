import LanternReference.RlpHeader
import LanternReference.SeenSize
import EthLib.Base.Proofs.ByteOrder

namespace Lantern.Reference.AppDbRecord

open Lantern.Contract Lantern.Models


structure Args where
  preset : Preset
  view : Nat
  segment : Nat
  out : Nat
  offset : Nat
  bytes : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.view,a.segment,a.out]
def Args.base (a : Args) := a.segment + a.offset
def Args.stop (a : Args) := a.offset + 80
def Args.room (a : Args) := a.bytes - a.stop

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  segmentAligned : a.segment % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 16
  segmentFits : Fits a.segment a.bytes
  outFits : Fits a.out 8
  apart : Apart a.view 16 a.out 8
  disjoint : Apart a.segment a.bytes a.out 8
  off : u64At m a.view = a.offset
  size : u64At m (a.view+8) = a.bytes
  bufferId : a.offset < 2^44
  aligned : a.offset % 8 = 0

def readable (_ : Memory) (a : Args) (p : Address) :=
  Within a.view 16 p ∨ Within a.segment a.bytes p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 8 p

/-- Decode the mapped DbRecord with ETHLIB's little-endian codec. The
    embedded ByteList occupies the last 24 bytes of the 80-byte header
    followed by exactly its declared payload. Zero signals a miss. -/
def ref (m : Memory) (a : Args) : Nat :=
  let off := SeenSize.ethRead m a.view 8
  let extent := SeenSize.ethRead m (a.view+8) 8
  let base := a.segment+off
  let n := SeenSize.ethRead m (base+72) 8
  if off+80+n ≤ extent ∧ SeenSize.ethRead m (base+56) 8 = n+24 ∧
      SeenSize.ethRead m (base+64) 8 = 24 then off+56 else 0

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ HoldsU64 m' a.out (ref m a)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_app_db_record"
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




def payload (m : Memory) (a : Args) := u64At m (a.base+72)
def diff (m : Memory) (a : Args) : Address :=
  (addr (u64At m (a.base+56)) - addr (payload m a) - 24) |||
    (addr (u64At m (a.base+64)) - 24)

theorem sizeLt (he : Entry m a) : a.bytes < 2^64 := he.size ▸ DbSize.u64At_lt _ _

theorem stopLt (he : Entry m a) : a.stop < 2^64 := by
  have := he.bufferId
  unfold Args.stop
  omega

theorem diffEq (he : Entry m a) (hp : payload m a ≤ a.room) :
    diff m a = 0 ↔ u64At m (a.base+56) = payload m a + 24 ∧ u64At m (a.base+64) = 24 := by
  have hs := sizeLt he
  have lim : payload m a + 24 < 2^64 := by
    unfold Args.room Args.stop at hp
    omega
  have aux (x y : Nat) (hx : x < 2^64) (hy : y+24 < 2^64) :
      addr x - addr y - 24 = 0#64 ↔ x = y+24 := by
    rw [show ∀ x y : Address, x-y-24 = 0#64 ↔ x=y+24 from by intros;bv_omega]
    rw [show addr y + 24 = addr (y+24) from (BitVec.ofNat_add ..).symm,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]
  rw [show (0 : Address) = 0#64 from rfl,diff,BitVec.or_eq_zero_iff,aux _ _ (DbSize.u64At_lt ..) lim]
  have eq := aux (u64At m (a.base+64)) 0 (DbSize.u64At_lt ..) (by decide)
  simp only [show addr 0 = 0#64 from rfl,BitVec.sub_zero,Nat.zero_add] at eq
  exact and_congr Iff.rfl eq

theorem ref_eq (he : Entry m a) : ref m a =
    if a.bytes < a.stop then 0 else if a.room < payload m a then 0 else
    if diff m a = 0 then a.offset+56 else 0 := by
  unfold ref
  simp only [SeenSize.ethRead_eq,← show ∀ p, u64At m p = readLE m p 8 from fun _ => rfl,he.off,he.size]
  change (if a.stop + payload m a ≤ a.bytes ∧ u64At m (a.base+56) = payload m a+24 ∧
    u64At m (a.base+64) = 24 then a.offset+56 else 0) = _
  by_cases h : a.bytes < a.stop
  · have hh : ¬a.stop + payload m a ≤ a.bytes := by omega
    simp [h,hh]
  by_cases k : a.room < payload m a
  · have hh : ¬a.stop + payload m a ≤ a.bytes := by unfold Args.room at k;omega
    simp [h,k,hh]
  have hh : a.stop + payload m a ≤ a.bytes := by unfold Args.room at k;omega
  simp only [ite_eq_right h,ite_eq_right k,hh,true_and]
  simp only [diffEq he (Nat.le_of_not_gt k)]

theorem bitFits (he : Entry m a) : ref m a < 2^64 := by
  have := he.bufferId
  rw [ref_eq he];split <;> first | omega | (split <;> first | omega | (split <;> omega))

theorem readHeader (he : Entry m a) (hd : d+8 ≤ 16) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := Or.inl (RlpHeader.inside he.viewFits hd hj)

theorem readRecord (he : Entry m a) (ok : a.stop ≤ a.bytes) (hd : d+8 ≤ 80) (hj : j < 8) :
    readable m a (addr (a.base+d) + addr j) := by
  apply Or.inr
  rw [Args.base,Nat.add_assoc]
  exact RlpHeader.inside he.segmentFits (by unfold Args.stop at ok;omega) hj

theorem publicValue (he : Entry m₁ a) (ok : a.stop ≤ a.bytes)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    payload m₁ a = payload m₂ a ∧ diff m₁ a = diff m₂ a := by
  have same (d : Nat) (hd : d+8 ≤ 80) : u64At m₁ (a.base+d) = u64At m₂ (a.base+d) := by
    apply readLE_congr
    intro j hj
    rw [show addr (a.base+d+j) = addr (a.base+d) + addr j from BitVec.ofNat_add ..]
    exact agree _ (readRecord he ok hd hj)
  simp only [diff,payload,same 72 (by decide),same 56 (by decide),same 64 (by decide),and_self]

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.AppDbRecord
