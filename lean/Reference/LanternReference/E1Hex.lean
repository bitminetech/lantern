import LanternReference.GetMaxPayloadGasLimit
import LanternReference.SeenSize
import EthLib.Base.Hex

namespace Lantern.Reference.E1Hex

open Lantern.Contract Lantern.Models

structure Args where
  preset : Preset
  size : Nat
  view : Nat
  out : Nat
  count : Nat
  deriving DecidableEq, Repr

def argsList (a : Args) := [a.size,a.view,a.out]

structure Entry (m : Memory) (a : Args) : Prop where
  sizeAligned : a.size % 8 = 0
  sizeFits : Fits a.size 8
  viewAligned : a.view % 8 = 0
  viewFits : Fits a.view a.count
  outAligned : a.out % 8 = 0
  outFits : Fits a.out (2*a.count)
  apartView : Apart a.out (2*a.count) a.view a.count
  apartSize : Apart a.out (2*a.count) a.size 8
  sizeEq : u64At m a.size = a.count

def readable (_ : Memory) (a : Args) (p : Address) :=
  Within a.size 8 p ∨ Within a.view a.count p

def writable (_ : Memory) (a : Args) (p : Address) :=
  Within a.out (2*a.count) p

def ref (m : Memory) (a : Args) (i : Nat) :=
  EthLib.Base.byteHexDigits (byteAt m (a.view+i))

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∀ i, i < a.count →
    [m' (addr (a.out+2*i)),m' (addr (a.out+2*i+1))] =
      (ref m a i).map (fun c => BitVec.ofNat 8 c.toNat)

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_e1_hex"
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


variable {m m₁ m₂ : Memory} {a : Args}

theorem countLt (he : Entry m a) : a.count < 2^64 := by
  rw [← he.sizeEq];exact SeenSize.u64At_lt _ _

theorem readCount (he : Entry m a) {j : Nat} (hj : j < 8) :
    readable m a (addr a.size+addr j) := by
  left
  have := he.sizeFits
  unfold Fits at this
  unfold Within
  rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem readByte (he : Entry m a) {i : Nat} (hi : i < a.count) :
    readable m a (addr (a.view+i)) := by
  right
  have := he.viewFits
  unfold Fits at this
  unfold Within
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

abbrev octet (m : Memory) (a : Args) (i : Nat) := (m (addr (a.view+i))).zeroExtend 64
abbrev high (x : Address) := x >>> (4:Nat)
abbrev low (x : Address) := x &&& 15
def ascii (x : Address) := (if x.toNat < 10 then x else x+39) + 48

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem digitPair (b : BitVec 8) :
    [(ascii (high (b.zeroExtend 64))).setWidth 8,(ascii (low (b.zeroExtend 64))).setWidth 8] =
      (EthLib.Base.byteHexDigits ⟨b⟩).map (fun c => BitVec.ofNat 8 c.toNat) := by
  decide +revert

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.E1Hex
