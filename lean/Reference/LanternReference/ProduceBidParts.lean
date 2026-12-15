import LanternReference.RlpHeader
import LanternReference.SeenSize
import EthLib.Serialization.Ssz.Codec.Deserialize
import EthLib.Consensus.Containers.BuilderApi

namespace Lantern.Reference.ProduceBidParts
open Lantern.Contract Lantern.Models EthLib.Serialization.Ssz

abbrev Args := RlpHeader.Args
abbrev argsList := RlpHeader.argsList

def field (m : Memory) (a : Args) (d : Nat) := SeenSize.ethRead m (a.view+d) 8
def msg (m : Memory) (a : Args) := field m a 0
def hdr (m : Memory) (a : Args) := field m a 8
def blobs (m : Memory) (a : Args) := field m a 16
def reqs (m : Memory) (a : Args) := field m a 24
def total (m : Memory) (a : Args) := field m a 32

structure Entry (m : Memory) (a : Args) : Prop where
  viewAligned : a.view % 8 = 0
  outAligned : a.out % 8 = 0
  viewFits : Fits a.view 40
  outFits : Fits a.out 56
  apart : Apart a.view 40 a.out 56
  ordered : hdr m a ≤ blobs m a ∧ blobs m a ≤ reqs m a ∧ msg m a + reqs m a ≤ total m a

def readable (_ : Memory) (a : Args) (p : Address) := Within a.view 40 p
def writable (_ : Memory) (a : Args) (p : Address) := Within a.out 56 p

structure Parts where
  message : Nat
  header : Nat
  headerBytes : Nat
  commitments : Nat
  commitmentsBytes : Nat
  requests : Nat
  requestsBytes : Nat
  deriving DecidableEq, Repr

def Parts.words (p : Parts) :=
  [p.message,p.header,p.headerBytes,p.commitments,p.commitmentsBytes,p.requests,p.requestsBytes]

/-- SignedBuilderBid has one variable body. The message carries one, two
or three variable fields. The caller pads missing sections at the end. -/
def splitBid (start h c r n : Nat) : Option Parts :=
  match offsetSpans [start] n with
  | .ok [scope] =>
    match offsetSpans [h,c,r] scope with
    | .ok [a,b,d] => some ⟨start,start+h,a,start+c,b,start+r,d⟩
    | _ => none
  | _ => none

def ref (m : Memory) (a : Args) := splitBid (msg m a) (hdr m a) (blobs m a) (reqs m a) (total m a)

def result (m : Memory) (a : Args) (status : Nat) (m' : Memory) : Prop :=
  status = Status.OK ∧ ∃ p, ref m a = some p ∧
    HoldsU64 m' a.out p.message ∧ HoldsU64 m' (a.out+8) p.header ∧
    HoldsU64 m' (a.out+16) p.headerBytes ∧ HoldsU64 m' (a.out+24) p.commitments ∧
    HoldsU64 m' (a.out+32) p.commitmentsBytes ∧ HoldsU64 m' (a.out+40) p.requests ∧
    HoldsU64 m' (a.out+48) p.requestsBytes

def stackBytes : Isa → Nat
  | .x86_64 => 8
  | .arm64 | .riscv64 => 0

def spec : Spec Args where
  name := "lantern_produce_bid_parts"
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
  rw [hr.1]
  decide

variable {m : Memory} {a : Args}

theorem readHeader {d j : Nat} (he : Entry m a) (hd : d+8 ≤ 40) (hj : j < 8) :
    readable m a (addr (a.view+d) + addr j) := RlpHeader.inside he.viewFits hd hj


theorem split_eq {s h c r n : Nat} (hc : h ≤ c) (cr : c ≤ r) (rn : s+r ≤ n) :
    splitBid s h c r n = some ⟨s,h+s,c-h,c+s,r-c,r+s,n-(r+s)⟩ := by
  simp only [splitBid,offsetSpans,offsetSpansFrom,ite_eq_right (show ¬n < s by omega),
    ite_eq_right (show ¬c < h by omega),ite_eq_right (show ¬r < c by omega),ite_eq_right (show ¬n-s < r by omega),
    List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
  simp [show n-s-r = n-(r+s) by omega, Nat.add_comm]

theorem beforeDeneb {s h n : Nat} (ok : s+h ≤ n) :
    splitBid s h (n-s) (n-s) n = some ⟨s,s+h,n-s-h,n,0,n,0⟩ := by
  rw [split_eq (by omega) (by omega) (by omega)]
  congr 2 <;> omega

theorem deneb {s h c n : Nat} (hc : h ≤ c) (ok : s+c ≤ n) :
    splitBid s h c (n-s) n = some ⟨s,s+h,c-h,s+c,n-s-c,n,0⟩ := by
  rw [split_eq (by omega) (by omega) (by omega)]
  congr 2 <;> omega

abbrev ControlTrace (machine : Machine Args)
    (executed : machine.Env → machine.Final → List Address → Prop) : Prop :=
  ∀ (e₁ e₂ : machine.Env) (m₁ m₂ : Memory) (a : Args) (f₁ f₂ : machine.Final)
    (pcs₁ pcs₂ : List Address), Entry m₁ a → Entry m₂ a →
    machine.admissible e₁ m₁ a → machine.admissible e₂ m₂ a → machine.samePublic e₁ e₂ →
    (∀ p, readable m₁ a p → m₁ p = m₂ p) →
    executed e₁ f₁ pcs₁ → executed e₂ f₂ pcs₂ → pcs₁ = pcs₂

end Lantern.Reference.ProduceBidParts
