import LanternProofs.PayloadIndexSchedule

namespace Lantern.Proofs.GetIndexedPayloadAttestation

open Lantern.Models Lantern.Contract
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Reference.GetPtc (toEthLibPreset count width extent slotsPerEpoch log2SlotsPerEpoch)
open EthLib.Consensus (getPtc getIndexedPayloadAttestation ptcAttesters)
open Lantern.Reference.ForkDataRoot (Wrote)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m b c : Memory} {a : Args} {p n i j k : Nat}


def fixture (m : Memory) (base : Nat) : Args :=
  ⟨.minimal,base,base+65536,base+131072,base+196608,296,
   u64At m (base+48),u64At m (base+65536+8+32),u64At m (base+131072+112),
   fun j => u64At m (base+65536+8*j),fun _ => 0,fun i => u64At m (base+65536+8+8*i)⟩

def sampleArgs (m : Memory) (base : Nat) : Args :=
  {fixture m base with members := fun i => UInt64.ofNat (u64At m (seat (fixture m base) i))}

theorem memberOf {v : Nat} {u : UInt64} (lt : v < 2^64) (eq : u = UInt64.ofNat v) :
    v = u.toNat := by rw [eq,UInt64.toNat_ofNat_of_lt' lt]

theorem sampleEntry (base : Nat) (fit : base+262144 < 2^64) (al : base%8 = 0)
    (size : u64At m (base+196608) = 296) : Entry m (sampleArgs m base) := by
  refine ⟨?_,?_,?_,?_,al,?_,?_,?_,?_,?_,?_,by change 8 ≤ 296;decide,
    size,rfl,rfl,rfl,fun _ _ => rfl,?_,fun _ _ => rfl⟩
  case refine_11 =>
    intro _ i _
    apply memberOf (GetPtc.u64At_lt ..)
    simp only [seat,query,index,nowEpoch,body,maskAddr,sampleArgs,fixture]
  all_goals
    clear size
    simp only [sampleArgs,fixture,Fits,Apart,show extent .minimal = 14664 by decide,
      show groups .minimal = 1 by decide]
    omega

theorem sampleBounds {base : Nat} (q : Address) (r : Readable (sampleArgs m base) q) :
    base ≤ q.toNat ∧ q.toNat < base+262144 := by
  have w : (signers (sampleArgs m base)).length ≤ 16 := lengthBound (sampleArgs m base)
  simp only [Readable,Writable,sampleArgs,fixture,Within,show extent .minimal = 14664 by decide,
    show groups .minimal = 1 by decide] at r w
  omega

theorem sampleWrite {base : Nat} (q : Address) (w : Writable (sampleArgs m base) q) :
    base ≤ q.toNat ∧ q.toNat < base+262144 :=
  sampleBounds q (.inr (.inr (.inr (.inr w))))

end Lantern.Proofs.GetIndexedPayloadAttestation
