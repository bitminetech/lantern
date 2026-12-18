import LanternProofs.MerkleRootMemory

namespace Lantern.Reference.MerkleRoot
variable {m b : Memory} {a : Args} {p idx n cur chunk : Nat} {v : Root}

def lptr (n idx cur p : Nat) := if n = 0 then cur else if idx%2 = 0 then cur else p
def rptr (a : Args) (chunk n idx cur p : Nat) :=
  if n = 0 then chunk else if idx%2 = 0 then a.z p else cur

def lhs (m : Memory) (p idx n : Nat) (v : Root) :=
  if n = 0 then v else if idx%2 = 0 then v else rootAt m p
def rhs (m : Memory) (a : Args) (p idx n : Nat) (v : Root) :=
  if n = 0 then countBytes a.position else if idx%2 = 0 then rootAt m (a.z p) else v
def combine (m : Memory) (a : Args) (p idx n : Nat) (v : Root) :=
  EthLib.Consensus.DepositMerkleTree.hashPair (lhs m p idx n v) (rhs m a p idx n v)

theorem combineStep :
    combine m a p idx (n+1) v = join idx v (sibling m p (a.z p) idx) := by
  by_cases h : idx%2 = 0 <;> simp [combine,lhs,rhs,join,left,right,sibling,h]

def Input (a : Args) (p : Nat) := Fits p 32 ∧ ∀ q, Within p 32 q → Readable a q

theorem inputs (he : Entry m a) (h : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count)
    (hn : n ≠ 0) : Input a p ∧ Input a (a.z p) := by
  have t := he.treeFit
  have z := he.zerosFit
  have l := he.levels
  unfold Fits at *
  refine ⟨⟨?_,fun _ hq => .inl ?_⟩,?_,fun _ hq => .inr (.inl ?_)⟩ <;>
    simp only [Args.z,Args.branch,Within,Fits] at * <;> omega

theorem operandValues (he : Entry m a) (h : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count)
    (current : rootAt b cur = v) (len : rootAt b chunk = countBytes a.position)
    (same : ∀ q, Input a q → rootAt b q = rootAt m q) (idx : Nat) :
    rootAt b (lptr n idx cur p) = lhs m p idx n v ∧
    rootAt b (rptr a chunk n idx cur p) = rhs m a p idx n v := by
  by_cases done : n = 0
  · simp [lptr,rptr,lhs,rhs,done,current,len]
  obtain ⟨hp,hz⟩ := inputs he h done
  by_cases bit : idx%2 = 0 <;>
    simp [lptr,rptr,lhs,rhs,done,bit,current,same p hp,same _ hz]

theorem operandSources {P : Nat → Prop} (he : Entry m a)
    (h : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count)
    (current : P cur) (len : P chunk) (read : ∀ q, Input a q → P q) (idx : Nat) :
    P (lptr n idx cur p) ∧ P (rptr a chunk n idx cur p) := by
  by_cases done : n = 0
  · simp [lptr,rptr,done,current,len]
  obtain ⟨hp,hz⟩ := inputs he h done
  by_cases bit : idx%2 = 0 <;>
    simp [lptr,rptr,done,bit,current,read p hp,read _ hz]

end Lantern.Reference.MerkleRoot
