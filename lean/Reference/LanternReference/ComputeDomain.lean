import LanternReference.ForkDataRoot
import LanternReference.GetSeed

namespace Lantern.Reference.ComputeDomain

open Lantern.Contract EthLib.Consensus

structure Args where
  kind : Nat
  version : Nat
  genesis : Nat
  work : Nat
  out : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def argsList (a : Args) := [a.kind, a.version, a.genesis, a.work, a.out]

def fork (a : Args) (dst : Nat) : ForkDataRoot.Args :=
  ⟨a.version,a.genesis,a.work,dst,a.capacity⟩

abbrev required := ForkDataRoot.required

structure Entry (m : Memory) (a : Args) : Prop where
  kindFit : Fits a.kind 4
  kindAlign : a.kind % 4 = 0
  workKind : Apart a.work a.capacity a.kind 4
  outKind : Apart a.out 32 a.kind 4
  versionFit : Fits a.version 4
  genesisFit : Fits a.genesis 32
  workFit : Fits a.work a.capacity
  outFit : Fits a.out 32
  versionAlign : a.version % 4 = 0
  genesisAlign : a.genesis % 4 = 0
  workAlign : a.work % 8 = 0
  outAlign : a.out % 4 = 0
  workVersion : Apart a.work a.capacity a.version 4
  workGenesis : Apart a.work a.capacity a.genesis 32
  workOut : Apart a.work a.capacity a.out 32
  outVersion : Apart a.out 32 a.version 4
  outGenesis : Apart a.out 32 a.genesis 32
  header : 8 ≤ a.capacity
  count : u64At m a.work = a.capacity

def Readable (a : Args) (p : Address) :=
  Within a.kind 4 p ∨ Within a.version 4 p ∨ Within a.genesis 32 p ∨ Within a.work a.capacity p

def Writable (a : Args) (p : Address) :=
  (Within a.work a.capacity p ∧ a.work+8 ≤ p.toNat) ∨ Within a.out 32 p


/-- The caller supplies the fork version and genesis root, so the same output
works for every ETHLIB configuration, including both preset defaults. -/
def domain (cfg : Config) (m : Memory) (a : Args) :=
  computeDomain cfg (GetSeed.domainTypeAt m a.kind)
    (ForkDataRoot.versionAt m (fork a a.out)) (ForkDataRoot.genesisAt m (fork a a.out))

def result (m : Memory) (a : Args) (status : Nat) (after : Memory) : Prop :=
  if required ≤ a.capacity then
    status = Status.OK ∧ ∃ d, (∀ cfg, domain cfg m a = .ok d) ∧
      HoldsBytes after a.out ⟨d.toArray⟩
  else status = Status.BUFFER_TOO_SMALL ∧
    ∀ q, Within a.out 32 q ∨ Within a.work a.capacity q → after q = m q

def spec : Spec Args where
  name := "lantern_compute_domain"
  entry := Entry
  readable _ := Readable
  writable _ := Writable
  state _ _ _ := False
  result := result
  sufficient _ a := required ≤ a.capacity
  secret _ a p := ¬Within a.work 8 p
  callees := ["lantern_compute_fork_data_root", "lantern_sr_hash", "crypto_sha256"]
  stackBound isa _ _ := match isa with
    | .x86_64 => 592
    | .arm64 => 496
    | .riscv64 => 560

theorem capacity : spec.CapacityRulesOutTooSmall := by
  intro m a s f _ h hs
  change result m a s f at hs
  change required ≤ a.capacity at h
  rw [result, ite_eq_left h] at hs
  rw [hs.1]
  decide


variable {a : Args} {m : Memory}

def assemble (m : Memory) (a : Args) (digest : Root) : Domain :=
  Vector.ofFn fun i => if h : i.val < 4 then (GetSeed.domainTypeAt m a.kind)[i.val] else digest[i.val - 4]

theorem domainFromRoot {digest : Root} (cfg : Config) (dst : Nat)
    (h : computeForkDataRoot (ForkDataRoot.versionAt m (fork a dst))
      (ForkDataRoot.genesisAt m (fork a dst)) = .ok digest) :
    domain cfg m a = .ok (assemble m a digest) := by
  have eq : computeForkDataRoot (ForkDataRoot.versionAt m (fork a a.out))
      (ForkDataRoot.genesisAt m (fork a a.out)) = .ok digest := h
  unfold domain computeDomain
  rw [eq]
  rfl

end Lantern.Reference.ComputeDomain
