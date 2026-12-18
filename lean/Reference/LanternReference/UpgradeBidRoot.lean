import EthLib.Consensus.Transition.Upgrade

namespace Lantern.Reference.UpgradeBid

open EthLib.Consensus EthLib.Serialization.Ssz

/-- The single empty-request root carried by a self-built bid. The two
closed ETHLIB computations are checked directly in the kernel. -/
def emptyRoot : Root :=
  #v[135,182,154,48,108,142,67,13,8,87,247,196,172,94,39,206,
     207,250,17,8,212,60,46,93,247,56,128,86,254,167,164,35]

set_option maxRecDepth 250000
set_option maxHeartbeats 18000000

theorem empty_mainnet :
    SszType.hashTreeRoot (ExecutionRequests.empty .mainnet .glamsterdam) = .ok emptyRoot := by
  have h : (SszType.hashTreeRoot (ExecutionRequests.empty .mainnet .glamsterdam)).toOption =
      some emptyRoot := by decide +kernel
  generalize SszType.hashTreeRoot (ExecutionRequests.empty .mainnet .glamsterdam) = x at *
  cases x with
  | error _ => contradiction
  | ok r => exact congrArg _ (Option.some.inj h)

theorem empty_minimal :
    SszType.hashTreeRoot (ExecutionRequests.empty .minimal .glamsterdam) = .ok emptyRoot := by
  have h : (SszType.hashTreeRoot (ExecutionRequests.empty .minimal .glamsterdam)).toOption =
      some emptyRoot := by decide +kernel
  generalize SszType.hashTreeRoot (ExecutionRequests.empty .minimal .glamsterdam) = x at *
  cases x with
  | error _ => contradiction
  | ok r => exact congrArg _ (Option.some.inj h)

end Lantern.Reference.UpgradeBid
