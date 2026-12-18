import LanternProofs.ComputeCommitteePublic
import LanternProofs.ComputeCommitteeBounds
import LanternProofs.RISCV64.ComputeCommittee.Realize

noncomputable section
namespace Lantern.Proofs.RISCV64.ComputeCommittee

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {l l' : List Event}

theorem History.same {e' : Env} {m' : Reference.Memory}
      (pub : SamePublic e e') (d : Public a m m')
    (h : History e m a j l) (h' : History e' m' a j l') :
    l = l'  := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 128) pub.2.2.2.2.2.2.1
  induction h generalizing l' with
  | start => cases h';rfl
  | @step v t log tail j prev tr ih =>
    cases h' with
    | @step v' t' log' tail' _ prev' tr' =>
      have eq := ih prev'
      have hist := tr.hist
      have argsEq : child e a = child e' a := by simp only [child,lo]
      rw [argsEq,d.first,d.size,d.seed] at hist

      have eq1 := ShuffledIndex.sameTrace (e := sub a.preset e v t) (e' := sub a.preset e' v' t')
        ⟨pub.1,pub.2.1,tr.call.sp.trans ((congrArg addr lo).trans tr'.call.sp.symm)⟩ hist tr'.hist
      simp only [pass,beforeChild,afterChild,testEvents,setupEvents,loadEvents,writeEvents,
        quiet,rwEvent,row,Lantern.Proofs.RISCV64.ComputeCommittee.start,atSP,linkEvent,ShuffledIndex.start,pub.1,pub.2.2.2.2.2.2.1,lo,eq,eq1,d.choice]

end Lantern.Proofs.RISCV64.ComputeCommittee
