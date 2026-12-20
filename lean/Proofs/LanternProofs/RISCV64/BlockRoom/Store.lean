import LanternProofs.BlockRoom.Path
import LanternProofs.RISCV64.lantern_node_layout.Program
import LanternProofs.RISCV64.BlockRoom.Steps

noncomputable section
namespace Lantern.Proofs.RISCV64.BlockRoom

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)

open lantern_store_size (accesses)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n h pos x y : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

theorem retireUpper (m : SailMachine) (s : CPU) (h : StateAgrees canRead m s)
    (b : ScalarBoard m) (imm : BitVec 20) :
    Retired canRead m s 4 (tablePC imm) :=
  lantern_validator_room.retireGpr h b 4 _ 15 _ (run_UTYPE_AUIPC _ s (h.regs.next _) 15 imm)

theorem lowMul (x y : Addr) :
    mult_to_bits_half (l := 64) .Signed .Signed x y .Low = x*y := by
  rw [lantern_node_layout.mult_signed_low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul,BitVec.toNat_ofNat,Nat.mod_mod]

def data : Touch → List DataAccess
  | .none => []
  | .read p => [⟨false,addr p,8⟩]
  | .write p => [⟨true,addr p,8⟩]

def observe (e : Env) (x : Tick) : Event := row e x.1 (low e) (data x.2)
def Prefix (e : Env) (s t : Final) (xs : List Tick) :=
  Segment e s.sail s.cpu t.sail t.cpu (xs.map (observe e))

theorem Prefix.join {s t r : Final} {xs ys : List Tick} (x : Prefix e s t xs) (y : Prefix e t r ys) :
    Prefix e s r (xs++ys) := by
  rw [Prefix,List.map_append]
  exact Segment.join x y

end Lantern.Proofs.RISCV64.BlockRoom
