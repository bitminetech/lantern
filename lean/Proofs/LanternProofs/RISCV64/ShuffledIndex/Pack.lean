import LanternProofs.RISCV64.lantern_node_db_envelope_put.Program
import LanternProofs.RISCV64.ShuffledIndex.Flip

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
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


variable {x : Nat}
def middle (e : Env) (x n p : Nat) := ((reduceEvents e ++ flipEvents e (p+n-x) n) ++
  largerEvents e x (candidate x n p)) ++ [quiet e 192,quiet e 196]

theorem chooseBucket (ha : admitted e m a) (h : Round e m a u s 156 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (bound : n ≤ 2^40) (hj : j < 256)
    (digest : u64At s.mem (low e+40) % n = p) :
    ∃ v t, Round e m a v t 200 x j ∧ Segment e u s v t (middle e x n p) ∧
      t.reg 5 = addr (packed j (position x n p)) ∧
      t.reg 20 = addr (candidate x n p) ∧ t.reg 22 = addr (position x n p) := by
  have hp : p < n := digest ▸ Nat.mod_lt _ (by omega)
  obtain ⟨_,_,h172,w1,z⟩ := reducePivot ha h cnt lt digest
  obtain ⟨_,_,h180,w2,v20⟩ := flipStep h172 cnt lt hp bound z
  obtain ⟨u192,s192,a192,w3,alt,pos⟩ := larger h180 lt bound v20
  have h192 := a192.toReady
  obtain ⟨u196,s196,h196,w192,z192⟩ := writeReg h192 (by decide) (by decide) (mask 5 22 (-256)) (by cases a.preset <;> decide) (decode192 a.preset _ h192.board)
    (lantern_node_db_envelope_put.retireANDI _ _ h192.agree h192.board 5 22 (-256)) rfl 5 (by decide) (s192.reg 22 &&& (-256#64)) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h192.pc,h192.sp,rfl,rfl⟩)
  obtain ⟨u200,s200,h200,w196,z196⟩ := writeReg h196 (by decide) (by decide) (alu 5 5 19 .OR) (by cases a.preset <;> decide) (decode196 a.preset _ h196.board)
    (lantern_validator_room.retireOr _ _ h196.agree h196.board 5 5 19) rfl 5 (by decide) (s196.reg 5 ||| s196.reg 19) rfl (by rfl) (ds := [])
    (Event.mk.injEq .. |>.mpr ⟨h196.pc,h196.sp,rfl,rfl⟩)
  have same : Same s192 s200 := (show Same s192 s192 from fun _ _ => rfl)
    |>.put z192 (by decide) |>.put z196 (by decide)
  refine ⟨_,_,a192.carry h200 (z196.mem.trans z192.mem) same.base,((w1.join w2).join w3).join (w192.join w196),
    ?_,(same _ (by decide)).trans alt,(same _ (by decide)).trans pos⟩
  rw [z196.value,z192.value,pos,z192.other _ (by decide),a192.number,
    packedValue (Nat.lt_of_lt_of_le (positionBound lt) bound) hj]

end Lantern.Proofs.RISCV64.ShuffledIndex
