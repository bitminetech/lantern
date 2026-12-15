import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Loop

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.AppDbRecord


theorem addImm {i : Fin 20} (pos : At e b s i.val) (rd rs : Reg) (v : BitVec 12)
    (op : atIns i.val = addi rd rs v) (dead : ¬kept rd) (value : Addr)
    (eq : get s rs + v.signExtend 64 = value) :
    ∃ n, At e n (aluCpu s rd value) (i.val+1) ∧
      Fragment e b s n (aluCpu s rd value) [quietEvent e i.val] := by
  refine liftALU pos (by rw [op];exact retireAddi _ _ pos.core.agrees pos.core.board ..)
    (by rw [op];rfl) (by rw [op];rfl) rd value dead ?_
  rw [op,← eq];rfl


theorem recordWindow (ha : admitted e ref a) (ok : a.stop ≤ a.bytes) :
    RAMWindow (addr a.base) 80 := by
  rw [Args.base,show addr (a.segment+a.offset) = addr a.segment + addr a.offset from BitVec.ofNat_add ..]
  exact ha.2.2.2.2.offset ok

theorem baseAligned (he : Entry ref a) : a.base % 8 = 0 := by
  rw [Args.base,Nat.add_mod,he.segmentAligned,he.aligned]

theorem recordFit (he : Entry ref a) (ok : a.stop ≤ a.bytes) {d : Nat} (hd : d+8 ≤ 80) :
    Fits (a.base+d) 8 := by
  have := he.segmentFits
  unfold Args.base
  unfold Fits at *
  unfold Args.stop at ok
  omega

end Lantern.Proofs.RISCV64.lantern_app_db_record
