import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar7
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar8
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar9
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar0
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar1
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar2
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar3
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar4
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar5
import LanternProofs.X86_64.ProcessInactivityUpdates.Scalar6
import LanternProofs.GetBuilderWithdrawals

namespace Lantern.Proofs.X86_64.ProcessInactivityUpdates

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessInactivityUpdates
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


theorem readWord (fit : Fits p 8) {v : Nat} (val : u64At s.mem.read p = v) :
    s.mem.readSize .q (addr p) = addr v := by
  rw [readSize_q_eq_ofNat_u64At _ _ p (fun _ => rfl) fit,val]

theorem publish (frame : Frame e a s) (fit : Fits p 8)
    (wr : ∀ q, Within p 8 q → Writable a q)
    (lt : n < 2^64) (mem : t.mem = s.mem.writeSize .q (addr p) (addr n)) :
    Frame e a t ∧ HoldsU64 t.mem.read p n ∧ ∀ q, ¬Within p 8 q → t.mem.read q = s.mem.read q := by
  unfold Frame
  rw [mem]
  have same := writeSize_q_unchanged s.mem _ (addr n) fit
  have eq := readLE_write8 s.mem p (addr n) fit
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt] at eq
  exact ⟨fun q nw => (same q (fun z => nw (wr q z))).trans (frame q nw),⟨lt,eq⟩,same⟩



theorem readFlag (fit : Fits p 1) {v : Nat} (val : readLE s.mem.read p 1 = v) :
    Value.writeView .d (s.regs.get .rax) (Value.zext .b (s.mem.readSize .b (addr p))) = addr v := by
  have x := readN_toNat_eq_readLE s.mem s.mem.read _ 1 (fun _ => rfl) fit (by decide)
  have lt := Lantern.Proofs.X86_64.Helpers.Mem.readLE_lt s.mem.read p 1
  apply BitVec.eq_of_toNat_eq
  simp only [Value.writeView,Value.zext,Value.trunc,BitVec.toNat_and]
  change ((s.mem.readN (addr p) 1).toNat &&& (2^8-1)) &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,x,BitVec.toNat_ofNat]
  omega

end Lantern.Proofs.X86_64.ProcessInactivityUpdates
