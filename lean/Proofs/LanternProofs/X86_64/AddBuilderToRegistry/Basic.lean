import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar0
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar1
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar2
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar3
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar4
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar5
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar6
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar7
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar8
import LanternProofs.X86_64.AddBuilderToRegistry.Scalar9

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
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



open Lantern.Reference.ForkDataRoot (Wrote)

theorem publishByte (frame : Frame e a s) (fit : Fits p 1)
    (wr : ∀ q, Within p 1 q → Writable a q)
    (lt : n < 256) (mem : t.mem = s.mem.writeSize .b (addr p) (addr n)) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read p 1 n := by
  have same (q : Reference.Address) (h : ¬Within p 1 q) : t.mem.read q = s.mem.read q := by
    rw [mem]
    simp [Mem.writeSize,Mem.writeN,Size.bytes,Mem.read_write_ne _ _ _ _ (diff fit h)]
  refine ⟨fun q nw => (same q (fun z => nw (wr q z))).trans (frame q nw),?_,same⟩
  apply written lt
  rw [mem]
  simp [Mem.writeSize,Mem.writeN,Size.bytes,Mem.read_write_same]

end Lantern.Proofs.X86_64.AddBuilderToRegistry
