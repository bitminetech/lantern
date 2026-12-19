import LanternProofs.AddValidatorToRegistry.Finish
import LanternProofs.X86_64.AddValidatorToRegistry.Branches

namespace Lantern.Proofs.X86_64.AddValidatorToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddValidatorToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Proofs.AddBuilderToRegistry (first diff)
open Lantern.Reference.ForkDataRoot (Wrote)
theorem zeroByte (h : Ready e a s i) (loc : Place a p 1)
    (mem : t.mem = s.mem.writeSize .b (addr p) 0) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read p 1 0 := by
  rw [Frame,mem]
  have same (q : Val) (nq : ¬Within p 1 q) :
      (s.mem.writeSize .b (addr p) 0).read q = s.mem.read q := by
    simp only [Mem.writeSize,Mem.writeN,Size.bytes]
    exact Mem.read_write_ne _ _ _ _ (diff loc.fit nq)
  refine ⟨fun q w => (same q (fun z => w (loc.wr q z))).trans (h.frame q w),?_,same⟩
  simp [readLE,byteAt,Mem.writeSize,Mem.writeN,Size.bytes,Mem.read_write_same]

end Lantern.Proofs.X86_64.AddValidatorToRegistry
