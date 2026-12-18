import LanternProofs.X86_64.MerkleRoot.Safe

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem Call.good (ha : admitted e m a) (h : Call e a s t) : Good e a (obs s (front e)) := by
  apply localGood h.shallow h.access
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact sk ha true 0 (by decide)
  · rw [h.names];intro c hc;obtain rfl := List.mem_singleton.mp hc;exact .head _

theorem returnSafe (ha : admitted e m a) : Safe e a ⟨false,e.cpu.regs.get .rsp,8⟩ := by
  have top : e.cpu.regs.get .rsp = addr (low e+256) := by rw [lowAddr ha];exact (BitVec.ofNat_add _ _).symm
  rw [top];exact sk ha false 256 (by decide)

theorem prefixSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ prefixAcc e a, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,outputAcc,retAcc,restoreAcc,copyAcc,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha true 248 (by decide)
  · exact sk ha true 240 (by decide)
  · exact sk ha true 232 (by decide)
  · exact sk ha true 224 (by decide)
  · exact sk ha true 216 (by decide)
  · exact sk ha true 208 (by decide)
  · exact readPerm he.depthFit (fun _ h => .inr (.inr h))
  · exact readPerm he.indexFit he.indexRead
  · exact sk ha true 168 (by decide)
  · exact sk ha true 176 (by decide)
  · exact sk ha true 184 (by decide)
  · exact sk ha true 192 (by decide)

theorem copiesSafe (ha : admitted e m a) {x y : Nat} (l : Source e a x) (r : Source e a y) :
    ∀ z ∈ copyAcc e x y, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,outputAcc,retAcc,restoreAcc,copyAcc,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fromSource ha l 0 (by decide)
  · exact sk ha true 64 (by decide)
  · exact fromSource ha r 0 (by decide)
  · exact sk ha true 96 (by decide)
  · exact fromSource ha l 8 (by decide)
  · exact sk ha true 72 (by decide)
  · exact fromSource ha r 8 (by decide)
  · exact sk ha true 104 (by decide)
  · exact fromSource ha l 16 (by decide)
  · exact sk ha true 80 (by decide)
  · exact fromSource ha r 16 (by decide)
  · exact sk ha true 112 (by decide)
  · exact fromSource ha l 24 (by decide)
  · exact sk ha true 88 (by decide)
  · exact fromSource ha r 24 (by decide)
  · exact sk ha true 120 (by decide)
  · exact sk ha true 128 (by decide)

theorem postSafe (ha : admitted e m a) (he : Entry m a) :
    ∀ z ∈ outputAcc e a, Safe e a z := by
  intro z hx
  simp only [outputAcc,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 136 (by decide)
  · exact writePerm he 0 (by decide)
  · exact sk ha false 144 (by decide)
  · exact writePerm he 8 (by decide)
  · exact sk ha false 152 (by decide)
  · exact writePerm he 16 (by decide)
  · exact sk ha false 160 (by decide)
  · exact writePerm he 24 (by decide)

theorem retSafe (ha : admitted e m a) :
    ∀ z ∈ retAcc e, Safe e a z := by
  intro z hx
  simp only [prefixAcc,savedAcc,outputAcc,retAcc,restoreAcc,copyAcc,
    List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sk ha false 208 (by decide)
  · exact sk ha false 216 (by decide)
  · exact sk ha false 224 (by decide)
  · exact sk ha false 232 (by decide)
  · exact sk ha false 240 (by decide)
  · exact sk ha false 248 (by decide)
  · exact returnSafe ha

end Lantern.X86_64.MerkleRoot
