import LanternProofs.X86_64.MerkleBranch.Scalar4
import LanternProofs.X86_64.MerkleBranch.Advance

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root} {z : Memory}
structure Compare (e : Env) (a : Args) (z : Memory) (s : Cpu) (cur i n : Nat) : Prop where
  ready : Ready e a s i
  mem : s.mem.read = z
  node : s.regs.get .r15 = addr cur
  root : s.regs.get .r13 = addr a.root
  out : s.regs.get .r14 = addr a.out
  acc : s.regs.get .rax = fold z cur z a.root n

end Lantern.X86_64.MerkleBranch
