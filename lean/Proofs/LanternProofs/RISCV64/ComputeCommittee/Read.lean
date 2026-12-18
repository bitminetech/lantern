import LanternProofs.RISCV64.ComputeCommittee.Branch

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

abbrev Guard (j : Reg) := j = 3 ∨ j = 4 ∨ j = 8 ∨ j = 27
def Held (e : Env) (s : CPU) := ∀ j, Guard j → s.reg j = e.cpu.reg j

theorem Held.put {d : Reg} {x : Addr} (h : Held e s) (z : ForkDataRoot.Put s t d x)
    (ne : ¬Guard d) : Held e t :=
  fun j hj => (z.other j (by intro eq;subst j;contradiction)).trans (h j hj)

def Original (e : Env) (m b : Reference.Memory) :=
  ∀ q, ¬stack e q → b q = m q

theorem readRam (ha : admitted e m a) {q : Addr} (h : Readable a q) : ramWindowPred q 1 = true := by
  rw [← ha.1.read]; exact ha.2.readPerm q h

theorem Original.input (ha : admitted e m a) {b : Reference.Memory} (h : Original e m b)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Readable a q) : u64At b p = u64At m p :=
  wordEq fit fun q hq => h q fun stack => (ha.2.stackApart q stack).2.1 (rd q hq)


variable {x : Nat}

end Lantern.Proofs.RISCV64.ComputeCommittee
