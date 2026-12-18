import LanternProofs.RISCV64.ShuffledIndex.Guard
import LanternProofs.RISCV64.ShuffledIndex.Decode2
import LanternProofs.RISCV64.ShuffledIndex.Decode3

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledIndex

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 400000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}

abbrev Keep (d : Reg) := Guard d ∨ d = 9 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22
def Same (s t : CPU) := ∀ d, Keep d → t.reg d = s.reg d

theorem Same.put {d : Reg} {x : Addr} (h : Same s t) (z : ForkDataRoot.Put t r d x)
    (ne : ¬Keep d) : Same s r :=
  fun j hj => (z.other j (by intro eq;subst j;contradiction)).trans (h j hj)
theorem Same.regs (h : Same s t) (z : ∀ j, r.reg j = t.reg j) : Same s r :=
  fun j hj => (z j).trans (h j hj)


variable {x : Nat}
structure Round (e : Env) (m : Reference.Memory) (a : Args) (u : SailMachine) (s : CPU)
    (i x j : Nat) : Prop extends Base e m a u s i x where
  number : s.reg 19 = addr j
  seed : seedAt s.mem (low e) = seedAt m a.seed

theorem Round.carry (h : Round e m a u s i x j) (ht : Ready e a.preset k v t)
    (mem : t.mem = s.mem) (regs : ∀ d, Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21 ∨ d = 19 → t.reg d = s.reg d) :
    Round e m a v t k x j :=
  ⟨h.toBase.carry ht mem (fun d hd => regs d (by tauto)),(regs 19 (by decide)).trans h.number,mem.symm ▸ h.seed⟩

theorem Same.base (h : Same s t) (d) (hd : Guard d ∨ d = 9 ∨ d = 18 ∨ d = 21 ∨ d = 19) : t.reg d = s.reg d :=
  h d (by unfold Keep;tauto)

end Lantern.Proofs.RISCV64.ShuffledIndex
