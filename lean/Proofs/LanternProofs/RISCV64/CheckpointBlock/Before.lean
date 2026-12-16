import LanternProofs.RISCV64.CheckpointBlock.Segment


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.CheckpointBlock

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.CheckpointBlock

open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
open Lantern.Reference.Ancestor (index target)
set_option maxRecDepth 120000


open _root_.Lantern.Proofs.RISCV64.BuilderPaymentQuorum (cpuPut_reg_ne cpuPut_reg_eq canReadSpan_of Saved regKept)
variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
  {u w z : SailMachine} {s t f : CPU} {xs : List (Nat × Addr)}


theorem Frame.loaded (h : Layout g e a l) (v : Valid g e m a) (fr : Frame g e m s.mem xs) :
    Loaded g e l s := reloadText h v fun p hp =>
  (fr.outside _ (fun st => (v.stackApart p st).1 hp)).trans (v.memory _).symm

def preLog (g : Bool) (e : Env) (a : Args) (l : Site) : List Event :=
  [
    ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩,
    ⟨e.base + addr 2,low g e,[⟨true,low g e + addr 16,8⟩],none⟩,
    ⟨e.base + addr 4,low g e,[⟨false,addr a.slot,8⟩],none⟩,
    ⟨e.base + addr 6,low g e,[],none⟩,
    ⟨e.base + addr 10,low g e,[],none⟩,
    ⟨e.base + addr 12,low g e,[],none⟩,
    ⟨e.base + addr 14,low g e,[⟨true,low g e + addr 0,8⟩],none⟩,
    ⟨e.base + addr 16,low g e,[],none⟩,
    ⟨e.base + addr 18,low g e,[],none⟩,
    ⟨e.base + addr 22,low g e,[],some l.callee⟩]
def early (g : Bool) (e : Env) (a : Args) : List Event :=
  [
    ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩,
    ⟨e.base + addr 2,low g e,[⟨true,low g e + addr 16,8⟩],none⟩,
    ⟨e.base + addr 4,low g e,[⟨false,addr a.slot,8⟩],none⟩,
    ⟨e.base + addr 6,low g e,[],none⟩,
    ⟨e.base + addr 10,low g e,[],none⟩,
    ⟨e.base + addr 32,low g e,[],none⟩]

structure Bad (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = e.base + addr 34
  sp : s.reg 2#5 = low g e
  kept : Saved e s
  status : s.reg 10#5 = 4
  cells : Frame g e m s.mem (saved e)
  lift : ∀ {z f ys}, Walk e.canRead u s z f ys →
    Walk e.canRead e.sail e.cpu z f (early g e a ++ ys)

structure Pre (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args)
    (l : Site) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  view : StateAgrees e.canRead u s
  pc : s.pc = l.callee
  sp : s.reg 2#5 = low g e
  kept : Saved e s
  ra : s.reg 1#5 = e.base + addr (site g+8)
  store : s.reg 10#5 = addr a.store
  node : s.reg 11#5 = addr (inner a (tmp g e)).node
  slot : s.reg 12#5 = addr (inner a (tmp g e)).slot
  out : s.reg 13#5 = addr (inner a (tmp g e)).out
  cells : Frame g e m s.mem (packed g e m a)
  lift : ∀ {w t z f es ys}, Ancestor.SailWalk e.canRead u s w t es →
    Walk e.canRead w t z f ys → Walk e.canRead e.sail e.cpu z f (preLog g e a l ++ (es ++ ys))

theorem keep14 (saved : Saved e s)
    (eq : ∀ x, x ≠ 0#5 → x ≠ 14#5 → t.reg x = s.reg x) : Saved e t := by
  intro i hi ne
  have valid : BitVec.ofNat 5 i ≠ 0#5 ∧ BitVec.ofNat 5 i ≠ 14#5 := by
    simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    constructor <;> intro bad <;> have := congrArg BitVec.toNat bad <;>
      simp only [BitVec.toNat_ofNat] at this <;> omega
  rw [eq _ valid.1 valid.2,saved i hi ne]

end Lantern.Proofs.RISCV64.CheckpointBlock
