import LanternProofs.RISCV64.GetAncestor.Segment


noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.GetAncestor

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

open Lantern.Reference.GetAncestor

open Lantern.Reference.Ancestor (Args argsList Shape)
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
  if g then [
    ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩,
    ⟨e.base + addr 2,low true e,[⟨true,low true e + addr 0,8⟩],none⟩,
    ⟨e.base + addr 4,low true e,[],none⟩,
    ⟨e.base + addr 8,low true e,[],some l.callee⟩] else [
    ⟨e.base + addr 0,e.cpu.reg 2,[],none⟩,
    ⟨e.base + addr 2,low false e,[⟨true,low false e + addr 48,8⟩],none⟩,
    ⟨e.base + addr 4,low false e,[⟨true,low false e + addr 40,8⟩],none⟩,
    ⟨e.base + addr 6,low false e,[⟨false,addr a.node,8⟩],none⟩,
    ⟨e.base + addr 8,low false e,[⟨false,addr a.slot,8⟩],none⟩,
    ⟨e.base + addr 10,low false e,[⟨true,low false e + addr 0,8⟩],none⟩,
    ⟨e.base + addr 12,low false e,[],none⟩,
    ⟨e.base + addr 14,low false e,[⟨true,low false e + addr 8,8⟩],none⟩,
    ⟨e.base + addr 16,low false e,[⟨true,low false e + addr 16,8⟩],none⟩,
    ⟨e.base + addr 18,low false e,[],none⟩,
    ⟨e.base + addr 20,low false e,[],none⟩,
    ⟨e.base + addr 22,low false e,[],none⟩,
    ⟨e.base + addr 24,low false e,[],none⟩,
    ⟨e.base + addr 28,low false e,[],some l.callee⟩]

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

end Lantern.Proofs.RISCV64.GetAncestor
