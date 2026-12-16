import LanternProofs.RISCV64.BuilderPaymentQuorum.Frame
import LanternProofs.RISCV64.CheckpointBlock.Scale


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

theorem placed (h : Layout g e a l) (v : Valid g e m a) :
    RAMWindow e.base (len g+2) ∧ e.base.toNat % 4 = 0 ∧ Loaded g e l e.cpu :=
  h.placed ▸ v.placed

theorem imageReads (h : Layout g e a l) (v : Valid g e m a) :
    ∀ p, Within e.base.toNat (len g+2) p → e.canRead p 1 = true :=
  h.read ▸ v.imageRead

theorem byteIn {b : Addr} {len i : Nat} (win : RAMWindow b len) (hi : i < len) :
    Within b.toNat len (b + BitVec.ofNat 64 i) := by
  have := win.noWrap
  unfold Within
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem reloadText (h : Layout g e a l) (v : Valid g e m a)
    (same : ∀ p, image e p → s.mem p = e.cpu.mem p) : Loaded g e l s := by
  intro i hi
  obtain ⟨win,_,text⟩ := placed h v
  rw [same _ (by unfold image; rw [h.text]; exact byteIn ⟨win.1,by have := win.2; omega⟩ hi)]
  exact text i hi

def Segment (e : Env) (u : SailMachine) (s : CPU) (w : SailMachine) (t : CPU) (xs : List Event) :=
  ∀ ⦃z f ys⦄, Walk e.canRead w t z f ys → Walk e.canRead u s z f (xs ++ ys)

theorem Segment.join {xs ys : List Event} (x : Segment e u s w t xs) (y : Segment e w t z f ys) :
    Segment e u s z f (xs ++ ys) := by
  intro v g tr rest
  rw [List.append_assoc]
  exact x (y rest)

theorem Segment.one {i : instruction}
    (nc : _root_.Lantern.RISCV64.lantern_get_total_active_balance.isCall i = false) (nr : _root_.Lantern.RISCV64.lantern_get_total_active_balance.isRet i = false)
    (hs : stepScalar.run u = .ok (some i) w) (he : t = cpuStep s i)
    (ha : StateAgrees e.canRead w t) : Segment e u s w t [mkEvent s i] := by
  intro z f ys rest
  exact .next nr nc hs he ha rest


theorem cell (v : Valid g e m a) (d : Nat) (hd : d+8 ≤ depth g) (al : d%8 = 0) :
    RAMWindow (low g e + addr d) 8 ∧ (low g e + addr d).toNat % 8 = 0 ∧
    canReadSpan e.canRead (low g e + addr d) 8 = true := by
  have eq := (location (lowFit v) hd).1
  have hr := v.stackRAM
  refine ⟨?_,?_,canReadSpan_of (fun j hj => (v.stackPerm _ (cellIn v d hd j hj)).1)⟩
  · unfold RAMWindow
    rw [eq,loc,lowNat v]
    constructor <;> omega
  · rw [eq,loc]
    have := lowAligned v
    omega

theorem operand {p n : Nat} (v : Valid g e m a) (hf : Fits p n) (hw : 8 ≤ n)
    (ha : p % 8 = 0) (win : RAMWindow (addr p) n)
    (rd : ∀ q, Within p n q → Readable a q) :
    RAMWindow (addr p) 8 ∧ (addr p).toNat % 8 = 0 ∧ canReadSpan e.canRead (addr p) 8 = true := by
  refine ⟨⟨win.1,by have := win.2;omega⟩,?_,?_⟩
  · unfold Fits at hf
    rwa [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64)]
  · apply canReadSpan_of
    intro j hj
    apply v.readPerm
    apply rd
    unfold addr
    rw [← BitVec.ofNat_add]
    exact byte hf (Nat.le_refl p) (by omega) hj

theorem input {p n : Nat} (v : Valid g e m a) (fr : Frame g e m s.mem xs)
    (hf : Fits p n) (hw : 8 ≤ n) (rd : ∀ q, Within p n q → Readable a q) :
    read64Mem s.mem (addr p) = addr (u64At m p) := by
  have hp : Fits p 8 := by unfold Fits at *;omega
  apply BitVec.eq_of_toNat_eq
  rw [read64Mem_eq_u64At _ _ hp]
  have eq : u64At s.mem p = u64At m p := by
    exact word hf (Nat.le_refl p) (by omega) fun q w => fr.inputs v _ (rd q w)
  rw [← eq,← read64Mem_eq_u64At _ _ hp]
  simp [addr]

theorem advance {pc base : Addr} {j : Nat} (h : pc = base + addr j) (n : Nat) :
    pc + addr n = base + addr (j+n) := by rw [h,BitVec.add_assoc,← BitVec.ofNat_add]

end Lantern.Proofs.RISCV64.CheckpointBlock
