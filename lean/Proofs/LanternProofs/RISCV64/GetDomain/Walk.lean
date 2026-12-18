import LanternProofs.RISCV64.GetDomain.Decode0
import LanternProofs.RISCV64.GetDomain.Decode1

noncomputable section
namespace Lantern.Proofs.RISCV64.GetDomain

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}

open ComputeDomain (Walk effect observe)
def start (e : Env) : Addr := e.base + addr 336
def sub (e : Env) (v : SailMachine) (t : CPU) : Env :=
  { e with
    sail := v, cpu := t, entryOffset := 192, board := ScalarBoard v,
    view := StateAgrees ramWindowPred v t, imageRead := CodeLoaded e.base e.textBytes t.mem ∧
      ForkDataRoot.Placed ramWindowPred (ForkDataRoot.start e) t.mem ∧
      ComputeDomain.Placed ramWindowPred (ComputeDomain.start e) t.mem }

structure fixed (e : Env) : Prop where
  offset : e.entryOffset = 336
  space : 372 ≤ shaOffset e.textBytes
  aligned : shaOffset e.textBytes % 8 = 0
  disp : 38#64 + lantern_sha256_at.callDisp e.textBytes = addr (shaOffset e.textBytes)
  base : e.base.toNat % 8 = 0
  names : e.calleeName = (fun p => if p == shaAddress e then "crypto_sha256" else if p == ForkDataRoot.start e then "lantern_compute_fork_data_root" else "")
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  code : e.imageRead = (CodeLoaded e.base e.textBytes e.cpu.mem ∧
    ForkDataRoot.Placed ramWindowPred (ForkDataRoot.start e) e.cpu.mem ∧
    ComputeDomain.Placed ramWindowPred (ComputeDomain.start e) e.cpu.mem ∧
    Placed ramWindowPred (start e) e.cpu.mem)
  read : e.canRead = ramWindowPred
  write : e.canWrite = ramWindowPred
  exec : e.execRun = Walk e.base (shaAddress e) e.textBytes

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  fixed e ∧ Admissible (argsList a) 560 (Readable a) (Writable a) e m

def machine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList fixed with
    returned := fun e f => Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail }

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  9 + ComputeDomain.stepBound m (child m a)

structure Live (e : Env) (u : SailMachine) (s : CPU) : Prop where
  code : Placed ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u

def atSP (e : Env) (_ : Nat) := e.cpu.reg 2

structure Ready (e : Env) (i : Nat) (u : SailMachine) (s : CPU)
    : Prop extends Live e u s where
  pc : s.pc = start e + addr i
  sp : s.reg 2 = atSP e i

theorem Ready.initial (h : admitted e m a) : Ready e 0 e.sail e.cpu := by
  exact ⟨⟨(h.1.code.mp h.2.imageRead).2.2.2,h.1.view.mp h.2.view,h.1.board.mp h.2.board⟩,
    by rw [h.2.pc,h.1.offset,BitVec.add_zero];rfl,rfl⟩

theorem Ready.away (h : Ready e i u s) (hi : i+4 ≤ 36) : s.pc ≠ e.base + addr 64 := by
  rw [h.pc,start,BitVec.add_assoc,← BitVec.ofNat_add]
  intro eq
  have z : addr (336 + i) = addr 64 := by bv_omega
  have := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change 336 + i = 64 at this
  omega

def Segment (e : Env) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, Walk e.base (shaAddress e) e.textBytes v t mf sf tail →
    Walk e.base (shaAddress e) e.textBytes u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

theorem Segment.join {xs ys : List Event} (x : Segment e u s v t xs) (y : Segment e v t w r ys) :
    Segment e u s w r (xs++ys) := by
  refine ⟨?_,x.2.trans y.2⟩
  intro mf sf tail rest
  rw [List.append_assoc]
  exact x.1 (y.1 rest)


def row (e : Env) (i : Nat) (ds : List DataAccess) : Event :=
  ⟨start e + addr i,atSP e i,ds,none⟩
def quiet (e : Env) (i : Nat) := row e i []
def rwEvent (e : Env) (i : Nat) (wr : Bool) (p n : Nat) := row e i [⟨wr,addr p,n⟩]

def Retired (u : SailMachine) (s : CPU) (ins : instruction) :=
  ∃ v, (retireScalar 4 ins).run u = .ok true v ∧ ScalarBoard v ∧
    StateAgrees ramWindowPred v (effect s ins) ∧ SystemRegistersAgree u v


theorem execute (h : Ready e i u s) (even : i%2 = 0) (lim : i+4 ≤ 36)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : effect s ins = t) (code : Placed ramWindowPred (start e) t.mem)
    (x : Event) (obs : observe s ins = x) :
    ∃ v, Live e v t ∧ Segment e u s v t [x] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step (h.away lim) step nr sys ag rest

end Lantern.Proofs.RISCV64.GetDomain
