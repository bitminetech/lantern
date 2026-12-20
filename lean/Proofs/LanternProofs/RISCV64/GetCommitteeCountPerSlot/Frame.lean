import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Stack


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}

abbrev start (e : Setup) := e.layout.entry

structure Live (e : Setup) (u : SailMachine) (s : CPU) : Prop where
  code : Placed e.pr (deltas e.layout e.pr) ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u

structure Ready (e : Setup) (i : Nat) (u : SailMachine) (s : CPU) : Prop extends Live e u s where
  pc : s.pc = start e + addr i

theorem Ready.initial (h : Admitted e m a) : Ready e 0 e.sail e.cpu := by
  have ld : Loaded e.layout e.pr e.cpu := h.entry.imageRead
  refine ⟨⟨ld.count,h.entry.view,h.entry.board⟩,?_⟩
  rw [show addr 0 = 0#64 from rfl,BitVec.add_zero]
  exact h.entry.pc

theorem internal (h : Admitted e m a) (pc : s.pc = start e + addr i)
    (hi : i < length e.pr) : ¬callee e.layout s.pc := by
  have fit := h.layout.fit
  obtain ⟨_,_,_,x,y,z,k⟩ := h.layout
  have sz := extendsBody e.pr
  have a1 := Layout.atNat fit (by omega : e.layout.seedOffset < e.layout.size)
  have a2 := Layout.atNat fit (by omega : e.layout.keyOffset < e.layout.size)
  have a3 := Layout.atNat fit (by omega : e.layout.findOffset < e.layout.size)
  have a4 := Layout.atNat fit (by omega : e.layout.entryOffset < e.layout.size)
  have bf := bodyFit h
  unfold Fits at bf
  have nat : s.pc.toNat = e.layout.entry.toNat + i := by
    rw [pc,start,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [Layout.entry,a4] at nat
  unfold callee Layout.seed Layout.key Layout.find
  rintro (he|he|he) <;> rw [he] at nat <;> omega

def Segment (e : Setup) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, Walk e.layout v t mf sf tail →
    Walk e.layout u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

theorem Segment.join {xs ys : List Event} (x : Segment e u s v t xs) (y : Segment e v t w r ys) :
    Segment e u s w r (xs++ys) := by
  refine ⟨?_,x.2.trans y.2⟩
  intro mf sf tail rest
  rw [List.append_assoc]
  exact x.1 (y.1 rest)



def row (e : Setup) (i : Nat) (ds : List DataAccess) : Event :=
  ⟨start e + addr i,addr (frame e),ds,none⟩
def quiet (e : Setup) (i : Nat) := row e i []
def rwEvent (e : Setup) (i : Nat) (wr : Bool) (p n : Nat) := row e i [⟨wr,addr p,n⟩]

def Retired (u : SailMachine) (s : CPU) (width : Nat) (ins : instruction) :=
  ∃ v, (retireScalar width ins).run u = .ok true v ∧ ScalarBoard v ∧
    StateAgrees ramWindowPred v (cpuStep s ins) ∧ SystemRegistersAgree u v

theorem execute16 (ha : Admitted e m a) (h : Ready e i u s)
    (even : i%2 = 0) (lim : i+2 ≤ length e.pr) (room : i + 4 ≤ fetchExtent e.pr ∨ i % 4 = 2)
    (ins : instruction) (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = true)
    (dec : Dec16 e.pr (deltas e.layout e.pr) u i ins)
    (rt : Retired u s 2 ins) (nr : isRetInst ins = false)
    (eq : cpuStep s ins = t) (code : Placed e.pr (deltas e.layout e.pr) ramWindowPred (start e) t.mem)
    (x : Event) (obs : record s ins = x) :
    ∃ v, Live e v t ∧ Segment e u s v t [x] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step16 h.agree h.board h.code i even lim h.pc room ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step (internal ha h.pc (by omega)) step nr ag rest

theorem execute32 (ha : Admitted e m a) (h : Ready e i u s)
    (even : i%2 = 0) (lim : i+4 ≤ length e.pr)
    (ins : instruction) (wide : isRVC (half e.pr (deltas e.layout e.pr) i) = false)
    (dec : Dec32 e.pr (deltas e.layout e.pr) u i ins)
    (rt : Retired u s 4 ins) (nr : isRetInst ins = false)
    (eq : cpuStep s ins = t) (code : Placed e.pr (deltas e.layout e.pr) ramWindowPred (start e) t.mem)
    (x : Event) (obs : record s ins = x) :
    ∃ v, Live e v t ∧ Segment e u s v t [x] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step (internal ha h.pc (by omega)) step nr ag rest


end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
