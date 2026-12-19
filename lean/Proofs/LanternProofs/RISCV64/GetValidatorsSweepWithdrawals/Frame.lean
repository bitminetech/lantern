import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode29
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode30
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode31
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode32
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode19
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode20
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode21
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode22
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode23
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode24
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode25
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode26
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode27
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode28
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode10
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode11
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode12
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode13
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode14
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode15
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode16
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode17
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode18
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode0
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode1
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode2
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode3
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode4
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode5
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode6
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode7
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode8
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Decode9
import LanternProofs.ForkDataRoot
import LanternProofs.RISCV64.ActivationChurn.Control
import LanternProofs.RISCV64.GetValidatorsSweepWithdrawals.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetValidatorsSweepWithdrawals
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

abbrev start (e : Env) := e.base
abbrev cpuStep := ForkDataRoot.cpuStep
abbrev event := ForkDataRoot.event
def effect (s : CPU) : instruction → CPU
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.OR)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x ||| s.reg y)
  | .Make_instruction_L (.LOAD (off,.Regidx src,.Regidx dst,true,1)) =>
      cpuPut (cpuAdvance s 4) dst ((s.mem (s.reg src + off.signExtend 64)).zeroExtend 64)
  | .Make_instruction_S (.STORE (off,.Regidx src,.Regidx dst,1)) =>
      {cpuAdvance s 4 with mem := writeMem1 s.mem (s.reg dst + off.signExtend 64) ((s.reg src).setWidth 8)}
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg y)
  | i => cpuStep s i

inductive Walk :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {i : instruction} :
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = true →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk m s m' (effect s i) [event s i]
  | step {m m' mf : SailMachine} {s sf : CPU} {i : instruction} {evs : List Event} :
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = false →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk m' (effect s i) mf sf evs →
      Walk m s mf sf (event s i :: evs)


theorem Walk.unique {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : Walk m s mf1 sf1 evs1)
    (w2 : Walk m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last r ending _ _ =>
    cases w2 with
    | last r' _ _ _ => rw [r] at r'; cases r'; exact ⟨rfl, rfl, rfl⟩
    | step r' continuing _ _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
  | step r continuing _ _ _ ih =>
    cases w2 with
    | last r' ending _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
    | step r' _ _ _ rest =>
      rw [r] at r'
      cases r'
      obtain ⟨hm, hs, htrace⟩ := ih rest
      exact ⟨hm, hs, by rw [htrace]⟩


structure fixed (e : Env) (pr : Mode) : Prop where
  offset : e.entryOffset = 0
  text : e.textBytes = 652
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  code : e.imageRead = Placed pr ramWindowPred (start e) e.cpu.mem
  read : e.canRead = ramWindowPred
  exec : e.execRun = Walk

def admitted (e : Env) (m : Reference.Memory) (a : Args) :=
  fixed e a.mode ∧ Admissible (argsList a) 0 (Readable a) (Writable a) e m

structure Live (e : Env) (pr : Mode) (u : SailMachine) (s : CPU) : Prop where
  code : Placed pr ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u


def atSP (e : Env) (_i : Nat) := e.cpu.reg 2

structure Ready (e : Env) (pr : Mode) (i : Nat) (u : SailMachine) (s : CPU)
    : Prop extends Live e pr u s where
  pc : s.pc = start e + addr i
  sp : s.reg 2 = atSP e i

theorem Ready.initial (h : admitted e m a) : Ready e a.mode 0 e.sail e.cpu := by
  exact ⟨⟨h.1.code.mp h.2.imageRead,h.1.view.mp h.2.view,h.1.board.mp h.2.board⟩,
    by rw [h.2.pc,h.1.offset,BitVec.add_zero],rfl⟩


def Segment (_e : Env) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, Walk v t mf sf tail →
    Walk u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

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


theorem execute (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 652)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : effect s ins = t) (code : Placed pr ramWindowPred (start e) t.mem)
    (x : Event) (obs : event s ins = x) :
    ∃ v, Live e pr v t ∧ Segment e u s v t [x] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step step nr sys ag rest


open StateCopySize (putOther putSelf advanceAt)
open ForkDataRoot (Put)
open Lantern.Reference.ForkDataRoot (Wrote)

theorem writeReg (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 652)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (d : Reg) (ok : d ≠ 0) (x : Addr) (eq : effect s ins = cpuPut (cpuAdvance s 4) d x)
    (sp : if d = 2 then x = atSP e (i+4) else atSP e i = atSP e (i+4))
    {ds : List DataAccess} (obs : event s ins = row e i ds) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [row e i ds] ∧ Put s t d x := by
  obtain ⟨v,l,w⟩ := execute h even lim ins wide dec rt nr eq (by rw [cpuPut_mem];exact h.code) _ obs
  refine ⟨_,_,⟨l,by rw [cpuPut_pc];exact advanceAt h.pc 4,?_⟩,w,
    putSelf _ _ _ _ ok,fun _ hn => putOther _ _ _ _ _ hn, cpuPut_mem ..⟩
  split at sp
  · subst d; exact (putSelf _ _ _ _ (by decide : (2 : Reg) ≠ 0)).trans sp
  · exact (putOther _ _ _ _ _ (Ne.symm ‹d ≠ 2›)).trans (h.sp.trans sp)

theorem span (fit : Fits p n) (can : ∀ q, Within p n q → ramWindowPred q 1 = true) (hn : 0 < n)
    (al : p%n = 0) {x : Addr} (ptr : x = addr p) :
    RAMWindow x n ∧ x.toNat % n = 0 ∧ canReadSpan ramWindowPred x n = true := by
  subst x
  refine ⟨lantern_sha256_at.readWindow fit hn can,?_,?_⟩
  · unfold Fits at fit
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : p < 2^64),al]
  · apply bytePermissions
    intro j hj
    rw [← BitVec.ofNat_add]
    exact can _ (lantern_sha256_at.addrWithin _ _ _ fit hj)


theorem putWord (ha : admitted e m a)
    (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 652)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : effect s ins = {cpuAdvance s 4 with mem := b})
    (g : ∀ q, Within p n q → ¬image e q) (store : Wrote s.mem b p n k)
    (obs : event s ins = rwEvent e i true p n) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i true p n] ∧
      (∀ d, t.reg d = s.reg d) ∧ Wrote s.mem t.mem p n k := by
  have code : Placed pr ramWindowPred (start e) b := by
    refine ⟨h.code.window,h.code.aligned,fun j hj => ?_,h.code.mapped⟩
    have im : image e (start e + addr j) := by
      apply lantern_sha256_at.callerOffsetWithin e (ha.1.placed.mp ha.2.placed)
      rw [ha.1.text];exact hj
    exact (store.frame _ (fun hw => g _ hw im)).trans (h.code.loaded j hj)

  obtain ⟨v,l,w⟩ := execute h even (by omega) _ wide dec rt nr eq code _ obs
  exact ⟨_,_,⟨l,advanceAt h.pc 4,h.sp⟩,w,fun _ => rfl,store⟩


theorem load8 (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 652)
    (d : Reg) (hd : d ≠ 0 ∧ d ≠ 2) (rs : Reg) (imm : BitVec 12)
    (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i (readAt d rs imm))
    (p : Nat) (fit : Fits p 8) (al : p%8 = 0) (can : ∀ q, Within p 8 q → ramWindowPred q 1 = true)
    (ptr : s.reg rs + imm.signExtend 64 = addr p) :
    ∃ v t, Ready e pr (i+4) v t ∧ Segment e u s v t [rwEvent e i false p 8] ∧
      Put s t d (addr (readLE s.mem p 8)) := by
  obtain ⟨win,aligned,perm⟩ := span fit can (by decide) al ptr
  have rt : Retired u s (readAt d rs imm) :=
    lantern_node_aggregate.retire_load_8 u s h.agree h.board 4 rs d imm win aligned perm
  apply writeReg h even (by omega) _ wide dec rt rfl d hd.1 _ _
  · rw [ite_eq_right hd.2];rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun q => [DataAccess.mk false q 8]) ptr,rfl⟩

  · change cpuPut (cpuAdvance s 4) d (read64Mem s.mem (s.reg rs + imm.signExtend 64)) = _
    rw [ptr,read64Mem_eq_ofNat_u64At _ _ fit];rfl


def Held (e : Env) (s : CPU) := ∀ r ∈ (1 :: lp64dPreservedRegs), r ≠ 2 →
  s.reg (BitVec.ofNat 5 r) = e.cpu.reg (BitVec.ofNat 5 r)
def Guard (d : Reg) := ∀ r ∈ (1 :: lp64dPreservedRegs), r ≠ 2 → BitVec.ofNat 5 r ≠ d
theorem Held.put {d : Reg} {x : Addr} (h : Held e s) (z : ForkDataRoot.Put s t d x)
    (ne : Guard d) : Held e t :=
  fun j hj nj => (z.other _ (ne j hj nj)).trans (h j hj nj)

end Lantern.Proofs.RISCV64.GetValidatorsSweepWithdrawals
