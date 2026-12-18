import LanternProofs.ConsolidationCall
import LanternProofs.RISCV64.ActivationChurn.Control
import LanternProofs.RISCV64.ConsolidationUpdate.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.ConsolidationUpdate

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ChurnUpdate
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.ChurnUpdate

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Mode}

def later (a : Args) := decide (a.fork = Fork.gloas)
def mode (a : Args) : Mode := ⟨a.preset,later a⟩
abbrev start (e : Env) : Addr := e.base
def low (e : Env) := (e.cpu.reg 2).toNat - 64
def tmp (e : Env) := low e + 32
def atChild (base pc : Addr) := pc = base + addr 240 ∨ pc = base + addr 240

def effect (s : CPU) : instruction → CPU
  | .Make_instruction_J (.JALR (imm,.Regidx x,.Regidx 1)) =>
      cpuPut {s with pc := (s.reg x + imm.signExtend 64) &&& ~~~(1#64)} 1 (cpuAdvance s 4).pc
  | .Make_instruction_I (.ITYPE (v, .Regidx x, .Regidx d, .SLTIU)) =>
      cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < (v.signExtend 64).toNat then 1 else 0)
  | .Make_instruction_I (.ITYPE (v, .Regidx x, .Regidx d, .ANDI)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x &&& v.signExtend 64)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.XOR)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x ^^^ s.reg y)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SUB)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x - s.reg y)
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SRL)) =>
      cpuPut (cpuAdvance s 4) d (s.reg x >>> ((s.reg y).toNat % 64))
  | .Make_instruction_R (.REM (.Regidx y,.Regidx x,.Regidx d,true)) =>
      cpuPut (cpuAdvance s 4) d (addr ((s.reg x).toNat % (s.reg y).toNat))
  | .Make_instruction_L (.LOAD (imm,.Regidx x,.Regidx d,true,1)) =>
      cpuPut (cpuAdvance s 4) d ((s.mem (s.reg x + imm.signExtend 64)).zeroExtend 64)
  | .Make_instruction_D (.DIV (.Regidx y,.Regidx x,.Regidx d,true)) =>
      cpuPut (cpuAdvance s 4) d (addr ((s.reg x).toNat / (s.reg y).toNat))
  | .Make_instruction_M (.MUL (.Regidx y,.Regidx x,.Regidx d,op)) =>
      cpuPut (cpuAdvance s 4) d (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
        (s.reg x) (s.reg y) op.result_part)
  | i => cpuStep s i

def observe (s : CPU) : instruction → Event
  | .Make_instruction_J (.JALR (imm,.Regidx x,.Regidx 1)) =>
      ⟨s.pc,s.reg 2,[],some ((s.reg x + imm.signExtend 64) &&& ~~~(1#64))⟩
  | i => event s i

inductive Walk (eBase : Addr) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {i : instruction} :
      ¬atChild eBase s.pc →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = true →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk eBase m s m' (effect s i) [observe s i]
  | step {m m' mf : SailMachine} {s sf : CPU} {i : instruction} {evs : List Event} :
      ¬atChild eBase s.pc →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = false →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk eBase m' (effect s i) mf sf evs →
      Walk eBase m s mf sf (observe s i :: evs)


  | call {m m' mf : SailMachine} {s t sf : CPU} {es evs : List Event} :
      atChild eBase s.pc →
      Lantern.Proofs.RISCV64.BalanceChurn.SailDWalk ramWindowPred 0 m s m' t es →
      Walk eBase m' t mf sf evs →
      Walk eBase m s mf sf (es ++ evs)

theorem Walk.unique {eBase : Addr} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : Walk eBase m s mf1 sf1 evs1)
    (w2 : Walk eBase m s mf2 sf2 evs2) :
    mf1 = mf2 ∧ sf1 = sf2 ∧ evs1 = evs2 := by
  induction w1 generalizing mf2 sf2 evs2 with
  | last n r ending _ _ =>
    cases w2 with
    | last _ r' _ _ _ => rw [r] at r'; cases r'; exact ⟨rfl, rfl, rfl⟩
    | step _ r' continuing _ _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
    | call h _ _ => exact absurd h n
  | step n r continuing _ _ _ ih =>
    cases w2 with
    | last _ r' ending _ _ =>
      rw [r] at r'
      cases r'
      rw [ending] at continuing
      contradiction
    | step _ r' _ _ _ rest =>
      rw [r] at r'
      cases r'
      obtain ⟨hm, hs, htrace⟩ := ih rest
      exact ⟨hm, hs, by rw [htrace]⟩
    | call h _ _ => exact absurd h n


  | call h run _ ih =>
    cases w2 with
    | last n _ _ _ _ => exact absurd h n
    | step n _ _ _ _ _ => exact absurd h n
    | call _ run' rest =>
      obtain ⟨rfl,rfl,rfl⟩ := _root_.Lantern.RISCV64.lantern_get_total_active_balance.SailDWalk.unique run run'
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩


structure fixed (e : Env) (pr : Mode) : Prop where
  offset : e.entryOffset = 0
  text : e.textBytes = (if pr.later then 306 else 296)
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  code : e.imageRead = Placed pr ramWindowPred (start e) e.cpu.mem
  read : e.canRead = ramWindowPred
  exec : e.execRun = Walk e.base

def admitted (e : Env) (m : Reference.Memory) (a : Args) :=
  fixed e (mode a) ∧ Admissible (argsList a) 288 (readable a) (writable .consolidation a) e m

structure Live (e : Env) (pr : Mode) (u : SailMachine) (s : CPU) : Prop where
  code : Placed pr ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u

def atSP (e : Env) (i : Nat) := if i = 0 ∨ i = 232 then e.cpu.reg 2 else addr (low e)

structure Ready (e : Env) (pr : Mode) (i : Nat) (u : SailMachine) (s : CPU)
    : Prop extends Live e pr u s where
  pc : s.pc = start e + addr i
  sp : s.reg 2 = atSP e i

theorem Ready.initial (h : admitted e m a) : Ready e (mode a) 0 e.sail e.cpu := by
  exact ⟨⟨h.1.code.mp h.2.imageRead,h.1.view.mp h.2.view,h.1.board.mp h.2.board⟩,
    by rw [h.2.pc,h.1.offset,BitVec.add_zero],rfl⟩


theorem Ready.away (h : Ready e pr i u s) (hi : i+4 ≤ 236) : ¬atChild e.base s.pc := by
  rw [h.pc]
  have small : (addr i).toNat = i := Nat.mod_eq_of_lt (by omega)
  unfold atChild start
  bv_omega

def Segment (e : Env) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (es : List Event) :=
  (∀ ⦃mf sf tail⦄, Walk e.base v t mf sf tail →
    Walk e.base u s mf sf (es++tail)) ∧ SystemRegistersAgree u v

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


theorem execute (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 236)
    (ins : instruction) (wide : isRVC (half pr i) = false) (dec : Dec32 pr u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : effect s ins = t) (code : Placed pr ramWindowPred (start e) t.mem)
    (x : Event) (obs : observe s ins = x) :
    ∃ v, Live e pr v t ∧ Segment e u s v t [x] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd⟩,?_,sys⟩
  intro mf sf tail rest
  rw [← obs]
  exact .step (h.away lim) step nr sys ag rest


end Lantern.Proofs.RISCV64.ConsolidationUpdate
