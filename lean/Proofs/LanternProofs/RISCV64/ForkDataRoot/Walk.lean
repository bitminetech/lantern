import LanternProofs.RISCV64.ForkDataRoot.Program

noncomputable section
namespace Lantern.Proofs.RISCV64.ForkDataRoot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ForkDataRoot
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
inductive Walk (eBase shaBase : Addr) (textSize : Nat) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {i : instruction} :
      s.pc ≠ eBase →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = true →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (cpuStep s i) →
      Walk eBase shaBase textSize m s m' (cpuStep s i) [event s i]
  | step {m m' mf : SailMachine} {s sf : CPU} {i : instruction} {evs : List Event} :
      s.pc ≠ eBase →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = false →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (cpuStep s i) →
      Walk eBase shaBase textSize m' (cpuStep s i) mf sf evs →
      Walk eBase shaBase textSize m s mf sf (event s i :: evs)

  | tail {m mf : SailMachine} {s sf : CPU} {evs : List Event} :
      s.pc = eBase →
      lantern_sha256_at.SailWalk eBase shaBase textSize m s mf sf evs →
      Walk eBase shaBase textSize m s mf sf evs

theorem Walk.platform {eBase shaBase : Addr} {t : Nat} {m mf : SailMachine}
    {s sf : CPU} {evs : List Event} (run : Walk eBase shaBase t m s mf sf evs) :
    SystemRegistersAgree m mf := by
  induction run with
  | last _ _ _ hs _ => exact hs
  | step _ _ _ hs _ _ ih => exact hs.trans ih
  | tail _ walk => exact walk.platform

theorem Walk.unique {eBase shaBase : Addr} {t : Nat} {m mf1 mf2 : SailMachine}
    {s sf1 sf2 : CPU} {evs1 evs2 : List Event}
    (w1 : Walk eBase shaBase t m s mf1 sf1 evs1)
    (w2 : Walk eBase shaBase t m s mf2 sf2 evs2) :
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
    | tail h _ => exact absurd h n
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
    | tail h _ => exact absurd h n

  | tail h run =>
    cases w2 with
    | last n _ _ _ _ => exact absurd h n
    | step n _ _ _ _ _ => exact absurd h n
    | tail _ run' => exact run.unique run'

def start (e : Env) : Addr := e.base + addr 64

def tailEnv (e : Env) (v : SailMachine) (t : CPU) : Env :=
  { e with
    sail := v, cpu := t, entryOffset := 0, board := ScalarBoard v,
    view := StateAgrees ramWindowPred v t, imageRead := CodeLoaded e.base e.textBytes t.mem,
    execRun := lantern_sha256_at.SailWalk e.base (shaAddress e) e.textBytes }

structure fixed (e : Env) : Prop where
  offset : e.entryOffset = 64
  space : 192 ≤ shaOffset e.textBytes
  aligned : shaOffset e.textBytes % 8 = 0
  disp : 38#64 + lantern_sha256_at.callDisp e.textBytes = addr (shaOffset e.textBytes)
  base : e.base.toNat % 8 = 0
  names : e.calleeName = (fun p => if p == shaAddress e then "crypto_sha256" else "")
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  code : e.imageRead = (CodeLoaded e.base e.textBytes e.cpu.mem ∧ Placed ramWindowPred (start e) e.cpu.mem)
  read : e.canRead = ramWindowPred
  write : e.canWrite = ramWindowPred
  exec : e.execRun = Walk e.base (shaAddress e) e.textBytes

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  fixed e ∧ Admissible (argsList a) 496 (Readable a) (Writable a) e m

def machine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList fixed with
    returned := fun e f => Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail }

def stepBound (_ : Lantern.Reference.Memory) (_ : Args) : Nat := 30 + (21 + Crypto.RISCV64.callSteps 64)

abbrev Keep (d : Reg) := d ≠ 5 ∧ d ≠ 6 ∧ d ≠ 10 ∧ d ≠ 11 ∧ d ≠ 12

structure Live (e : Env) (m : Lantern.Reference.Memory) (a : Args) (u : SailMachine) (s : CPU) : Prop where
  code : Placed ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u
  held : ∀ d, Keep d → s.reg d = e.cpu.reg d
  memory : ∀ q, ¬Within (a.work+32) 72 q → s.mem q = m q

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) (u : SailMachine) (s : CPU)
    : Prop extends Live e m a u s where
  pc : s.pc = start e + addr i

theorem Live.sp (h : Live e m a u s) : s.reg 2 = e.cpu.reg 2 := h.held 2 (by decide)

theorem Ready.initial (h : admitted e m a) : Ready e m a 0 e.sail e.cpu := by
  refine ⟨⟨((h.1.code.mp h.2.imageRead).2),h.1.view.mp h.2.view,h.1.board.mp h.2.board,
    fun _ _ => rfl,fun q _ => h.2.memory q⟩,?_⟩
  rw [h.2.pc,h.1.offset,BitVec.add_zero]
  rfl

theorem Ready.away (h : Ready e m a i u s) (hi : i+4 ≤ 128) : s.pc ≠ e.base := by
  rw [h.pc,start,BitVec.add_assoc,← BitVec.ofNat_add]
  intro eq
  have z : addr (64 + i) = 0#64 := by unfold addr; bv_omega
  have := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change 64 + i = 0 at this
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
  ⟨start e + addr i,e.cpu.reg 2,ds,none⟩
def quiet (e : Env) (i : Nat) := row e i []
def rwEvent (e : Env) (i : Nat) (wr : Bool) (p n : Nat) := row e i [⟨wr,addr p,n⟩]

def Retired (u : SailMachine) (s : CPU) (ins : instruction) :=
  ∃ v, (retireScalar 4 ins).run u = .ok true v ∧ ScalarBoard v ∧
    StateAgrees ramWindowPred v (cpuStep s ins) ∧ SystemRegistersAgree u v

theorem execute (h : Ready e m a i u s) (even : i%2 = 0) (lim : i+4 ≤ 128)
    (ins : instruction) (wide : isRVC (half i) = false) (dec : Dec32 u i ins)
    (rt : Retired u s ins) (nr : isRetIns ins = false)
    (eq : cpuStep s ins = t) (code : Placed ramWindowPred (start e) t.mem)
    (held : ∀ d, Keep d → t.reg d = e.cpu.reg d)
    (mem : ∀ q, ¬Within (a.work+32) 72 q → t.mem q = m q)
    {ds : List DataAccess} (obs : lantern_sha256_at.Steps.instrAccesses s ins = ds) :
    ∃ v, Live e m a v t ∧ Segment e u s v t [row e i ds] := by
  obtain ⟨v,ret,bd,ag,sys⟩ := rt
  have step := step32 h.agree h.board h.code i even lim h.pc ins wide dec ret
  subst t
  refine ⟨v,⟨code,ag,bd,held,mem⟩,?_,sys⟩
  intro mf sf tail rest
  have he : row e i ds = event s ins := by rw [row,event,h.pc,h.sp,obs]
  rw [he]
  exact .step (h.away lim) step nr sys ag rest

end Lantern.Proofs.RISCV64.ForkDataRoot
