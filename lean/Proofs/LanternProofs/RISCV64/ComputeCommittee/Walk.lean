import LanternProofs.RISCV64.ShuffledIndex.Equal
import LanternProofs.ComputeCommittee
import LanternProofs.RISCV64.ComputeCommittee.Program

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

inductive Walk (eBase shaBase : Addr) (textSize : Nat) :
    SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {m m' : SailMachine} {s : CPU} {i : instruction} :
      s.pc ≠ eBase + addr 64 →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = true →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk eBase shaBase textSize m s m' (effect s i) [observe s i]
  | step {m m' mf : SailMachine} {s sf : CPU} {i : instruction} {evs : List Event} :
      s.pc ≠ eBase + addr 64 →
      stepScalar.run m = .ok (some i) m' →
      isRetIns i = false →
      SystemRegistersAgree m m' →
      StateAgrees ramWindowPred m' (effect s i) →
      Walk eBase shaBase textSize m' (effect s i) mf sf evs →
      Walk eBase shaBase textSize m s mf sf (observe s i :: evs)


  | call {m m' mf : SailMachine} {s t sf : CPU} {es evs : List Event} :
      s.pc = eBase + addr 64 →
      SystemRegistersAgree m m' →
      ShuffledIndex.Walk eBase shaBase textSize m s m' t es →
      Walk eBase shaBase textSize m' t mf sf evs →
      Walk eBase shaBase textSize m s mf sf (es ++ evs)

theorem Walk.platform {eBase shaBase : Addr} {t : Nat} {m mf : SailMachine}
    {s sf : CPU} {evs : List Event} (run : Walk eBase shaBase t m s mf sf evs) :
    SystemRegistersAgree m mf := by
  induction run with
  | last _ _ _ hs _ => exact hs
  | step _ _ _ hs _ _ ih => exact hs.trans ih
  | call _ sys _ _ ih => exact sys.trans ih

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
    | call h _ _ _ => exact absurd h n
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
    | call h _ _ _ => exact absurd h n


  | call h _ run _ ih =>
    cases w2 with
    | last n _ _ _ _ => exact absurd h n
    | step n _ _ _ _ _ => exact absurd h n
    | call _ _ run' rest =>
      obtain ⟨rfl,rfl,rfl⟩ := run.unique run'
      obtain ⟨rfl,rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl,rfl⟩

def start (e : Env) : Addr := e.base + addr 1040
def low (e : Env) := (e.cpu.reg 2).toNat - 128
def sub (pr : Preset) (e : Env) (v : SailMachine) (t : CPU) : Env :=
  { e with
    sail := v, cpu := t, entryOffset := 64, bound := 800, board := ScalarBoard v,
    view := StateAgrees ramWindowPred v t, imageRead := CodeLoaded e.base e.textBytes t.mem ∧ ShuffledIndex.Placed pr ramWindowPred (ShuffledIndex.start e) t.mem,
    calleeName := fun p => if p == shaAddress e then "crypto_sha256" else if p == e.base then "lantern_sha256_short" else "",
    execRun := ShuffledIndex.Walk e.base (shaAddress e) e.textBytes }

structure fixed (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 1040
  space : 1348 ≤ shaOffset e.textBytes
  aligned : shaOffset e.textBytes % 8 = 0
  disp : 44#64 + Lantern.RISCV64.lantern_sha256_short.callDisp e.textBytes = addr (shaOffset e.textBytes)
  base : e.base.toNat % 8 = 0
  names : e.calleeName = (fun p => if p == shaAddress e then "crypto_sha256" else if p == e.base then "lantern_sha256_short" else if p == ShuffledIndex.start e then "lantern_compute_shuffled_index" else "")
  board : e.board = ScalarBoard e.sail
  view : e.view = StateAgrees ramWindowPred e.sail e.cpu
  placed : e.placed = RAMWindow e.base e.textBytes
  code : e.imageRead = ((CodeLoaded e.base e.textBytes e.cpu.mem ∧ ShuffledIndex.Placed pr ramWindowPred (ShuffledIndex.start e) e.cpu.mem) ∧
    Placed pr ramWindowPred (start e) e.cpu.mem)
  read : e.canRead = ramWindowPred
  write : e.canWrite = ramWindowPred
  exec : e.execRun = Walk e.base (shaAddress e) e.textBytes

def admitted (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  fixed e a.preset ∧ Admissible (argsList a) 928 (Readable a) (Writable a) e m

def machine : Lantern.Contract.Machine Args :=
  { Contract.machine spec argsList (fun _ => True) with
    admissible := admitted
    returned := fun e f => Returned e f ∧ f.cpu.reg 1#5 = e.cpu.reg 1#5 ∧ SystemRegistersAgree e.sail f.sail }

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  110 + (130 + (600 + 2*(Crypto.RISCV64.callCode 33).length +
    2*(Crypto.RISCV64.callCode 37).length)*rounds a.preset)*width m a

structure Live (e : Env) (pr : Preset) (u : SailMachine) (s : CPU) : Prop where
  code : Placed pr ramWindowPred (start e) s.mem
  agree : StateAgrees ramWindowPred u s
  board : ScalarBoard u

def atSP (e : Env) (i : Nat) := if i = 0 ∨ i = 280 then e.cpu.reg 2 else addr (low e)

structure Ready (e : Env) (pr : Preset) (i : Nat) (u : SailMachine) (s : CPU)
    : Prop extends Live e pr u s where
  pc : s.pc = start e + addr i
  sp : s.reg 2 = atSP e i

theorem Ready.initial (h : admitted e m a) : Ready e a.preset 0 e.sail e.cpu := by
  exact ⟨⟨(h.1.code.mp h.2.imageRead).2,h.1.view.mp h.2.view,h.1.board.mp h.2.board⟩,
    by rw [h.2.pc,h.1.offset,BitVec.add_zero];rfl,rfl⟩

theorem Ready.away (h : Ready e pr i u s) (hi : i+4 ≤ 308) : s.pc ≠ e.base + addr 64 := by
  rw [h.pc,start,BitVec.add_assoc,← BitVec.ofNat_add]
  intro eq
  have z : addr (1040 + i) = addr 64 := by bv_omega
  have := congrArg BitVec.toNat z
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at this
  change 1040 + i = 64 at this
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


theorem execute (h : Ready e pr i u s) (even : i%2 = 0) (lim : i+4 ≤ 308)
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

end Lantern.Proofs.RISCV64.ComputeCommittee
