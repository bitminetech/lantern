import LanternProofs.ARM64.StorePrune.Program
import LanternProofs.StorePrune.Votes
import LanternProofs.StorePrune.Copy

namespace Lantern.Proofs.ARM64.StorePrune

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_store_prune

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000



open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
structure Setup where
  base : Lantern.Reference.Address
  pr : Preset
  state : State


def program (e : Setup) := Program.ofWords e.base (words e.pr).toList

def Setup.env (e : Setup) : Env :=
  ⟨e.state,program e,e.base,508,fun _ => "",event,96,0⟩

structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  entry : Admissible (argsList a) 96 (Readable a) (Writable a) e.env m
  scratch : ∀ p, Within a.scratch a.room p → ¬stack e.env p ∧ ¬image e.env p
  data : ∀ q, Within a.store a.extent q → ¬image e.env q

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := State
  admissible := Admitted
  stack e := stack e.env
  exec e := Exec e.env
  returned e := Returned e.env
  samePublic e f := SamePublic e.env f.env

def stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

section
variable {e : Setup} {a : Args} {m b : Lantern.Reference.Memory} {p : Lantern.Reference.Address} {i j n : Nat}

def top (e : Setup) := e.state.sp.toNat
def frame (e : Setup) := top e - 96
def area (e : Setup) := frame e + 96

theorem limits (h : Admitted e m a) :
    96 ≤ top e ∧ top e ≤ 2^64 ∧ top e % 16 = 0 := by

  exact ⟨h.entry.stackRoom,Nat.le_of_lt e.state.sp.isLt,h.entry.spAligned⟩

theorem stackRange (_h : Admitted e m a) :
    stack e.env p ↔ top e - 96 ≤ p.toNat ∧ p.toNat < top e := by
  rfl

theorem inFrame (h : Admitted e m a) (hp : Within (frame e) 96 p) : stack e.env p := by
  have := limits h
  apply (stackRange h).2
  unfold Within frame at hp
  omega

theorem frameFit (h : Admitted e m a) : Fits (frame e) 96 := by
  have := limits h
  unfold Fits frame;omega

theorem frameAligned (h : Admitted e m a) : frame e % 16 = 0 := by
  have := limits h
  unfold frame;omega

end

variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}

abbrev atPC (e : Setup) (i : Nat) := e.base + addr (4*i)
def inst (e : Setup) (i : Nat) : Instr := (ops e.pr)[i]!

structure Ready (e : Setup) (i : Nat) (s : State) : Prop where
  pc : s.pc = atPC e i
  running : s.status = .Running
  stable : Stable e.env s.mem

theorem Ready.initial (h : Admitted e m a) : Ready e 0 e.state :=
  ⟨ h.entry.pc,
    h.entry.running,fun _ _ => rfl,fun _ => rfl,fun _ hz => hz⟩


theorem Ready.loaded (ha : Admitted e m a) (h : Ready e i s) :
    (program e).CodeLoaded s.mem := by
  have ld : (program e).CodeLoaded e.state.mem := ha.entry.loaded
  apply h.stable.keep ld (Nat.le_refl _)
  have len : (program e).code.length = 508 := by
    rw [program,ofWords_code_length,Array.length_toList,size]
  rw [len]
  exact Nat.le_refl _

theorem fetch (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127) :
    e.env.prog.fetchMem s.mem s.pc = some (inst e i) := by
  rw [h.pc]
  have hw := fetch_word_at e.base (words e.pr) s.mem (h.loaded ha) ⟨i,by rw [size];exact hi⟩
  exact hw.trans (decoded e.pr ⟨i,hi⟩)

theorem forward (h : s.pc = atPC e i) : s.advancePC.pc = atPC e (i+1) := by
  change s.pc + 4#64 = _
  rw [h,atPC,atPC,Nat.mul_add,Nat.mul_one,addr,addr,BitVec.ofNat_add,BitVec.add_assoc]

abbrev rd (p n : Nat) : List DataAccess := [⟨false,addr p,n⟩]
abbrev wr (p n : Nat) : List DataAccess := [⟨true,addr p,n⟩]
def ev (e : Setup) (i : Nat) (ds : List DataAccess := []) : Event :=
  ⟨atPC e i,addr (frame e),ds,none⟩
def Segment (e : Setup) (s t : State) (l : List Event) :=
  ∀ ⦃f log⦄, DWalk e.env.prog e.env.mkEvent 0 t f log →
    DWalk e.env.prog e.env.mkEvent 0 s f (l ++ log)

theorem Segment.join {xs ys : List Event}
    (x : Segment e s t xs) (y : Segment e t u ys) : Segment e s u (xs++ys) := by
  intro f l w
  rw [List.append_assoc]
  exact x (y w)

theorem one (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    {op : Instr} (code : inst e i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (cpu : e.env.prog.evalInst op s = t) {x : Event} (obs : event op s = x) :
    Segment e s t [x] := by
  intro f l w
  have hf := (fetch ha h hi).trans (congrArg some code)
  have walk := dwalk_flat_step (mkEv := e.env.mkEvent) h.running hf nr nc (cpu.symm ▸ w)
  rw [show e.env.mkEvent = event from rfl,obs] at walk
  exact walk

theorem register (ha : Admitted e m a) (h : Ready e i s) (hi : i < 127)
    {op : Instr} (code : inst e i = op) (nr : isReturn op = false) (nc : isCall op = false)
    (j : Nat) (small : j < 31) (v : BitVec 64)
    (cpu : e.env.prog.evalInst op s = (put s j v).advancePC)
    (kind : List DataAccess) (obs : event op s = ev e i kind) :
    ∃ t, Ready e (i+1) t ∧ Segment e s t [ev e i kind] ∧ get t j = v ∧
      (∀ b, b < 31 → b ≠ j → get t b = get s b) ∧ t.mem = s.mem ∧ t.sp = s.sp := by
  have same (b : Nat) (hb : b < 31) (hne : b ≠ j) :
      get (put s j v).advancePC b = get s b := by
    have ne : BitVec.ofNat 5 b ≠ BitVec.ofNat 5 j := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat] at this
      omega
    rw [getNext,getPutOther _ _ _ _ ne]

  refine ⟨_,⟨forward (s := put s j v) h.pc,h.running,h.stable⟩,one ha h hi code nr nc cpu obs,?_,same,rfl,rfl⟩
  rw [getNext,getPutSame _ _ _ (by intro hh;have := congrArg BitVec.toNat hh;simp only [BitVec.toNat_ofNat] at this;omega)]

theorem stableWrite {b : Arm64.Memory} (h : Stable e.env b) (fit : Fits p 8)
    (safe : ∀ q, Within p 8 q → ¬image e.env q) (x : BitVec 64) :
    Stable e.env (b.write64 (addr p) x) :=
  ⟨fun q im => (read8_write64_outside b p fit x q (fun z => safe q z im)).trans (h.unchanged q im),
    fun q => (perm_write64 b _ q x).trans (h.perm q),
    fun q hz => isLazyFree_write64_false b _ q x (h.lazy q hz)⟩

end Lantern.Proofs.ARM64.StorePrune
