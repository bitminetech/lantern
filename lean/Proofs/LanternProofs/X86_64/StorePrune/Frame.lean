import LanternProofs.X86_64.StorePrune.Program
import LanternProofs.X86_64.lantern_get_seed.Equal
import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.StorePrune.Votes
import LanternProofs.StorePrune.Copy

namespace Lantern.Proofs.X86_64.StorePrune

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



open lantern_get_seed (fnAccessList fnAccessOf span_iff)
open Lantern.Reference.GetCommitteeCountPerSlot (Stored sameRead Before)
structure Setup where
  base : Lantern.Reference.Address
  pr : Preset
  cpu : Cpu
  authority : Authority


def fetch (e : Setup) := fetchAt (imageBytes e.pr) (instrAt e.pr) e.base

def Setup.env (e : Setup) : Env :=
  ⟨e.base,436,fetch e,bytesLoaded (imageBytes e.pr) e.base,True,fun _ => "",
    e.cpu,e.authority,96,0⟩

structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  placed : Fits e.base.toNat 436
  entry : Admissible (argsList a) (Readable a) (Writable a) e.env m
  scratch : ∀ p, Within a.scratch a.room p → ¬stack e.env p ∧ ¬code e.env p
  data : ∀ q, Within a.store a.extent q → ¬code e.env q

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := Cpu
  admissible := Admitted
  stack e := stack e.env
  exec e := lantern_get_seed.fnExec e.env
  returned e := Returned e.env
  samePublic e f := SamePublic e.env f.env

def stepBound (_ : Lantern.Reference.Memory) (a : Args) := budget a

section
variable {e : Setup} {a : Args} {m b : Lantern.Reference.Memory} {p : Lantern.Reference.Address} {i j n : Nat}

def top (e : Setup) := (e.cpu.regs.get .rsp).toNat + 8
def frame (e : Setup) := top e - 96
def area (e : Setup) := frame e + 32

theorem limits (h : Admitted e m a) :
    96 ≤ top e ∧ top e ≤ 2^64 ∧ top e % 16 = 0 := by

  have hfit : 96 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2^64 :=
    h.entry.stackFits
  have al : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.entry.aligned
  exact ⟨hfit.1,hfit.2,by unfold top;omega⟩

theorem lowNat (h : Admitted e m a) : (stackLow e.env).toNat = top e - 96 := by
  obtain ⟨lo,hi,_⟩ := limits h
  change (e.cpu.regs.get .rsp + 8 - (96 : Val)).toNat = _
  rw [BitVec.toNat_sub,BitVec.toNat_add]
  change (2^64 - 96 + top e % 2^64) % 2^64 = _
  rw [Nat.add_mod_mod,show 2^64-96+top e = 2^64+(top e-96) by omega,
    Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem stackRange (h : Admitted e m a) :
    stack e.env p ↔ top e - 96 ≤ p.toNat ∧ p.toNat < top e := by

  obtain ⟨lo,hi,_⟩ := limits h
  change (p - stackLow e.env).toNat < 96 ↔ _
  rw [lantern_get_seed.span_iff (by rw [lowNat h];omega),lowNat h,Nat.sub_add_cancel lo]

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

variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}

abbrev Log := List (Val × Instr)
abbrev origin (e : Setup) := e.base
abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Setup) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p n : Nat) : DataAccess := ⟨true,addr p,n⟩

def shallow (e : Setup) (s : Cpu) :=
  (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 96

structure Ready (e : Setup) (i : Nat) (s : Cpu) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  df : s.flags.df = false
  depth : shallow e s
  stable : ∀ p, code e.env p → s.mem.read p = e.cpu.mem.read p

theorem Ready.initial (h : Admitted e m a) : Ready e 0 e.cpu := by
  refine ⟨?_,h.entry.live,h.entry.direction,?_,fun _ _ => rfl⟩
  · exact h.entry.pc
  · unfold shallow;bv_omega


theorem Ready.loaded (ha : Admitted e m a) (h : Ready e i s) :
    bytesLoaded (imageBytes e.pr) e.base s.mem := by
  apply BalanceChurn.bytesLoaded_of_agree ha.entry.loaded
  intro k
  apply h.stable
  change (e.base + addr k.val - e.base).toNat < 436
  rw [BitVec.add_comm,BitVec.add_sub_cancel]
  have hk : k.val < 436 := Nat.lt_of_lt_of_eq k.isLt (bodySize _)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : k.val < 2^64)]
  exact hk

theorem getOp (ha : Admitted e m a) (h : Ready e i s)
    {op : Instr} (hi : instrAt e.pr i = some op)
    (bd : i < 436 ∧ i + op.len ≤ 436) : fetch e s = some op := by
  have small : i < 2^64 := by have := bd.1;omega
  exact fetchAt_of_loaded _ _ _ _ i op (h.loaded ha) h.pc hi (by rw [bodySize];exact bd.2) small

structure Segment (e : Setup) (s t : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run (fetch e) s l t
  flat : ∀ x ∈ l, isCall x.2 = false ∧ isReturn x.2 = false
  accesses : fnAccessList (obs s l) = xs
  sp : ∀ x ∈ obs s l, shallow e x.1

variable {l l' : Log} {xs ys : List DataAccess}
theorem Segment.observed (h : Segment e s t l xs) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h.run]

theorem Segment.join (x : Segment e s t l xs) (y : Segment e t b l' ys) :
    Segment e s b (l++l') (xs++ys) := by
  refine ⟨x.run.append y.run,fun _ mem => (List.mem_append.mp mem).elim (x.flat _) (y.flat _),?_,?_⟩
  · rw [x.observed,fnAccessList,List.flatMap_append,← x.accesses,← y.accesses]
    rfl
  · rw [x.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (x.sp _) (y.sp _)

theorem single (ha : Admitted e m a) (h : Ready e i s) (op : Instr)
    (hi : instrAt e.pr i = some op) (bd : i < 436 ∧ i+op.len ≤ 436)
    (flat : isCall op = false ∧ isReturn op = false) (st : t = step op s)
    (data : fnAccessOf op s = xs) : Segment e s t [entry e i op] xs := by
  refine ⟨?_,fun x hx => List.mem_singleton.mp hx ▸ flat,?_,?_⟩
  · unfold entry
    rw [← h.pc,st]
    exact .step h.live (getOp ha h hi bd) (.nil _)
  · exact (List.append_nil _).trans data
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.depth

end Lantern.Proofs.X86_64.StorePrune
