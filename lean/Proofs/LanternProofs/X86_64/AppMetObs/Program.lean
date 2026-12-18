import LanternProofs.X86_64.lantern_metrics_observe.Registered
import LanternProofs.X86_64.BalanceChurn.Program
import LanternProofs.X86_64.lantern_node_eth1_check.Frame
import LanternProofs.X86_64.lantern_trie_hp.Steps
import LanternProofs.AppMetObs
import LanternModels.X86_64.lantern_app_met_obsImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_api_pending_kind.Execution
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev stepBound (_ : Memory) (_ : Args) := 101
def displacement (e : Env) (a : Args) := a.target - (e.base+9)

def byte (d : Val) (j : Nat) := (d >>> (8*j)).toNat.toUInt8

def imageBytes (d : Val) : ByteArray := ⟨(((lantern_app_met_obs.bytes0.data.set!
  5 (byte d 0)).set! 6 (byte d 1)).set! 7 (byte d 2)).set! 8 (byte d 3)⟩

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8),4⟩
abbrev i4 (d : Val) : Instr := ⟨.call (.rel d),5⟩
abbrev i5 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩
abbrev i6 : Instr := ⟨.ret,1⟩

def program (d : Val) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48,0x83,0xec,0x08]),
   (4,i4 d,[0xe8,byte d 0,byte d 1,byte d 2,byte d 3]),
   (9,i5,[0x48,0x83,0xc4,0x08]),
   (13,i6,[0xc3])]

theorem encodingMatches (d : Val) : (program d).flatMap (·.2.2) = (imageBytes d).data.toList := by rfl

def instrAt (d : Val) (offset : Nat) : Option Instr :=
  ((program d).find? (·.1 == offset)).map (·.2.1)

theorem bodySize (d : Val) : (imageBytes d).size = 14 := by rfl

def floatingState (s : Cpu) := (s.xmm, s.mxcsr, s.mmx)

open Lantern.Proofs.X86_64.lantern_metrics_observe
  (linkedCode instructions Placement path footprint pathPublic footprintPublic pathNoCalls
   pathCloses pathLength chosenPublic replay footprintPermitted)

def innerCode (a : Args) (q : Val) := (q - a.target).toNat < 75
def linkedFetch (e : Env) (a : Args) (s : Cpu) :=
  if (s.rip - e.base).toNat < (imageBytes (displacement e a)).size then fetchAt (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base s
  else fetchAt (linkedCode a.target a.plan) (instructions a.target a.plan) a.target s

structure Image (e : Env) (a : Args) : Prop where
  offset : e.entryOffset = 0
  size : e.textSize = (imageBytes (displacement e a)).size
  bound : e.bound = 24
  valid : e.valid = True
  fetch : e.fetch = linkedFetch e a
  loaded : e.loaded = bytesLoaded (imageBytes (displacement e a)) e.base
  variant : ∃ v ∈ lantern_metrics_observe.variants, v.preset = a.plan.preset ∧ v.fork = none ∧ v.imageIdx = 0
  placement : Placement a.target a.plan.descriptors a.plan.limits
  canonicalData : ∀ p, Readable a p ∨ stack e p → canonical p = true
  tables : ∀ p, Within a.plan.descriptors 80 p ∨ Within a.plan.limits 832 p → ¬e.authority.writable p
  separate : ∀ q, innerCode a q → ¬code e q
  signed : ((displacement e a).truncate 32).signExtend 64 = displacement e a
  sub : bytesLoaded (linkedCode a.target a.plan) a.target e.cpu.mem
  apart : ∀ q, innerCode a q → ¬stack e q ∧ ¬Writable a q
  perm : ∀ q, innerCode a q → e.authority.readable q ∧ e.authority.executable q
  name : e.calleeName a.target = "lantern_metrics_observe"

def admitted (e : Env) (m : Memory) (a : Args) : Prop :=
  Image e a ∧ Admissible (argsList a) (Readable a) (Writable a) e m

def machine : Lantern.Contract.Machine Args where
  Env := Env
  Final := Cpu
  admissible := admitted
  stack := stack
  exec := Exec
  returned e f := Returned e f ∧ floatingState f = floatingState e.cpu
  samePublic := SamePublic

theorem encodedFetch {a : Args} {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e a) (hl : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : ((instrAt (displacement e a))) off = some i)
    (fits : off + i.len ≤ (imageBytes (displacement e a)).size) : e.fetch s = some i := by
  rw [h.fetch,linkedFetch,ite_eq_left]
  rotate_left
  · rw [pc,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,bodySize]
    rw [bodySize] at fits
    have pos : 0 < i.len := by
      have all : ∀ x ∈ (program (displacement e a)), 0 < x.2.1.len := by
        simp [program,i0,i4,i5,i6]
      unfold instrAt at hi
      cases eq : (program (displacement e a)).find? (·.1 == off) with
      | none => simp [eq] at hi
      | some v =>
        rw [eq, Option.map_some] at hi
        rw [← Option.some.inj hi]
        exact all v (List.mem_of_find?_eq_some eq)
    omega
  exact fetchAt_of_loaded (imageBytes (displacement e a)) ((instrAt (displacement e a))) e.base s off i hl pc hi fits (by have := bodySize (displacement e a); omega)


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) (names : List String) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ machine.returned e f ∧
    spec.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read q = m q) ∧
    accessList (observe s (tr.map Prod.snd)) = acc ∧ calls e (observe s (tr.map Prod.snd)) = names ∧
    (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 24)

def Fragment (e : Env) (m : Memory) (a : Args) (s b : Cpu) (off : Nat) (op : Instr)
    (items : List DataAccess) : Prop :=
  ∀ ⦃rest acc names⦄, Runs e m a b rest acc names →
    Runs e m a s ((e.base+addr off, op)::rest) (items ++ acc) names

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (live : s.ms = none) (pc : s.rip = e.base + addr i)
    (bytes : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    {op : Instr} (found : (instrAt (displacement e a)) i = some op)
    (fits : i + op.len ≤ 14) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    (height : (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 24) :
    Fragment e m a s t i op items := by
  intro rest remaining names tail
  obtain ⟨f,walk,closed,abi,status,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,status,frame,?_,?_,?_⟩
  · rw [← pc]
    refine .step live (encodedFetch ha.1 bytes pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact height
    · exact sp x hx


end Lantern.X86_64.AppMetObs
