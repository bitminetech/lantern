import LanternProofs.X86_64.SortU64
import LanternProofs.ForkDataRoot
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Program

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base


def childBase (e : Env) := e.base - 12160

def sortFetch (base : Val) := fetchAt Lantern.X86_64.SortU64.imageBytes Lantern.X86_64.SortU64.instrAt (base - 12160)

def linkedFetch (a : Args) (base : Val) (s : Cpu) :=
  if (s.rip-base).toNat < 265 then fetchAt (imageBytes a.preset) (instrAt a.preset) base s
  else sortFetch base s

def child (e : Env) (s : Cpu) : Env :=
  {e with
    cpu := s,base := childBase e,textSize := 115,fetch := sortFetch e.base,
    loaded := bytesLoaded Lantern.X86_64.SortU64.imageBytes (childBase e),bound := 8,entryOffset := 0,valid := True}

structure Layout (e : Env) (a : Args) : Prop where
  text : e.textSize = 265
  offset : e.entryOffset = 0
  valid : e.valid = True
  code : e.fetch = linkedFetch a e.base
  loaded : e.loaded = bytesLoaded (imageBytes a.preset) e.base
  sorted : bytesLoaded Lantern.X86_64.SortU64.imageBytes (childBase e) e.cpu.mem
  codePerm : ∀ q, Contract.code (child e e.cpu) q → e.authority.readable q ∧ e.authority.executable q
  separate : ∀ q, Contract.code (child e e.cpu) q → ¬Writable a q ∧ ¬stack e q

abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Layout e a ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 8

theorem codeLoaded (ha : admitted e m a) : bytesLoaded (imageBytes a.preset) e.base e.cpu.mem := by
  rw [← ha.1.loaded]
  exact ha.2.1.loaded

theorem getOp (ha : admitted e m a) (load : bytesLoaded (imageBytes a.preset) e.base s.mem)
    {op : Instr} (pc : s.rip = e.base + addr i) (hi : instrAt a.preset i = some op)
    (bound : i < 265 ∧ i + op.len ≤ 265) : e.fetch s = some op := by
  have here : (s.rip-e.base).toNat < 265 := by
    rw [pc]
    exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) bound.1
  rw [ha.1.code,linkedFetch,ite_eq_left here]
  exact fetchAt_of_loaded _ _ _ _ i op load pc hi (by rw [bodySize];exact bound.2) (by omega)

abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Env) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p n : Nat) : DataAccess := ⟨true,addr p,n⟩


open Lantern.Reference.ForkDataRoot (Wrote)


def sp (e : Env) (_i : Nat) := e.cpu.regs.get .rsp

def Keep (s t : Cpu) := ∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g

theorem Keep.update (h : Keep s t) (d : GPR) (hd : d ∉ sysvCalleeSaved)
    (rest : ∀ g, g ≠ d → b.regs.get g = t.regs.get g) : Keep s b :=
  fun g hg => (rest g (by intro eq;subst g;contradiction)).trans (h g hg)

theorem Keep.trans (h : Keep s t) (k : Keep t b) : Keep s b :=
  fun g hg => (k g hg).trans (h g hg)



def Frame (e : Env) (a : Args) (s : Cpu) :=
  ∀ q, ¬Writable a q → s.mem.read q = e.cpu.mem.read q

structure Ready (e : Env) (a : Args) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  slot : s.regs.get .rsp = sp e i
  kept : Keep e.cpu s
  df : s.flags.df = false
  frame : Frame e a s

theorem Ready.init (ha : admitted e m a) : Ready e a e.cpu 0 := by
  refine ⟨?_,ha.2.1.live,rfl,fun _ _ => rfl,ha.2.1.direction,fun _ _ => rfl⟩
  have hl := ha.1
  rw [ha.2.1.pc,hl.offset,show addr 0 = 0#64 from rfl,BitVec.add_zero]


theorem Ready.loaded (ha : admitted e m a) (h : Ready e a s i) :
    bytesLoaded (imageBytes a.preset) e.base s.mem := by
  apply Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree (codeLoaded ha)
  intro j
  have hl := ha.1
  have cp : Contract.code e (e.base + addr j.val) := by
    unfold Contract.code
    rw [hl.text]
    exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq j.isLt (bodySize _))
  exact h.frame _ (fun hw => ha.2.1.dataApart _ hw cp)


def shallow (e : Env) (s : Cpu) := (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 8
theorem Ready.shallow (_ha : admitted e m a) (h : Ready e a s i) : shallow e s := by
  unfold GetIndexedPayloadAttestation.shallow
  rw [h.slot,sp]
  bv_omega

structure Segment (e : Env) (s t : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run e.fetch s l t
  flat : ∀ x ∈ l, isCall x.2 = false ∧ isReturn x.2 = false
  accesses : accessList (obs s l) = xs
  sp : ∀ x ∈ obs s l, shallow e x.1

variable {l l' : Log} {xs ys : List DataAccess}
theorem Segment.observed (h : Segment e s t l xs) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h.run]

theorem Segment.join (x : Segment e s t l xs) (y : Segment e t b l' ys) :
    Segment e s b (l++l') (xs++ys) := by
  refine ⟨x.run.append y.run,fun _ mem => (List.mem_append.mp mem).elim (x.flat _) (y.flat _),?_,?_⟩
  · rw [x.observed,accessList,List.flatMap_append,← x.accesses,← y.accesses]
    rfl
  · rw [x.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (x.sp _) (y.sp _)

theorem single (ha : admitted e m a) (h : Ready e a s i) (op : Instr)
    (hi : instrAt a.preset i = some op) (bd : i < 265 ∧ i+op.len ≤ 265)
    (flat : isCall op = false ∧ isReturn op = false) (st : t = step op s)
    (data : accessOf op s = xs) : Segment e s t [entry e i op] xs := by
  refine ⟨?_,fun x hx => List.mem_singleton.mp hx ▸ flat,?_,?_⟩
  · unfold entry
    rw [← h.pc,st]
    exact .step h.live (getOp ha (h.loaded ha) h.pc hi bd) (.nil _)
  · exact (List.append_nil _).trans data
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.shallow ha


theorem Ready.move (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (df : t.flags.df = s.flags.df)
    (mem : t.mem = s.mem) (r : GPR) (hr : r ∉ sysvCalleeSaved)
    (regs : ∀ g, g ≠ r → t.regs.get g = s.regs.get g)
    (slot : t.regs.get .rsp = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,slot,h.kept.update r hr regs,df.trans h.df,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · unfold Frame;rw [mem];exact h.frame

theorem Ready.store (h : Ready e a s i) (pc : t.rip = s.rip + addr n) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (regs : t.regs = s.regs)
    (frame : Frame e a t) (slot : sp e i = sp e (i+n)) : Ready e a t (i+n) := by
  refine ⟨?_,live,?_,fun g hg => by rw [regs];exact h.kept g hg,df.trans h.df,frame⟩
  · rw [pc,h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  · rw [regs];exact h.slot.trans slot
theorem closePrefix (l r : List (Val × Instr))
    (hl : ∀ p ∈ l, isReturn p.2 = false ∧ isCall p.2 = false) (hr : closes 0 r = true) :
    closes 0 (l ++ r) = true := by
  induction l with
  | nil => exact hr
  | cons hd tl ih =>
    have hhd := hl hd (by simp)
    simp [closes, hhd.1, hhd.2]
    exact ih (fun p hp => hl p (by simp [hp]))


variable {l : Log} {xs : List DataAccess}

theorem Segment.close (h : Segment e s t l xs) {r : Log} (c : closes 0 r = true) :
    closes 0 (l++r) = true :=
  closePrefix l r (fun p hp => (h.flat p hp).symm) c

theorem Segment.silent (h : Segment e s t l xs) : calls e (obs s l) = [] := by
  apply calls_eq_nil_of_no_call
  intro x hx
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp (observe_mem_snd hx)
  rw [← eq]
  exact (h.flat p hp).1

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
