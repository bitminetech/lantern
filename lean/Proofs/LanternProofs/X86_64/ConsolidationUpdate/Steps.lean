import LanternProofs.ForkDataRoot
import LanternProofs.X86_64.ConsolidationUpdate.Layout

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Env) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p n : Nat) : DataAccess := ⟨true,addr p,n⟩


open Lantern.Reference.ForkDataRoot (Wrote)

def low (e : Env) := (e.cpu.regs.get .rsp).toNat - 64

def tmp (e : Env) := low e + 40
def sp (e : Env) (i : Nat) :=
  if i = 0 ∨ i = 209 then e.cpu.regs.get .rsp else addr (low e + 8)

def localArea (e : Env) (q : Val) := Within ((e.cpu.regs.get .rsp).toNat-272) 272 q
theorem room (ha : admitted e m a) :
    272 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat+8 ≤ 2^64 := by
  have := ha.2.1.stackFits
  rw [ha.2.2] at this;omega

theorem lowFit (ha : admitted e m a) (hi : i+n ≤ 72) : Fits (low e+i) n := by
  have := room ha
  unfold low Fits;omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 64) {q : Val}
    (h : Within (low e+i) n q) : localArea e q := by
  have := room ha
  unfold low localArea Within at *
  omega

theorem lowAddr (ha : admitted e m a) : e.cpu.regs.get .rsp = addr (low e) + 64#64 := by
  have := room ha
  have z : (e.cpu.regs.get .rsp).toNat = low e + 64 := by unfold low;omega
  rw [show 64#64 = addr 64 from rfl,← BitVec.ofNat_add,← z];simp

theorem stackWithin (ha : admitted e m a) (q : Val) :
    stack e q ↔ Within ((e.cpu.regs.get .rsp).toNat-272) 280 q := by
  have := room ha
  have eq : stackLow e = addr ((e.cpu.regs.get .rsp).toNat-272) := by
    have loc : e.cpu.regs.get .rsp = addr ((e.cpu.regs.get .rsp).toNat-272) + addr 272 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel this.1];simp
    rw [stackLow,ha.2.2]
    bv_omega
  rw [stack,ha.2.2,eq,Within,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat-272 < 2^64)]
  omega

theorem inStack (ha : admitted e m a) {q : Val} (h : localArea e q) : stack e q := by
  rw [stackWithin ha]
  unfold localArea Within at *
  omega

def Keep (s t : Cpu) := ∀ g ∈ sysvCalleeSaved, t.regs.get g = s.regs.get g

theorem Keep.update (h : Keep s t) (d : GPR) (hd : d ∉ sysvCalleeSaved)
    (rest : ∀ g, g ≠ d → b.regs.get g = t.regs.get g) : Keep s b :=
  fun g hg => (rest g (by intro eq;subst g;contradiction)).trans (h g hg)

theorem Keep.trans (h : Keep s t) (k : Keep t b) : Keep s b :=
  fun g hg => (k g hg).trans (h g hg)



def Frame (e : Env) (a : Args) (s : Cpu) :=
  ∀ q, ¬writable .consolidation a q → ¬localArea e q → s.mem.read q = e.cpu.mem.read q

structure Ready (e : Env) (a : Args) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  slot : s.regs.get .rsp = sp e i
  kept : Keep e.cpu s
  df : s.flags.df = false
  frame : Frame e a s

theorem Ready.init (ha : admitted e m a) : Ready e a e.cpu 0 := by
  refine ⟨?_,ha.2.1.live,rfl,fun _ _ => rfl,ha.2.1.direction,fun _ _ _ => rfl⟩
  obtain ⟨_,hl⟩ := ha.1
  rw [ha.2.1.pc,hl.offset,show addr 0 = 0#64 from rfl,BitVec.add_zero]


theorem Ready.loaded (ha : admitted e m a) (h : Ready e a s i) :
    bytesLoaded (imageBytes a.preset (later a)) e.base s.mem := by
  apply Lantern.Proofs.X86_64.BalanceChurn.bytesLoaded_of_agree (initial ha)
  intro j
  obtain ⟨_,hl⟩ := ha.1
  have cp : Contract.code e (e.base + addr j.val) := by
    unfold Contract.code
    rw [hl.text]
    exact Lantern.Proofs.X86_64.ActivationChurn.offset_lt (by decide) (Nat.lt_of_lt_of_eq j.isLt (bodySize _ _))
  exact h.frame _ (fun hw => ha.2.1.dataApart _ hw cp)
    (fun hs => (ha.2.1.stackApart _ (inStack ha hs)).1 cp)

def shallow (e : Env) (s : Cpu) := (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 280
theorem Ready.shallow (ha : admitted e m a) (h : Ready e a s i) : shallow e s := by
  unfold ConsolidationUpdate.shallow
  rw [h.slot,sp]
  split
  · bv_omega
  · rw [lowAddr ha,addr,addr,BitVec.ofNat_add]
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
    (hi : instrAt a.preset (later a) i = some op) (bd : i < 210 ∧ i+op.len ≤ 210)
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


end Lantern.Proofs.X86_64.ConsolidationUpdate
