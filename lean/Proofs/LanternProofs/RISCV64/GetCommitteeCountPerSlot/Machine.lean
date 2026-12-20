import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Link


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

def cpuStep (s : CPU) (i : instruction) : CPU :=
  match i with
  | .Make_instruction_S (.STORE (v,.Regidx rs,.Regidx base,4)) =>
    {cpuAdvance s 4 with mem := store32Mem s.mem (s.reg base + v.signExtend 64) ((s.reg rs).setWidth 32)}
  | .Make_instruction_C (.C_SLLI (imm,.Regidx rd)) =>
    cpuPut (cpuAdvance s 2) rd (s.reg rd <<< imm.toNat)
  | .Make_instruction_C (.C_J imm) => {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
  | .Make_instruction_C (.C_BNEZ (imm,.Cregidx r)) =>
    if s.reg (BitVec.ofNat 5 (8+r.toNat)) ≠ 0 then {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
    else cpuAdvance s 2
  | .Make_instruction_C (.C_BEQZ (imm,.Cregidx r)) =>
    if s.reg (BitVec.ofNat 5 (8+r.toNat)) = 0 then {s with pc := s.pc + (imm +++ 0#1).signExtend 64}
    else cpuAdvance s 2
  | .Make_instruction_C (.C_JR (.Regidx r)) => {s with pc := s.reg r &&& ~~~(1#64)}
  | .Make_instruction_C _ | .Make_instruction_U _ | .Make_instruction_J _ =>
    Lantern.RISCV64.lantern_get_seed.cpuStep s i
  | .Make_instruction_R (.RTYPE (.Regidx y,.Regidx x,.Regidx d,.SLTU)) =>
    cpuPut (cpuAdvance s 4) d (if (s.reg x).toNat < (s.reg y).toNat then 1 else 0)
  | _ => lantern_committee_key.cpuStep s i

def record (s : CPU) (i : instruction) : Event :=
  match i with
  | .Make_instruction_S (.STORE (v,_,.Regidx base,n)) =>
      ⟨s.pc,s.reg 2,[⟨true,s.reg base + v.signExtend 64,n.toNat⟩],none⟩
  | _ => Lantern.RISCV64.lantern_get_seed.mkEvent s i

def callee (l : Layout) (pc : Addr) := pc = l.seed ∨ pc = l.key ∨ pc = l.find

def Child (l : Layout) (u : SailMachine) (s : CPU) (v : SailMachine) (t : CPU) (tr : List Event) :=
  if s.pc = l.seed then
    Lantern.RISCV64.lantern_get_seed.SailWalk (seedLayout l) u s v t tr
  else if s.pc = l.key then
    lantern_committee_key.SailWalk ramWindowPred u s v t tr
  else if s.pc = l.find then
    Lantern.Proofs.RISCV64.CommitteeFind.SailWalk ramWindowPred u s v t tr
  else False

theorem Child.unique {l : Layout} {u v w : SailMachine} {s t r : CPU} {xs ys : List Event}
    (ne : l.mix ≠ l.short) (x : Child l u s v t xs) (y : Child l u s w r ys) :
    v = w ∧ t = r ∧ xs = ys := by
  unfold Child at x y
  split at x <;> rename_i h
  · rw [ite_eq_left h] at y
    exact Lantern.RISCV64.lantern_get_seed.SailWalk.unique (layout := seedLayout l) ne x y
  rw [ite_eq_right h] at y
  split at x <;> rename_i k
  · rw [ite_eq_left k] at y
    exact GenericSailWalk.unique x y
  rw [ite_eq_right k] at y
  split at x <;> rename_i f
  · rw [ite_eq_left f] at y
    exact GenericSailWalk.unique x y
  contradiction

inductive Walk (l : Layout) : SailMachine → CPU → SailMachine → CPU → List Event → Prop where
  | last {u v : SailMachine} {s : CPU} {i : instruction} :
    ¬callee l s.pc → stepScalar.run u = .ok (some i) v → isRetInst i = true →
    StateAgrees ramWindowPred v (cpuStep s i) →
    Walk l u s v (cpuStep s i) [record s i]
  | step {u v w : SailMachine} {s f : CPU} {i : instruction} {tr : List Event} :
    ¬callee l s.pc → stepScalar.run u = .ok (some i) v → isRetInst i = false →
    StateAgrees ramWindowPred v (cpuStep s i) →
    Walk l v (cpuStep s i) w f tr → Walk l u s w f (record s i :: tr)
  | sub {u v w : SailMachine} {s t f : CPU} {xs ys : List Event} :
    callee l s.pc → Child l u s v t xs → Walk l v t w f ys →
    Walk l u s w f (xs++ys)

theorem Walk.unique {l : Layout} {u v w : SailMachine} {s t r : CPU} {xs ys : List Event}
    (ne : l.mix ≠ l.short) (x : Walk l u s v t xs) (y : Walk l u s w r ys) :
    v = w ∧ t = r ∧ xs = ys := by
  induction x generalizing w r ys with
  | last out step ret ag =>
    cases y with
    | last _ st _ _ => rw [step] at st; cases st; exact ⟨rfl,rfl,rfl⟩
    | step _ st nr _ _ => rw [step] at st; cases st; simp [ret] at nr
    | sub h _ _ => exact (out h).elim
  | step out hs nr ag rest ih =>
    cases y with
    | last _ st ret _ => rw [hs] at st; cases st; simp [ret] at nr
    | step _ st _ _ next =>
      rw [hs] at st
      cases st
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩
    | sub h _ _ => exact (out h).elim
  | sub h child rest ih =>
    cases y with
    | last out _ _ _ => exact (out h).elim
    | step out _ _ _ _ => exact (out h).elim
    | sub _ other next =>
      obtain ⟨rfl,rfl,rfl⟩ := Child.unique ne child other
      obtain ⟨rfl,rfl,rfl⟩ := ih next
      exact ⟨rfl,rfl,rfl⟩

def Setup.env (e : Setup) : Env :=
  ⟨e.sail,e.cpu,e.layout.base,e.layout.size,e.layout.entryOffset,1072,
   e.layout.names .riscv64,StateAgrees ramWindowPred e.sail e.cpu,ScalarBoard e.sail,
   RAMWindow e.layout.base e.layout.size,Loaded e.layout e.pr e.cpu,
   ramWindowPred,ramWindowPred,Walk e.layout⟩

structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  layout : Ordered e.layout e.pr
  targets : Targets e.layout e.pr
  linked : Lantern.RISCV64.lantern_get_seed.Placement (seedLayout e.layout)
  entry : Admissible (argsList a) 1072 (Readable a) (Within a.out 8) e.env m
  scratch : ∀ p, Within a.scratch a.room p → ¬stack e.env p ∧ ¬image e.env p
  cache : ∀ p, Within a.cache a.cacheBytes p → ¬image e.env p

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := Final
  admissible := Admitted
  stack e := stack e.env
  exec e := Exec e.env
  returned e := Returned e.env
  samePublic e f := e.layout = f.layout ∧ SamePublic e.env f.env

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  1100 + 12 * total m a + Lantern.RISCV64.lantern_get_seed.stepBound m (seedArgs a 0)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
