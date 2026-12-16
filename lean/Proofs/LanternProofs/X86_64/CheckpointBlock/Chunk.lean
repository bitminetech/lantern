import LanternProofs.X86_64.BuilderPaymentQuorum.Steps
import LanternProofs.X86_64.CheckpointBlock.Prepared


namespace Lantern.Proofs.X86_64.CheckpointBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.CheckpointBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.Ancestor (Args argsList Shape Readable Writable)
open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open Lantern.Reference.Ancestor (index target)
open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
open Lantern.X86_64.Ancestor (floatingState)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem Frame.clean (v : Valid e m a) {mem : Mem} (f : Frame g e m mem xs) :
    Clean e mem := fun p hp =>
  (f.outside p fun hs => (v.stackApart p hs).1 hp).trans (v.memory p).symm

theorem loadParent (h : Layout g e a c) (v : Valid e m a) {mem : Mem} (cl : Clean e mem) :
    bytesLoaded (linkedBytes g (disp g e c)) e.base mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree hl.1
  intro j
  apply cl
  unfold code
  rw [h.text]
  apply offset_lt (by cases g <;> decide)
  rw [← linkedSize g (disp g e c)]
  exact j.isLt

theorem atPC (h : Layout g e a c) (v : Valid e m a) (cl : Clean e s.mem)
    (off : Nat) (i : Instr) (pc : s.rip = e.base + addr off)
    (ins : instrAt g (disp g e c) off = some i) (fit : off + i.len ≤ len g) : e.fetch s = some i := by
  have bound : len g < 2^64 := by cases g <;> decide
  have got := fetchAt_of_loaded _ _ _ _ off _ (loadParent h v cl) pc ins
    (by rw [linkedSize]; exact fit) (by omega)
  rw [h.code]
  unfold fetch
  dsimp only
  rw [got]

theorem fetchInside {b : ByteArray} {i : Instr} {base : Val} {ins : Nat → Option Instr}
    (last : ins b.size = none) (hit : fetchAt b ins base t = some i) :
    (t.rip - base).toNat < b.size := by
  unfold fetchAt at hit
  dsimp only at hit
  split at hit
  next j hj =>
    split at hit
    next ok =>
      apply Classical.byContradiction; intro na
      have eq : (t.rip - base).toNat = b.size := by omega
      rw [eq,last] at hj
      contradiction
    next => contradiction
  next => contradiction

theorem leafSize (p : Shape) : (Lantern.X86_64.Ancestor.imageBytes p).size = 69 := by
  cases p <;> rfl

theorem subFetch (h : Layout g e a c) (s t : Cpu) (i : Instr)
    (hit : (child e c a s).fetch t = some i) : e.fetch t = some i := by
  have inside : (t.rip - c).toNat < 69 := by
    rw [← leafSize a.shape]
    exact fetchInside (ins := Lantern.X86_64.Ancestor.instrAt a.shape)
      (by cases a.shape <;> rfl) hit
  rw [h.code]
  unfold fetch
  dsimp only
  split
  next j hj =>
    have root := fetchInside (by rw [linkedSize]; cases g <;> rfl) hj
    rw [linkedSize] at root
    exact (h.disjoint _ (by unfold code;rw [h.text];exact root) inside).elim
  next => exact hit

abbrev Log := List (Val × Instr)
abbrev obs (s : Cpu) (tr : Log) := observe s (tr.map Prod.snd)
abbrev bounded (g : Bool) (e : Contract.Env) (tr : List (Cpu × Instr)) :=
  ∀ x ∈ tr, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ depth g

structure Chunk (g : Bool) (e : Contract.Env) (s f : Cpu) (tr : Log)
    (acc : List DataAccess) (names : List String) : Prop where
  run : Run e.fetch s tr f
  data : accessList (obs s tr) = acc
  callsEq : calls e (obs s tr) = names
  bound : bounded g e (obs s tr)

theorem Chunk.join {l r : Log} {u v : List DataAccess} {n k : List String}
    (p : Chunk g e s t l u n) (q : Chunk g e t f r v k) :
    Chunk g e s f (l ++ r) (u ++ v) (n ++ k) := by
  have eq : obs s (l ++ r) = obs s l ++ obs t r := by
    unfold obs
    rw [List.map_append,observe_append,run_foldl_eq p.run]
  refine ⟨run_append p.run q.run,?_,?_,?_⟩
  · rw [eq,accessList,List.flatMap_append];rw [← p.data,← q.data];rfl
  · rw [eq,calls_append,p.callsEq,q.callsEq]
  · rw [eq]; intro y hy; exact (List.mem_append.mp hy).elim (p.bound y) (q.bound y)

theorem single {off : Nat} {i : Instr} (h : Layout g e a c) (v : Valid e m a)
    (cl : Clean e s.mem) (pc : s.rip = e.base + addr off)
    (ins : instrAt g (disp g e c) off = some i) (fit : off + i.len ≤ len g)
    (live : s.ms = none) (next : f = X86.step i s)
    (bound : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ depth g)
    (acc : List DataAccess) (names : List String)
    (data : accessList [(s,i)] = acc) (called : calls e [(s,i)] = names) :
    Chunk g e s f [(e.base + addr off,i)] acc names := by
  refine ⟨?_,data,called,?_⟩
  · rw [← pc,next]
    exact .step live (atPC h v cl off i pc ins fit) (.nil _)
  · change bounded g e [(s,i)]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact bound

end Lantern.Proofs.X86_64.CheckpointBlock
