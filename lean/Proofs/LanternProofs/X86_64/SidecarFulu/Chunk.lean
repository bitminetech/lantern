import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Frame


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)

variable {g : Bool} {e viewer : Contract.Env} {m : Memory} {a : Args} {target : Val}
    {s t f : Cpu}
abbrev Trace := List (Val × Instr)
abbrev obs (s : Cpu) (tr : Trace) := observe s (tr.map Prod.snd)
def visible (e : Contract.Env) (b : Val) :=
  ((List.range 8).map fun j => b + BitVec.ofNat 64 j).filter
    fun p => !decide (stack e p) && !decide (code e p)

def bounded (e : Contract.Env) (xs : List (Cpu × Instr)) :=
  ∀ x ∈ xs, (rsp e + 8 - x.1.regs.get .rsp).toNat ≤ 72

structure Chunk (e viewer : Contract.Env) (s f : Cpu) (tr : Trace)
    (reads writes : List Val) (names : List String) : Prop where
  run : Run e.fetch s tr f
  readsEq : dataBytes viewer false (obs s tr) = reads
  writesEq : dataBytes viewer true (obs s tr) = writes
  callsEq : calls e (obs s tr) = names
  bound : bounded e (obs s tr)

theorem Chunk.join {xs ys : Trace} {r w r' w' : List Val} {c c' : List String}
    (p : Chunk e viewer s t xs r w c) (q : Chunk e viewer t f ys r' w' c') :
    Chunk e viewer s f (xs ++ ys) (r ++ r') (w ++ w') (c ++ c') := by
  have eq : obs s (xs ++ ys) = obs s xs ++ obs t ys := by
    unfold obs
    rw [List.map_append,observe_append,run_foldl_eq p.run]
  refine ⟨run_append p.run q.run,?_,?_,?_,?_⟩
  · rw [eq,dataBytes_append,p.readsEq,q.readsEq]
  · rw [eq,dataBytes_append,p.writesEq,q.writesEq]
  · rw [eq,calls_append,p.callsEq,q.callsEq]
  · rw [eq]
    intro y hy
    exact (List.mem_append.mp hy).elim (p.bound y) (q.bound y)

theorem single {off : Nat} {i : Instr} (h : Layout g e a target) (v : Valid e m a)
    (cl : Clean e s.mem) (pc : s.rip = e.base + BitVec.ofNat 64 off)
    (ins : instrAt g (disp g e target) off = some i) (fit : off + i.len ≤ len g)
    (live : s.ms = none) (next : f = X86.step i s)
    (bound : (rsp e + 8 - s.regs.get .rsp).toNat ≤ 72)
    (r w : List Val) (c : List String)
    (hr : dataBytes viewer false [(s,i)] = r)
    (hw : dataBytes viewer true [(s,i)] = w)
    (hc : calls e [(s,i)] = c) :
    Chunk e viewer s f [(e.base + BitVec.ofNat 64 off,i)] r w c := by
  refine ⟨?_,hr,hw,hc,?_⟩
  · rw [← pc,next]
    exact .step live (atPC h v cl off i pc ins fit) (.nil _)
  · change bounded e [(s,i)]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact bound

theorem depth56 (sp : s.regs.get .rsp = rsp e - 56#64) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 72 := by
  rw [sp, show rsp e + 8 - (rsp e - 56#64) = 64#64 by bv_omega]
  decide

theorem depth0 (sp : s.regs.get .rsp = rsp e) :
    (rsp e + 8 - s.regs.get .rsp).toNat ≤ 72 := by
  rw [sp, show rsp e + 8 - rsp e = 8#64 by bv_omega]
  decide


theorem masked (h : Layout g e a target) (v : Valid e m a) (off : Nat) (ok : off+8 ≤ depth g) :
    visible e (low g e + addr off) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  simp [cellIn h v off ok i (List.mem_range.mp hi)]

end Lantern.Proofs.X86_64.SidecarFulu
