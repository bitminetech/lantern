import LanternProofs.X86_64.NodeEntryServing.Enter

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)

theorem liftFetch (h : Layout e a l) (t : Cpu) (i : Instr)
    (got : (child e l s).fetch t = some i) : e.fetch t = some i := by
  have leaf : (t.rip - l.target).toNat < 84 := by
    change fetchAt Lantern.X86_64.NodeServing.imageBytes Lantern.X86_64.NodeServing.instrAt l.target t = some i at got
    simp only [fetchAt] at got
    split at got
    · rename_i f eq
      unfold Lantern.X86_64.NodeServing.instrAt at eq
      obtain ⟨x,fx,_⟩ := Option.map_eq_some_iff.mp eq
      have good : ∀ y ∈ Lantern.X86_64.NodeServing.program, y.1 < 84 := by decide
      have mbr := List.mem_of_find?_eq_some fx
      have flag := List.find?_some fx
      have off : x.1 = (t.rip - l.target).toNat := beq_iff_eq.mp flag
      exact off ▸ good x mbr
    contradiction
  rw [h.code]
  unfold fetch
  have no : instrAt (disp e l) (t.rip - e.base).toNat = none := by
    cases eq : instrAt (disp e l) (t.rip - e.base).toNat with
    | none => rfl
    | some op =>
      exact (h.disjoint t.rip (by unfold Contract.code;rw [h.text];exact instrAt_lt eq) leaf).elim
  rw [fetchAt,no]
  exact got

def model (e : Contract.Env) (l : Site) :=
  child e l {e.cpu with regs := e.cpu.regs.set .rsp (callAddr e)}

theorem modelSP (e : Contract.Env) (l : Site) :
    (model e l).cpu.regs.get .rsp = callAddr e := rfl

def body (e : Contract.Env) (l : Site) (m : Memory) (a : Args) (off : Nat) :=
  Lantern.X86_64.NodeServing.trace (model e l) m (query a off)
def data (e : Contract.Env) (l : Site) (m : Memory) (a : Args) (off : Nat) :=
  Lantern.X86_64.NodeServing.accesses (model e l) m (query a off)

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {off back : Nat} (key : off = 72 ∨ off = 216) (ret : back = 32 ∨ back = 71)
    (pre : Ready e a l off back s) :
    Lantern.X86_64.NodeServing.Runs (child e l s) (query a off) s (NodeServing.ref m (query a off)) (body e l m a off) (data e l m a off) := by
  have inp := inputEq v ent pre
  let c := child e l s
  have cv := enter (c:=c) h v ent key ret pre rfl rfl rfl trivial (transport h v pre) rfl h.perm
  have ha : Lantern.X86_64.NodeServing.admitted c s.mem.read (query a off) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,cv⟩
  have tr : body e l m a off = Lantern.X86_64.NodeServing.trace c s.mem.read (query a off) ∧
      data e l m a off = Lantern.X86_64.NodeServing.accesses c s.mem.read (query a off) :=
    Lantern.X86_64.NodeServing.samePathAt (ent.callee key) rfl ((modelSP e l).trans pre.sp.symm)
      (fun p hp _ => inp p (readable key hp))
  rw [tr.1,tr.2,queryAgree ent key inp]
  exact Lantern.X86_64.NodeServing.execution c s.mem.read (query a off) ((ent.transport inp).callee key) ha

end Lantern.Proofs.X86_64.NodeEntryServing
