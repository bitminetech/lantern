import LanternProofs.X86_64.SeenAddBlock.Enter

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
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
  have leaf : (t.rip - l.target).toNat < 72 := by
    change fetchAt Lantern.X86_64.RootLookup.imageBytes Lantern.X86_64.RootLookup.instrAt l.target t = some i at got
    simp only [fetchAt] at got
    split at got
    · rename_i f eq
      unfold Lantern.X86_64.RootLookup.instrAt at eq
      obtain ⟨x,fx,_⟩ := Option.map_eq_some_iff.mp eq
      have good : ∀ y ∈ Lantern.X86_64.RootLookup.program, y.1 < 72 := by decide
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


def body (e : Contract.Env) (l : Site) (s : Cpu) (a : Args) :=
  Lantern.X86_64.RootLookup.trace (child e l s) s.mem.read (callee e a)

def data (e : Contract.Env) (l : Site) (s : Cpu) (a : Args) :=
  Lantern.X86_64.RootLookup.accesses (child e l s) s.mem.read (callee e a)

theorem invoke (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Ready e m a l s) :
    Lantern.X86_64.RootLookup.Runs (child e l s) (callee e a) s (found m a)
      (body e l s a) (data e l s a) := by
  let c := child e l s
  have cv := enter (c:=c) h v ent pre rfl rfl rfl trivial (transport h v pre) rfl h.perm
  have ha : Lantern.X86_64.RootLookup.admitted c s.mem.read (callee e a) :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,cv⟩
  rw [← pre.data.same ent (output e)]
  exact Lantern.X86_64.RootLookup.execution c s.mem.read (callee e a) (pre.data.entry ent) ha

end Lantern.Proofs.X86_64.SeenAddBlock
