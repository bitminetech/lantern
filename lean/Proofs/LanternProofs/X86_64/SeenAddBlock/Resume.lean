import LanternProofs.X86_64.SeenAddBlock.Pre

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

def shownBytes (e : Contract.Env) (b : Bool) (ds : List DataAccess) :=
  ((ds.filter (·.write == b)).flatMap DataAccess.addresses).filter
    fun p => !(decide (stack e p)) && !(decide (Contract.code e p))


def scalar (i : Instr) : Bool :=
  match i.op with | .vload .. | .vstore .. => false | _ => true

theorem scalarLookup (f : Cpu) (i : Instr) (got : (child e l s).fetch f = some i) :
    scalar i = true := by
  change fetchAt Lantern.X86_64.RootLookup.imageBytes Lantern.X86_64.RootLookup.instrAt l.target f = some i at got
  simp only [fetchAt] at got
  split at got
  · rename_i k eq
    unfold Lantern.X86_64.RootLookup.instrAt at eq
    obtain ⟨x,fx,rfl⟩ := Option.map_eq_some_iff.mp eq
    have good : ∀ y ∈ Lantern.X86_64.RootLookup.program, scalar y.2.1 = true := by decide
    split at got
    · cases got;exact good x (List.mem_of_find?_eq_some fx)
    contradiction
  contradiction

theorem scalarAccess {tr : Trace} (r : Run (child e l s).fetch t tr f) :
    ((obs t tr).flatMap fun x => opAccess x.2 x.1) = accessList (obs t tr) := by
  induction r with
  | nil _ => rfl
  | step hlive hf _ ih =>
    have sc := scalarLookup _ _ hf
    have same (i : Instr) (p : Cpu) (hs : scalar i = true) : opAccess i p = accessOf i p := by
      unfold opAccess;dsimp only
      split <;> simp_all only [scalar, Bool.false_eq_true, reduceCtorEq]
    simp only [obs,accessList,List.map_cons,observe,List.flatMap_cons] at *
    rw [same _ _ sc,ih]

structure Resume (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = e.base + 109#64
  sp : s.regs.get .rsp = frame e
  df : s.flags.df = false
  saved : Saved e s
  outside : Outside e s.mem
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  result : s.mem.readSize .q (cell e a 80) = addr (found m a)
  seen : s.mem.readSize .q (cell e a 0) = addr a.seen
  root : s.mem.readSize .q (cell e a 8) = addr a.root
  payload : s.mem.readSize .q (cell e a 16) = addr (u64At m a.payload)
  slot : s.mem.readSize .q (cell e a 24) = addr (u64At m a.slot)
  tablePtr : s.mem.readSize .q (cell e a 88) = addr (table a)

theorem resume (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Pre e viewer m a l s) :
    ∃ t, Resume e m a t ∧ closes 0 (body e l s a) = true ∧
      Chunk e viewer s t (body e l s a) (shownBytes viewer false (data e l s a))
        (shownBytes viewer true (data e l s a)) [] := by
  obtain ⟨t,r,cl,_,live,ret,mem,acc,calls,sp⟩ := invoke h v ent p.ready
  change t.mem = s.mem.writeN (addr (output e)) (addr (found m a)) 8 at mem
  unfold output slot addr at mem
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq] at mem
  have same (j : Nat) (hj : j ≤ 112) (sep : 24+8 ≤ j ∨ j+8 ≤ 24) :
      t.mem.readSize .q (rsp e - addr j) = s.mem.readSize .q (rsp e - addr j) := by
    rw [mem];exact other h v _ 24 j (by decide) hj sep _
  refine ⟨t,⟨live,?_,?_,ret.1.2.2.2,fun g hg => (ret.1.2.2.1 g hg).trans (p.saved g hg),?_,?_,?_,
    (same 104 (by decide) (by decide)).trans p.packed.seen,
    (same 96 (by decide) (by decide)).trans p.packed.root,
    (same 88 (by decide) (by decide)).trans p.packed.payload,
    (same 80 (by decide) (by decide)).trans p.packed.slot,
    (same 16 (by decide) (by decide)).trans p.packed.tablePtr⟩,
    cl,run_mono (liftFetch h) r,?_,?_,calls,?_⟩
  · exact ret.1.1.trans (by change s.mem.readSize .q (s.regs.get .rsp) = _;rw [p.ready.sp,p.ready.ret])
  · refine ret.1.2.1.trans ?_
    change s.regs.get .rsp + 8 = frame e
    rw [p.ready.sp,← fsub];bv_omega
  · rw [mem];exact store h v p.ready.outside 24 (by decide) _
  · have eq := same 0 (by decide) (by decide)
    simp [addr] at eq;exact eq.trans p.caller
  · rw [mem];exact readSize_q_writeN_self _ _ _ (slotFits h v 24 (by decide))
  · unfold bytesOf;rw [scalarAccess r]; unfold obs;rw [acc];rfl
  · unfold bytesOf;rw [scalarAccess r]; unfold obs;rw [acc];rfl
  · intro x hx
    have eq : x.1.regs.get .rsp = s.regs.get .rsp := sp x hx
    rw [eq,p.ready.sp,callAddr,h.bound]
    have eq : rsp e + 8 - (rsp e - addr 112) = 120#64 := by unfold addr;bv_omega
    rw [eq];decide

end Lantern.Proofs.X86_64.SeenAddBlock
