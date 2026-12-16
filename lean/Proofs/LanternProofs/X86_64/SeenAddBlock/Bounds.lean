import LanternProofs.X86_64.SeenAddBlock.Body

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


def stepBound (_m : Memory) (a : Args) := 57 + (17*a.count+7)

def trace (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s : Cpu) :=
  firstTrace e l ++ (body e l s a ++ tailTrace e m a)

def reads (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s : Cpu) :=
  initialReads e a ++ (shownBytes e false (data e l s a) ++ tailReads e m a)

def stores (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s : Cpu) :=
  shownBytes e true (data e l s a) ++ tailWrites e m a

theorem stepsTrace (e : Contract.Env) (m : Memory) (a : Args) (l : Site) (s : Cpu) :
    (trace e m a l s).length ≤ stepBound m a := by
  have len : (body e l s a).length ≤ 17*a.count+7 :=
    Nat.succ_le_succ (Lantern.X86_64.RootLookup.pathSize (child e l s) s.mem.read (callee e a) a.count 0)
  by_cases miss : found m a = missing <;> by_cases ok : a.count < capacity a <;>
    simp only [trace,stepBound,firstTrace,tailTrace,limitTrace,countTrace,copyTrace,goodTrace,fullTrace,
      lastTrace,List.length_append,List.length_cons,List.length_nil,miss,ok,ite_true,ite_false] <;> omega

def report (e : Contract.Env) (f : Cpu) (tr : Trace) : Lantern.Contract.Run :=
  { project e f tr with reads := bytesOf e false (obs e.cpu tr), writes := bytesOf e true (obs e.cpu tr) }

def executes (e : Contract.Env) (f : Cpu) (run : Lantern.Contract.Run) : Prop :=
  ∃ tr, Run e.fetch e.cpu tr f ∧ closes 0 tr = true ∧ run = report e f tr

def machine : Machine Args where
  Env := Contract.Env
  Final := Cpu
  admissible e m a := Valid e m a ∧ ∃ l, Layout e a l
  stack := stack
  exec := executes
  returned := Returned
  samePublic e d := SamePublic e d ∧
    ∀ a, (∃ l, Layout e a l) → (∃ l, Layout d a l) →
      ∃ l, Layout e a l ∧ Layout d a l

end Lantern.Proofs.X86_64.SeenAddBlock
