import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Link

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000



structure Admitted (e : Setup) (m : Lantern.Reference.Memory) (a : Args) : Prop where
  preset : e.pr = a.preset
  layout : Ordered e.layout e.pr
  targets : Targets e.layout e.pr
  linked : lantern_get_seed.HasCalleePreset (seedEnv e.layout e.pr e.cpu e.authority) e.pr
  entry : Admissible (argsList a) (Readable a) (Within a.out 8) e.env m
  scratch : ∀ p, Within a.scratch a.room p → ¬stack e.env p ∧ ¬code e.env p
  cache : ∀ p, Within a.cache a.cacheBytes p → ¬code e.env p

def machine : Lantern.Contract.Machine Args where
  Env := Setup
  Final := Cpu
  admissible := Admitted
  stack e := stack e.env
  exec e := lantern_get_seed.fnExec e.env
  returned e := Returned e.env
  samePublic e f := e.layout = f.layout ∧ SamePublic e.env f.env

def stepBound (m : Lantern.Reference.Memory) (a : Args) : Nat :=
  1100 + 12 * total m a + Lantern.X86_64.lantern_get_seed.stepBound m (seedArgs a 0)

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
