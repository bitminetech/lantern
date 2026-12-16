import LanternProofs.ARM64.SeenAddBlock.Enter

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}



def body (e : Env) (a : Args) (l : Site) (s : State) :=
  Lantern.ARM64.RootLookup.footprint (child e l s) s.mem.read8 (callee e a)

theorem invoke (h : Layout e a l) (v : Admit e m a) (ent : Entry m a)
    (p : Ready e m a l s) :
    Lantern.ARM64.RootLookup.Runs (child e l s) s.mem.read8 (callee e a) s
      (found m a) (body e a l s) := by
  rw [← p.data.same ent (output e a)]
  exact Lantern.ARM64.RootLookup.execution _ _ _ (p.data.entry ent) (enter ent h v p)

theorem liftWalk {f : State} {es tail : List Event}
    (h : Layout e a l) (v : Admit e m a)
    (w : DWalk (child e l s).prog (child e l s).mkEvent 0 s t es)
    (rest : DWalk e.prog e.mkEvent 0 t f tail) :
    DWalk e.prog e.mkEvent 1 s f (es ++ tail) := by
  rw [h.code,v.matching.mkEvent] at rest ⊢
  exact BaseReward.dwalk_compose_call (base1:=l.target)
    (w1:=Lantern.ARM64.RootLookup.words.toList) (k:=1) (by decide) w rest

end Lantern.Proofs.ARM64.SeenAddBlock
