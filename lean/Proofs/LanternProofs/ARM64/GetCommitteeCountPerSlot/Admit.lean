import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Grants

import LanternProofs.GetCommitteeCountPerSlot.Entries
import LanternProofs.ARM64.ActivationChurn.Witness
import LanternProofs.ARM64.lantern_compute_fork_data_root.Equal

namespace Lantern.Proofs.ARM64.GetCommitteeCountPerSlot

open Arm64 Lantern.Models Lantern.Models.ARM64 Lantern.Contract
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot (r get put load movZ regOp retInst event immOp)
open Lantern.ARM64.ForkDataRoot (field store)
open Lantern.Models.ARM64.lantern_get_committee_count_per_slot

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000


open Lantern.ARM64.ForkDataRoot (Stable)
open Lantern.Proofs.ARM64.lantern_app_store_slot (getPutSame getPutOther getNext getPc)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t u : State} {i j p n : Nat}


structure Calling (e : Setup) (s : State) : Prop where
  running : s.status = .Running
  sp : s.sp = addr (frame e)
  stable : Stable e.env s.mem
  loaded : Loaded e.layout e.pr s

theorem permitSeed (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e s) (pc : s.pc = e.layout.seed)
    (args : Registers (seedEnv e.layout e.pr s).toEnv (GetSeed.argsList (seedArgs a (area e)))) :
    Lantern.ARM64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr s)
      s.mem.read8 (seedArgs a (area e)) := by
  refine ⟨?_,?_⟩
  · change lantern_get_seed.HasImage (seedEnv e.layout e.pr s) a.preset
    rw [← ha.preset];exact c.loaded.seedImage
  · exact permit ha (seedEnv e.layout e.pr s).toEnv c.loaded.seed ha.layout.fit
      c.running pc c.sp c.stable (by decide : 640 ≤ 640) (fun _ h => h)
      (by decide : 4 ≤ 8) args (seedFit he (room ha he)) (seedAccess a (area e) s.mem.read8)

theorem permitKey (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e s) (pc : s.pc = e.layout.key)
    (args : Registers (keyEnv e.layout e.pr s) (CommitteeKey.argsList (keyArgs m a (area e)))) :
    Lantern.ARM64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr s)
      s.mem.read8 (keyArgs m a (area e)) := by
  have eq : s.pc = (keyEnv e.layout e.pr s).base + addr (keyEnv e.layout e.pr s).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨?_,?_⟩
  · change lantern_committee_key.Image (keyEnv e.layout e.pr s) a.preset
    rw [← ha.preset];exact keyImage ..
  · exact permit ha (keyEnv e.layout e.pr s) c.loaded.key (keyExtent ha).1
      c.running eq c.sp c.stable (by decide : 0 ≤ 640) (keyExtent ha).2
      (by decide : 3 ≤ 8) args (keyFit he (room ha he)) (keyAccess he (area e))

theorem permitFind (ha : Admitted e m a) (he : Entry m a)
    (hc : Cache m a)
    (c : Calling e s) (pc : s.pc = e.layout.find)
    (args : Registers (findEnv e.layout s) (CommitteeFind.argsList (probe a (area e+96)))) :
    Lantern.ARM64.lantern_committee_find.machine.admissible (findEnv e.layout s)
      s.mem.read8 (probe a (area e+96)) := by
  have eq : s.pc = (findEnv e.layout s).base + addr (findEnv e.layout s).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨findImage ..,?_⟩
  · exact permit ha (findEnv e.layout s) c.loaded.find (findExtent ha).1
      c.running eq c.sp c.stable (by decide : 0 ≤ 640) (findExtent ha).2
      (by decide : 3 ≤ 8) args (findFit hc (room ha he)) (findAccess hc (area e))

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
