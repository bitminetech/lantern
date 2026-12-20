import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Grants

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


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


structure Calling (e : Setup) (s : Cpu) : Prop where
  live : s.ms = none
  df : s.flags.df = false
  sp : s.regs.get .rsp = addr (frame e-8)
  ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  loaded : Loaded e s.mem

theorem seedLinked (ha : Admitted e m a) (s : Cpu) :
    lantern_get_seed.HasCalleePreset (seedEnv e.layout e.pr s e.authority) e.pr := by
  have h := ha.linked
  exact ⟨⟨h.layout.fits,h.layout.mixBeforeShort,h.layout.shortBeforeSeed,h.layout.seedBeforeCrypto,
      h.layout.mixRel32,h.layout.shortRel32,h.layout.cryptoRel32⟩,h.valid,h.mixCanonical,h.shortCanonical,h.cryptoCanonical,h.cryptoCanonicalSpan,
    h.mixName,h.shortName,h.cryptoName,h.fetchEq,h.loadedEq⟩

theorem permitSeed (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e s) (pc : s.rip = e.layout.seed)
    (args : Registers (seedEnv e.layout e.pr s e.authority).toEnv (GetSeed.argsList (seedArgs a (area e)))) :
    Lantern.X86_64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr s e.authority)
      s.mem.read (seedArgs a (area e)) := by

  have hl := seedLinked ha s
  refine ⟨⟨⟨e.pr,hl⟩,?_,rfl⟩,?_⟩
  · exact permit ha (seedEnv e.layout e.pr s e.authority).toEnv trivial c.loaded.seed c.live pc c.df c.sp
      c.ret (by change 736 ≤ 736;decide) rfl (fun _ h => h)
      (by decide : 4 ≤ 6) args (seedFit he (room ha he)) (seedAccess a (area e) s.mem.read)
  · change lantern_get_seed.HasCalleePreset (seedEnv e.layout e.pr s e.authority) a.preset
    rw [← ha.preset];exact hl

theorem permitKey (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e s) (pc : s.rip = e.layout.key)
    (args : Registers (keyEnv e.layout e.pr s e.authority) (CommitteeKey.argsList (keyArgs m a (area e)))) :
    Lantern.X86_64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr s e.authority)
      s.mem.read (keyArgs m a (area e)) := by
  have eq : s.rip = (keyEnv e.layout e.pr s e.authority).base + addr (keyEnv e.layout e.pr s e.authority).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨?_,?_⟩
  · change lantern_committee_key.Image _ a.preset
    rw [← ha.preset];exact keyImage ..
  · exact permit ha (keyEnv e.layout e.pr s e.authority) trivial c.loaded.key c.live eq c.df c.sp
      c.ret (by change 8 ≤ 736;decide) rfl (fun _ h => (keyExtent ha).2 _ ((span_iff (keyExtent ha).1).mp h))
      (by decide : 3 ≤ 6) args (keyFit he (room ha he)) (keyAccess he (area e))

theorem permitFind (ha : Admitted e m a) (he : Entry m a)
    (hc : Cache m a)
    (c : Calling e s) (pc : s.rip = e.layout.find)
    (args : Registers (findEnv e.layout s e.authority) (CommitteeFind.argsList (probe a (area e+96)))) :
    Lantern.X86_64.lantern_committee_find.machine.admissible (findEnv e.layout s e.authority)
      s.mem.read (probe a (area e+96)) := by
  have eq : s.rip = (findEnv e.layout s e.authority).base + addr (findEnv e.layout s e.authority).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨findImage ..,?_⟩
  exact permit ha (findEnv e.layout s e.authority) trivial c.loaded.find c.live eq c.df c.sp
      c.ret (by change 8 ≤ 736;decide) rfl (fun _ h => (findExtent ha).2 _ ((span_iff (findExtent ha).1).mp h))
      (by decide : 3 ≤ 6) args (findFit hc (room ha he)) (findAccess hc (area e))

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
