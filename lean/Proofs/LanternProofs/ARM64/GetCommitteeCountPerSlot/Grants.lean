import LanternProofs.GetCommitteeCountPerSlot.Grants
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.ARM64.GetCommitteeCountPerSlot.Frame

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


variable {v₀ : Env} {xs : List Nat} {rd₀ wr₀ : Lantern.Reference.Address → Prop}

def Registers (v : Env) (xs : List Nat) :=
  ∀ i (h : i < xs.length), v.state.readReg64 (argReg i) = addr xs[i]

theorem childSP (ha : Admitted e m a) (v : Env) (sp : v.state.sp = addr (frame e)) :
    v.state.sp.toNat = (frame e) := by
  have fit := frameFit ha
  rw [sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega)]

theorem childStack (ha : Admitted e m a) (v : Env) (sp : v.state.sp = addr (frame e))
    (bound : v.stackBytes ≤ 640) : Nested (stack e.env) (stack v) (area e) := by
  have lim := limits ha
  have height := childSP ha v sp

  constructor
  · intro p hp;apply (stackRange ha).2;unfold stack at hp;rw [height] at hp;unfold frame at *;omega
  · intro p hp;unfold stack at hp;rw [height] at hp;unfold area;omega

theorem keyExtent (ha : Admitted e m a) :
    Fits e.layout.key.toNat 180 ∧ ∀ p, Within e.layout.key.toNat 180 p → image e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.keyOffset+180 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.key,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    exact Layout.within ft bound hp

theorem findExtent (ha : Admitted e m a) :
    Fits e.layout.find.toNat 276 ∧ ∀ p, Within e.layout.find.toNat 276 p → image e.env p := by
  have ft := ha.layout.fit
  have h0 := ha.layout.fourth
  have h1 := ha.layout.fifth
  have h2 := ha.layout.last
  have bound : e.layout.findOffset+276 ≤ e.layout.size := by omega
  constructor
  · rw [Layout.find,Layout.atNat ft (by omega)]
    unfold Fits at *;omega
  · intro p hp
    exact Layout.within ft bound hp

theorem permit (ha : Admitted e m a) (v : Env) (load : v.prog.CodeLoaded v.state.mem)
    (fit : Fits v.base.toNat v.textBytes) (run : v.state.status = .Running)
    (pc : v.state.pc = v.base + addr v.entryOffset) (sp : v.state.sp = addr (frame e))
    (stable : Stable e.env v.state.mem) (bound : v.stackBytes ≤ 640)
    (sub : ∀ p, image v p → image e.env p) (len : xs.length ≤ 8) (args : Registers v xs)
    (argsFit : ArgsFit xs) (ok : Access a (area e) rd₀ wr₀) :
    Admissible xs v.stackBytes rd₀ wr₀ v v.state.mem.read8 := by
  have nested := childStack ha v sp bound
  have localSpace := space ha
  have lim := limits ha
  have height := childSP ha v sp
  have al := frameAligned ha
  have perm (p) (hp : stack e.env p) :=
    And.intro (stable.read (ha.entry.stackPerm p hp).1) (stable.write (ha.entry.stackPerm p hp).2)
  refine ⟨load,fit,run,pc,fun _ => rfl,len,args,argsFit,height.symm ▸ al,rfl,?_,
    nested.stackApart localSpace sub ok,ok.dataApart localSpace sub,fun p h => perm p (nested.inside p h),?_,
    fun p h => perm p (localSpace.temp p (ok.write p h))⟩
  · unfold frame at *;omega
  · intro p hp
    rcases ok.read p hp with r|t
    · exact stable.read (ha.entry.readPerm p r)
    · exact (perm p (localSpace.temp p t)).1

end Lantern.Proofs.ARM64.GetCommitteeCountPerSlot
