import LanternProofs.ARM64.ShuffledIndex.Realize

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {v : Seed} {x j : Nat} {l : List Event}

private theorem namesEq (ha : admitted e m a) {e' : Env} {m' : Reference.Memory}
    (ha' : admitted e' m' a) (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.state.sp = e'.state.sp)
    (ht : ∀ z ∈ l, z.target = none ∨ z.target = some (shaAddress e)) :
    calls e l = calls e' l := by
  have eq : shaAddress e = shaAddress e' := by unfold shaAddress shaOffset;rw [pub.1,pub.2.1]
  have v1 : e.calleeName (shaAddress e) = "crypto_sha256" := ha.1.nested.2.2.2.2.1
  have v2 : e'.calleeName (shaAddress e') = "crypto_sha256" := ha'.1.nested.2.2.2.2.1
  induction l with
  | nil => rfl
  | cons z l ih =>
    have tail := ih (fun v hv => ht v (.tail _ hv))
    unfold calls
    unfold calls at tail
    rcases ht z (.head _) with hz|hz
    · simp only [List.filterMap_cons,hz,Option.map_none,tail]
    · rw [eq] at v1
      simp only [List.filterMap_cons,hz,Option.map_some,v1,eq,v2,tail]

theorem HashRun.same {e' : Env} {m' : Reference.Memory} {s' t' : State} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (h : HashRun e i n s t l) (h' : HashRun e' i n s' t' l')
    (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.state.sp = e'.state.sp) : l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2
  have eq : hashArgs (buf e) = hashArgs (buf e') := by rw [buf,buf,lo]
  have entry : Sha256Short.entry s'.mem.read8 (hashArgs (buf e)) := eq.symm ▸ h'.entry
  have adm := h'.call.admissible ha' h'.len h'.small
  rw [← eq] at adm
  have len : (hashArgs (buf e)).byteCount s.mem.read8 = (hashArgs (buf e)).byteCount s'.mem.read8 :=
    h.len.trans (by rw [eq];exact h'.len.symm)
  obtain ⟨evs,target⟩ := Lantern.Proofs.ARM64.lantern_sha256_short.pairedEvents
    (sub e s) (sub e' s') s.mem.read8 s'.mem.read8 (hashArgs (buf e)) t t' l l'
    h.entry entry (h.call.admissible ha h.len h.small) adm pub.1 pub.2.1
    (h.call.sp.trans ((congrArg addr lo).trans h'.call.sp.symm)) len h.path h'.path
  exact ⟨evs,(namesEq ha ha' pub target).trans (congrArg (calls e') evs)⟩

theorem passCalls (ha : admitted e m a) (x n p : Nat) (l r : List Event) :
    calls e (pass e x n p l r) = "lantern_sha256_short" :: (calls e l ++ "lantern_sha256_short" :: calls e r) := by
  have mid : calls e (middle e x n p) = [] := by unfold middle flipEvents;split <;> rfl
  have prep (i) : calls e (preparations e i) = ["lantern_sha256_short"] := by
    change [e.calleeName e.base] = _
    rw [ha.1.call]
  rw [pass,callsApp,callsApp,callsApp,callsApp,callsApp,callsApp,mid,prep,prep,
    show calls e (finishRound e (position x n p)) = [] by rfl,List.append_nil,List.append_nil]
  rfl

theorem History.same {e' : Env} {m' : Reference.Memory} {l' : List Event}
    (ha : admitted e m a) (ha' : admitted e' m' a) (pub : e.base = e'.base ∧ e.textBytes = e'.textBytes ∧ e.state.sp = e'.state.sp)
    (h : History e v n x j l) (h' : History e' v n x j l') :
    l = l' ∧ calls e l = calls e' l' := by
  have lo : low e = low e' := congrArg (fun x : BitVec 64 => x.toNat - 176) pub.2.2
  induction h generalizing l' with
  | start => cases h';exact ⟨rfl,rfl⟩
  | step prev first second ih =>
    cases h' with
    | step prev' first' second' =>
      obtain ⟨eq,cs⟩ := ih prev'
      obtain ⟨eq1,cs1⟩ := HashRun.same ha ha' first first' pub
      obtain ⟨eq2,cs2⟩ := HashRun.same ha ha' second second' pub
      constructor
      · simp only [pass,preparations,middle,pivotEvents,flipEvents,finishRound,byteLog,ev,callEvent,
          atPC,startPC,pub.1,lo,eq,eq1,eq2]
      · rw [callsApp,callsApp,passCalls ha,passCalls ha',cs1,cs2,cs]

end Lantern.ARM64.ShuffledIndex
