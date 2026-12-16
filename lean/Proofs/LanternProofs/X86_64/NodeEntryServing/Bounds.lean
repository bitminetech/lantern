import LanternProofs.X86_64.NodeEntryServing.Body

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
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


open Lantern.Reference (Memory)

def stepBound (m : Lantern.Reference.Memory) (a : Args) := 18 + Lantern.X86_64.NodeServing.stepBound m (query a 72) +
  Lantern.X86_64.NodeServing.stepBound m (query a 216)

theorem stepsTrace (e : Contract.Env) (l : Site) (ent : Entry m a) :
    (trace e m a l).length ≤ stepBound m a := by
  have len72 : (body e l m a 72).length ≤ Lantern.X86_64.NodeServing.stepBound m (query a 72) := (Lantern.X86_64.NodeServing.lengthBound (model e l) m (query a 72) (ent.callee (.inl rfl)))
  have len216 : (body e l m a 216).length ≤ Lantern.X86_64.NodeServing.stepBound m (query a 216) := (Lantern.X86_64.NodeServing.lengthBound (model e l) m (query a 216) (ent.callee (.inr rfl)))
  by_cases ok : NodeServing.ref m (query a 72) = 0 <;>
    simp only [trace,stepBound,firstTrace,lastTrace,retryTrace,testTrace,List.length_append,List.length_cons,List.length_nil,
      ok,ite_true,ite_false] <;> omega

open BaseReward (withinVisible)
theorem addr_within_sub {base off j len : Nat} (hFits : base + len ≤ 2 ^ 64)
    (hOff : off + 8 ≤ len) (hj : j < 8) :
    Within base len (addr (base + off) + BitVec.ofNat 64 j) := by
  have hEq : addr (base + off) + BitVec.ofNat 64 j = addr (base + off + j) := by
    apply BitVec.eq_of_toNat_eq
    simp [addr, BitVec.toNat_add, Nat.mod_add_mod, Nat.add_assoc]
  rw [hEq]
  simp only [Within, addr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem allowed (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    {k : Nat} (key : k = 72 ∨ k = 216) (w : Bool) (q : Val) (hq : q ∈ shownBytes e w (data e l m a k)) :
    if w then Within a.out 8 q else Readable a q := by
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp hj
  rcases Lantern.X86_64.NodeServing.allowed (model e l) m (query a k) (ent.callee key) x hx with
      rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩ | rfl
  · have st := slotIn h v 48 (by decide) _ (slotByte h v 48 (by decide) j lt)
    rw [modelSP] at outside
    unfold callAddr addr at outside
    simp [st] at outside
  · exact addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt
  · exact Or.inl (addr_within_sub ent.tableFit fit lt)
  · exact .inr (.inl (addr_within_sub ent.layoutFit fit lt))
  · exact readable key (.inr (.inr (addr_within_sub (ent.callee key).keyFit (by decide : 0+8 ≤ 8) lt)))


theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ reads e m a l) : Readable a p ∨ Within a.out 8 p := by
  rcases List.mem_append.mp hp with inner|tail
  · exact .inl (allowed h v ent (.inl rfl) false p inner)
  rcases List.mem_append.mp tail with ix|second
  · exact .inr (withinVisible ent.outFits ix)
  unfold extra at second
  split at second
  · exact .inl (allowed h v ent (.inr rfl) false p second)
  cases second

theorem checkWrites (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ stores e m a l) : Within a.out 8 p := by
  rcases List.mem_append.mp hp with inner|tail
  · exact allowed h v ent (.inl rfl) true p inner
  unfold extra at tail
  split at tail
  · exact allowed h v ent (.inr rfl) true p tail
  cases tail

end Lantern.Proofs.X86_64.NodeEntryServing
