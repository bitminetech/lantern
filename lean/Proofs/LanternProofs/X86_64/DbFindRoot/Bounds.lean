import LanternProofs.X86_64.DbFindRoot.Return

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

open BaseReward (withinVisible)
def reads (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  shownBytes e false (data e l m a) ++ tailReads e m a

def stores (e : Contract.Env) (m : Memory) (a : Args) (l : Site) :=
  shownBytes e true (data e l m a) ++ visible e (addr a.out)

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
    (w : Bool) (q : Val) (hq : q ∈ shownBytes e w (data e l m a)) :
    if w then Writable a q else DbFind.Readable a q := by
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp hj
  rcases Lantern.X86_64.DbFind.allowed (model e l) m a ent.toEntry x hx with
      rfl | rfl | ⟨d,fit,rfl⟩ | ⟨d,fit,rfl⟩
  · have st := slotIn h v 32 (by decide) _ (slotByte h v 32 (by decide) j lt)
    rw [modelSP] at outside
    unfold callAddr addr at outside
    simp [st] at outside
  · exact addr_within_sub ent.outFits (by decide : 0 + 8 ≤ 8) lt
  · exact Or.inl (addr_within_sub ent.tableFit fit lt)
  · exact Or.inr (addr_within_sub ent.queryFit fit lt)

theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ reads e m a l) : Readable a p := by
  rcases List.mem_append.mp hp with inner|tail
  · exact .inl (allowed h v ent false p inner)
  rcases List.mem_append.mp tail with ix|first
  · exact .inr (withinVisible ent.outFits ix)
  split at first
  · cases first
  exact .inl (ent.readFirst _ (withinVisible ent.firstFit first))

theorem checkWrites (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Val) (hp : p ∈ stores e m a l) : Writable a p := by
  rcases List.mem_append.mp hp with inner|tail
  · exact allowed h v ent true p inner
  exact withinVisible ent.outFits tail

end Lantern.Proofs.X86_64.DbFindRoot
