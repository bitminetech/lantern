import LanternProofs.X86_64.SeenAddBlock.Bounds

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
    (p : Ready e m a l s) (w : Bool) (q : Val) (hq : q ∈ shownBytes e w (data e l s a)) :
    if w then Writable m a q else Readable a q := by
  have he := p.data.entry ent
  have room' := room h v
  have out (x) (hx : Within (output e) 8 x) : stack e x :=
    slotIn h v 24 (by decide) x hx
  have inp (x) (hx : Within (query e) 48 x) : stack e x := by
    rw [stackIff h v]
    unfold query at hx
    rw [slotNat h v 72 (by decide)] at hx
    unfold Within at *
    omega

  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x,hx,hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  obtain ⟨hx,hw⟩ := List.mem_filter.mp hx
  rw [← beq_iff_eq.mp hw]
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have lt := List.mem_range.mp hj
  rcases Lantern.X86_64.RootLookup.allowed (child e l s) s.mem.read (callee e a)
      he a.count 0 (by rw [Nat.zero_add];exact Nat.le_refl _) x hx with rfl|rfl|⟨d,fit,rfl⟩|⟨d,fit,rfl⟩
  · have st := slotIn h v 112 (by decide) _ (slotByte h v 112 (by decide) j lt)
    have sp : (child e l s).cpu.regs.get .rsp = callAddr e := p.sp
    simp only [sp,callAddr,addr] at outside
    simp [st] at outside
  · have st := out _ (addr_within_sub p.data.outFits (by decide : 0+8 ≤ 8) lt)
    rw [Nat.add_zero] at st
    change (!decide (stack e (addr (output e)+addr j)) && _) = true at outside
    simp [st] at outside
  · exact ent.readTable (addr_within_sub he.tableFit fit lt)
  · have st := inp _ (addr_within_sub p.data.fits fit lt)
    change (!decide (stack e (addr (query e+d)+addr j)) && _) = true at outside
    simp [st] at outside

theorem vectorWithin {b : Nat} (ft : Fits b 32) {q : Val} (hq : q ∈ keyAccess e b) :
    Within b 32 q := by
  rcases List.mem_append.mp hq with h|h <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1 <;>
    have lt := List.mem_range.mp hi <;>
    unfold Within Fits addr at * <;>
    rw [← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] <;> omega

theorem input {b : Nat} (iw : InputWord a b) {q : Val} (hq : q ∈ visible e (addr b)) :
    Readable a q := iw.rd _ (BaseReward.withinVisible iw.fit hq)

theorem checkReads (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (p : Ready e m a l s)
    (q : Val) (hq : q ∈ reads e m a l s) : Readable a q := by
  rcases List.mem_append.mp hq with before|more
  · simp only [initialReads,List.mem_append] at before
    rcases before with ((((((x|x)|x)|x)|x)|x)|x)|x
    · exact input ent.pay x
    · exact input ent.time x
    · exact input (ent.header 40 (by decide) (by decide)) x
    · exact input (ent.header 48 (by decide) (by decide)) x
    · exact input (ent.key 0 (by decide) (by decide)) x
    · exact input (ent.key 8 (by decide) (by decide)) x
    · exact input (ent.key 16 (by decide) (by decide)) x
    · exact input (ent.key 24 (by decide) (by decide)) x
  rcases List.mem_append.mp more with mid|tail
  · exact allowed h v ent p false q mid
  unfold tailReads at tail
  split at tail
  · rcases List.mem_append.mp tail with limit|more
    · simp only [limitReads,List.mem_append] at limit
      rcases limit with x|x|x
      · exact input (ent.header 96 (by decide) (by decide)) x
      · exact input (ent.header 40 (by decide) (by decide)) x
      · exact input (ent.header 48 (by decide) (by decide)) x
    split at more
    · rcases List.mem_append.mp more with hdr|root
      · exact input (ent.header 40 (by decide) (by decide)) hdr
      exact .inr (.inl (vectorWithin ent.rootFit root))
    cases more
  cases tail

theorem checkWrites (h : Layout e a l) (v : Valid e m a) (ent : Entry m a) (p : Ready e m a l s)
    (q : Val) (hq : q ∈ stores e m a l s) : Writable m a q := by
  rcases List.mem_append.mp hq with mid|tail
  · exact allowed h v ent p true q mid
  have metadata (ok : sufficient m a) (h : q ∈ goodWrites e (dest m a)) : Writable m a q := by
    rcases List.mem_append.mp h with hh|hh
    · have d := ent.target (d:=32) ok (by decide) (by decide) (.inr (by decide))
      exact d.wr q (BaseReward.withinVisible d.fit hh)
    have d := ent.target (d:=40) ok (by decide) (by decide) (.inr (by decide))
    exact d.wr q (BaseReward.withinVisible d.fit hh)
  unfold tailWrites at tail
  split at tail
  · rename_i miss
    split at tail
    · rename_i lt
      have ok : sufficient m a := .inr lt
      rcases List.mem_append.mp tail with cnt|more
      · have d := ent.counter miss ok
        exact d.wr q (BaseReward.withinVisible d.fit cnt)
      rcases List.mem_append.mp more with key|update
      · have := ent.bounds ok
        exact ⟨ok,.inr ⟨miss,.inr (vectorWithin (by unfold Fits;omega) key)⟩⟩
      exact metadata ok update
    cases tail
  rename_i hit
  exact metadata (.inl hit) tail

end Lantern.Proofs.X86_64.SeenAddBlock
