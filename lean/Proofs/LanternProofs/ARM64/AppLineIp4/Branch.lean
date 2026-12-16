import LanternProofs.ARM64.AppLineIp4.Trace

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

theorem diffZero (x y : BitVec 64) : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    exact (BitVec.sub_add_cancel x y).symm.trans ((congrArg (· + y) h).trans (BitVec.zero_add y))
  · rintro rfl;exact BitVec.sub_self x

theorem countdown (ha : admitted e m a) (h : At e a s k) (d to : Nat) (off : BitVec 64)
    (enc : Enc k (.cbz .W64 true (r d) off)) (dest : addr k*4+off = addr to*4)
    (q : Nat) (lim : q < 2^64) (val : get s d = addr q) :
    let j := if q = 0 then k+1 else to
    Fragment e s (s.setPC (pcAt e j)) (quiet e k) := by
  intro j
  apply one ha.1 enc h.code h.run h.pc rfl rfl
  · have test : get s d = 0 ↔ q = 0 := by
      rw [val,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim];rfl
    have taken : s.pc + off = pcAt e to := by
      rw [h.pc]
      unfold pcAt
      rw [BitVec.add_assoc,show addr (4*k) + off = addr (4*to) by
        unfold addr at *;rw [Nat.mul_comm,Nat.mul_comm 4,BitVec.ofNat_mul,BitVec.ofNat_mul];exact dest]
    have br : e.prog.evalInst (.cbz .W64 true (r d) off) s =
        (if get s d = 0 then s.advancePC else s.setPC (s.pc+off)) := by
      change _ = (if s.readReg64 (r d) = 0 then _ else _)
      simp [Program.evalInst,execInstWithSvc,State.readReg,beq_iff_eq,ne_eq,ite_not]
    rw [br]
    simp only [test,taken,j]
    split
    · exact congrArg s.setPC (advancePcAt h.pc)
    · rfl
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩


theorem conditionEq (p : Program) (s : State) (off : BitVec 64) :
    p.evalInst (.bCond .EQ off) s =
      if s.pstate.z = true then s.setPC (s.pc + off) else s.advancePC := by
  simp [Program.evalInst,execInstWithSvc,ConditionHolds]
  split <;> simp_all

theorem finalOctet (ha : admitted e m a) (h : At e a s 7)
    (x : Nat) (hx : x < 2^64) (val : get s 12 = addr x)
    (j : Nat) (branchEq : j = if x = 4 then 10 else 9)
    (tail : Trail) (next : ∀ t, At e a t j → t.mem = s.mem →
      (∀ r, get t r = get s r) → Play e m a t tail) :
    Play e m a s (quiet e 7 :: quiet e 8 :: tail) := by
  let ps := (AddWithCarry64 (addr x) (~~~(addr 4)) true).2
  let b := (s.setPState ps).advancePC
  have f : Fragment e s b (quiet e 7) := by
    apply one (op := cmpN 12 4) (i := 7) ha.1 (by decide) h.code h.run h.pc rfl rfl
    · rw [cmpStepN,val];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have H : At e a b 8 := h.test ps
  have take : b.pc + (8 : BitVec 64) = pcAt e 10 := by
    rw [H.pc,pcAt,BitVec.add_assoc];rfl
  have test : b.pstate.z = true ↔ x = 4 := by
    change (AddWithCarry64 (addr x) (~~~(addr 4)) true).2.z = true ↔ _
    rw [subZ,beq_iff_eq,diffZero,← BitVec.toNat_inj,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have step : e.prog.evalInst (.bCond .EQ (8)) b = b.setPC (pcAt e j) := by
    rw [conditionEq,take,branchEq]
    simp only [test]
    split
    · rfl
    · exact congrArg b.setPC (advancePcAt H.pc)
  obtain ⟨t,w,rest⟩ := branchAt ha H (.bCond .EQ (8)) (by decide) rfl rfl j step
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩) tail next
  exact ⟨t,f _ _ w,rest⟩

theorem moreDigits (ha : admitted e m a) (h : At e a s 16)
    (x : Nat) (hx : x < 2^64) (val : get s 9 = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 10 else 17)
    (tail : Trail) (next : ∀ t, At e a t j → t.mem = s.mem →
      (∀ r, get t r = get s r) → Play e m a t tail) :
    Play e m a s (quiet e 16 :: tail) := by
  have f := countdown ha h 9 10 (-24) (by decide) (by decide) x hx val
  rw [ite_not] at branchEq
  rw [← branchEq] at f
  obtain ⟨t,w,rest⟩ := next _ (h.jump j) rfl (fun _ => rfl)
  exact ⟨t,f _ _ w,rest⟩

theorem full (ha : admitted e m a) (h : At e a s 17)
    (x : Nat) (hx : x < 2^64) (val : get s 11 = addr x)
    (j : Nat) (branchEq : j = if 512 ≤ x then 26 else 19)
    (tail : Trail) (next : ∀ t, At e a t j → t.mem = s.mem →
      (∀ r, get t r = get s r) → Play e m a t tail) :
    Play e m a s (quiet e 17 :: quiet e 18 :: tail) := by
  let ps := (AddWithCarry64 (addr x) (~~~(addr 512)) true).2
  let b := (s.setPState ps).advancePC
  have f : Fragment e s b (quiet e 17) := by
    apply one (op := cmpN 11 512) (i := 17) ha.1 (by decide) h.code h.run h.pc rfl rfl
    · rw [cmpStepN,val];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have H : At e a b 18 := h.test ps
  have take : b.pc + (32 : BitVec 64) = pcAt e 26 := by
    rw [H.pc,pcAt,BitVec.add_assoc];rfl
  have test : b.pstate.c = true ↔ 512 ≤ x := by
    change (AddWithCarry64 (addr x) (~~~(addr 512)) true).2.c = true ↔ _
    rw [subC,decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have step : e.prog.evalInst (.bCond .CS (32)) b = b.setPC (pcAt e j) := by
    rw [conditionHs,take,branchEq]
    simp only [test]
    split
    · rfl
    · exact congrArg b.setPC (advancePcAt H.pc)
  obtain ⟨t,w,rest⟩ := branchAt ha H (.bCond .CS (32)) (by decide) rfl rfl j step
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩) tail next
  exact ⟨t,f _ _ w,rest⟩

theorem moreBytes (ha : admitted e m a) (h : At e a s 23)
    (x : Nat) (hx : x < 2^64) (val : get s 13 = addr x)
    (j : Nat) (branchEq : j = if x ≠ 0 then 17 else 24)
    (tail : Trail) (next : ∀ t, At e a t j → t.mem = s.mem →
      (∀ r, get t r = get s r) → Play e m a t tail) :
    Play e m a s (quiet e 23 :: tail) := by
  have f := countdown ha h 13 17 (-24) (by decide) (by decide) x hx val
  rw [ite_not] at branchEq
  rw [← branchEq] at f
  obtain ⟨t,w,rest⟩ := next _ (h.jump j) rfl (fun _ => rfl)
  exact ⟨t,f _ _ w,rest⟩

theorem nextOctet (ha : admitted e m a) (h : At e a s 24)
    (x : Nat) (hx : x < 2^64) (val : get s 12 = addr x)
    (j : Nat) (branchEq : j = if x < 4 then 3 else 26)
    (tail : Trail) (next : ∀ t, At e a t j → t.mem = s.mem →
      (∀ r, get t r = get s r) → Play e m a t tail) :
    Play e m a s (quiet e 24 :: quiet e 25 :: tail) := by
  let ps := (AddWithCarry64 (addr x) (~~~(addr 4)) true).2
  let b := (s.setPState ps).advancePC
  have f : Fragment e s b (quiet e 24) := by
    apply one (op := cmpN 12 4) (i := 24) ha.1 (by decide) h.code h.run h.pc rfl rfl
    · rw [cmpStepN,val];rfl
    · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,rfl,rfl⟩
  have H : At e a b 25 := h.test ps
  have take : b.pc + (-88 : BitVec 64) = pcAt e 3 := by
    rw [H.pc,pcAt,BitVec.add_assoc];rfl
  have test : b.pstate.c = false ↔ x < 4 := by
    change (AddWithCarry64 (addr x) (~~~(addr 4)) true).2.c = false ↔ _
    rw [subC,decide_eq_false_iff_not,Nat.not_le,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hx] <;> rfl
  have step : e.prog.evalInst (.bCond .CC (-88)) b = b.setPC (pcAt e j) := by
    rw [conditionLo,take,branchEq]
    simp only [test]
    split
    · rfl
    · exact congrArg b.setPC (advancePcAt H.pc)
  obtain ⟨t,w,rest⟩ := branchAt ha H (.bCond .CC (-88)) (by decide) rfl rfl j step
    (Event.mk.injEq .. |>.mpr ⟨H.pc,H.sp,rfl,rfl⟩) tail next
  exact ⟨t,f _ _ w,rest⟩


end Lantern.ARM64.AppLineIp4
