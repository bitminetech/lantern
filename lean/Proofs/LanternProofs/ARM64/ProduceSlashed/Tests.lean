import LanternProofs.ARM64.ProduceSlashed.Blocks

namespace Lantern.ARM64.ProduceSlashed

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ProduceSlashed
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_node_eth1_check
  (value putValue putOther putPC putMemPC pcNext putMemValue putSameMem stackBase low wordCanRead wordCanWrite
   read64_eq_of_read8_eq read64_write64 r movz saveFirst setFp savePair loadPair loadFirst iRet saves restores put putMem moveZero retStep
   step_stp_sp_pre step_stp_sp_off step_ldp_sp_off step_ldp_sp_post step_add_imm_zero)
open Lantern.Proofs.ARM64.lantern_app_store_slot (event immOp regOp)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i p : Nat}
  {z : Record} {rs : List Record}

open Lantern.Proofs.ARM64.lantern_app_store_slot (get cmpStep)

theorem Core.follow (c : Core s a p rs) : Core s.advancePC a p rs :=
  ⟨c.idx,c.ptr,c.rem,c.out⟩
theorem Core.compare (c : Core s a p rs) (x y : BitVec 64) : Core (flags s x y) a p rs :=
  ⟨c.idx,c.ptr,c.rem,c.out⟩

theorem wordEq {n v : Nat} (hn : n < 2^64) (hv : v < 2^64) :
    addr n = addr v ↔ n = v := by
  rw [← BitVec.toNat_inj,addr,addr,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hv]

def propEvents (e : Env) (a : Args) (p : Nat) (z : Record) :=
  [rd e 15 a.index,rd e 16 (p+24),quiet e 17,quiet e 18] ++
    if hit a.key z then [] else [quiet e 19]

def attEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  [quiet e 22,quiet e 23,quiet e 24,callEvent e] ++ nestedLog e m a p z ++
    [rd e 26 a.out,quiet e 27]

def testEvents (e : Env) (m : Lantern.Reference.Memory) (a : Args) (p : Nat) (z : Record) :=
  [quiet e 11,rd e 12 p,quiet e 13,quiet e 14] ++
    if z.kind = 5 then propEvents e a p z else
      [quiet e 20,quiet e 21] ++ if z.kind = 6 then attEvents e m a p z else []

def Decided (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : State)
    (p : Nat) (z : Record) (rs : List Record) (evs : List Event) :=
  ∃ t, Ready e m a t (if hit a.key z then 36 else 28) ∧ Core t a p (z::rs) ∧ Prefix e s t evs

theorem proposer (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 5) (h : Ready e m a s 15) (c : Core s a p (z::rs)) :
    Decided e m a s p z rs (propEvents e a p z) := by
  let s15 := s
  have h15 := h
  let s16 := put s15 9 (addr a.key.toNat)
  have h16 : Ready e m a s16 16 := h15.write 9 (addr a.key.toNat) (by decide) (by decide)
  have w15 : Prefix e s15 s16 [rd e 15 a.index] := by
    have w := loadInput ha he h15 9 19 0 (he.index) (by simp (config := {decide := true}) only [s15, vf, vn, vj, putValue, putOther, c.idx] <;> first | exact BitVec.add_zero _ | exact wordPlus _ 0) rfl (by decide)
    rw [he.indexEq] at w
    exact w
  let s17 := put s16 10 (addr z.proposer.toNat)
  have h17 : Ready e m a s17 17 := h16.write 10 (addr z.proposer.toNat) (by decide) (by decide)
  have w16 : Prefix e s16 s17 [rd e 16 (p+24)] := by
    have w := loadInput ha he h16 10 20 24 (cur.proposer he hk) (by simp (config := {decide := true}) only [s15, s16, vf, vn, vj, putValue, putOther, c.ptr] <;> first | exact BitVec.add_zero _ | exact wordPlus _ 24) rfl (by decide)
    rw [(cur.head.proposer hk).2] at w
    exact w
  let s18 := flags s17 (addr z.proposer.toNat) (addr a.key.toNat)
  have h18 : Ready e m a s18 18 := h17.flags (addr z.proposer.toNat) (addr a.key.toNat)
  have w17 : Prefix e s17 s18 [quiet e 17] := by
    refine stepAt ha.1 h17.live h17.memory.ok.loaded h17.pc (by decide) (show instructions[17]! = regOp .SUBS .xzr (r 10) (r 9) from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h17.pc,h17.sp,rfl,rfl⟩) ?_
    rw [cmpStep]
    change flags s17 (value s17 10) (value s17 9) = _
    simp (config := {decide := true}) only [s15, s16, s17, vf, vn, vj, putValue, putOther] <;> rfl
  have c16 := c.scratch 9 (addr a.key.toNat) (by decide)
  have c17 := c16.scratch 10 (addr z.proposer.toNat) (by decide)
  have c18 := c17.compare (addr z.proposer.toNat) (addr a.key.toNat)
  have eq : addr z.proposer.toNat = addr a.key.toNat ↔ z.proposer = a.key := by
    rw [wordEq z.proposer.toNat_lt a.key.toNat_lt,UInt64.toNat_inj]
  unfold Decided propEvents
  by_cases b : z.proposer = a.key
  · have ht : hit a.key z = true := by simp [hit,hk,b]
    rw [ht,ite_eq_left rfl,ite_eq_left rfl]
    let s36 := s18.setPC (s18.pc+72)
    have h36 : Ready e m a s36 36 := h18.jump 72 (j := 36) (by rfl)
    have w18 : Prefix e s18 s36 [quiet e 18] := by
      refine stepAt ha.1 h18.live h18.memory.ok.loaded h18.pc (by decide) (show instructions[18]! = .bCond .EQ 72 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩) ?_
      dsimp only [s18];rw [eqStep,ite_eq_left (eq.mpr b)]
    have trace := (Prefix.append (Prefix.append (Prefix.append w15 w16) w17) w18)
    exact ⟨s36,h36,c18.jump _,trace⟩
  · have ht : hit a.key z = false := by simp [hit,hk,b]
    rw [ht,ite_eq_right (by decide),ite_eq_right (by decide)]
    let s19 := s18.advancePC
    have h19 : Ready e m a s19 19 := h18.follow
    have w18 : Prefix e s18 s19 [quiet e 18] := by
      refine stepAt ha.1 h18.live h18.memory.ok.loaded h18.pc (by decide) (show instructions[18]! = .bCond .EQ 72 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h18.pc,h18.sp,rfl,rfl⟩) ?_
      dsimp only [s18];rw [eqStep,ite_eq_right (mt eq.mp b)]
    let s28 := s19.setPC (s19.pc+36)
    have h28 : Ready e m a s28 28 := h19.jump 36 (j := 28) (by rfl)
    have w19 : Prefix e s19 s28 [quiet e 19] := by
      refine stepAt ha.1 h19.live h19.memory.ok.loaded h19.pc (by decide) (show instructions[19]! = .b 36 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h19.pc,h19.sp,rfl,rfl⟩) ?_
      exact branchStep _ _ _
    exact ⟨s28,h28,c18.follow.jump _,(Prefix.append (Prefix.append (Prefix.append (Prefix.append w15 w16) w17) w18) w19)⟩

theorem attester (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (hk : z.kind = 6) (h : Ready e m a s 22) (c : Core s a p (z::rs)) :
    Decided e m a s p z rs (attEvents e m a p z) := by
  let s22 := s
  have h22 := h
  let s23 := put s22 0 (addr a.index)
  have h23 : Ready e m a s23 23 := h22.write 0 (addr a.index) (by decide) (by decide)
  have w22 : Prefix e s22 s23 [quiet e 22] := by
    refine stepAt ha.1 h22.live h22.memory.ok.loaded h22.pc (by decide) (show instructions[22]! = copyReg 0 19 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h22.pc,h22.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s22 0 (value s22 19) = _
    simp (config := {decide := true}) only [s22, vf, vn, vj, putValue, putOther, c.idx] <;> rfl
  let s24 := put s23 1 (addr p)
  have h24 : Ready e m a s24 24 := h23.write 1 (addr p) (by decide) (by decide)
  have w23 : Prefix e s23 s24 [quiet e 23] := by
    refine stepAt ha.1 h23.live h23.memory.ok.loaded h23.pc (by decide) (show instructions[23]! = copyReg 1 20 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h23.pc,h23.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s23 1 (value s23 20) = _
    simp (config := {decide := true}) only [s22, s23, vf, vn, vj, putValue, putOther, c.ptr] <;> rfl
  let s25 := put s24 2 (addr a.out)
  have h25 : Ready e m a s25 25 := h24.write 2 (addr a.out) (by decide) (by decide)
  have w24 : Prefix e s24 s25 [quiet e 24] := by
    refine stepAt ha.1 h24.live h24.memory.ok.loaded h24.pc (by decide) (show instructions[24]! = copyReg 2 22 from rfl) rfl rfl
      (Event.mk.injEq .. |>.mpr ⟨h24.pc,h24.sp,rfl,rfl⟩) ?_
    rw [copyStep]
    change put s24 2 (value s24 22) = _
    simp (config := {decide := true}) only [s22, s23, s24, vf, vn, vj, putValue, putOther, c.out] <;> rfl
  have c25 : Core s25 a p (z::rs) :=
    ((c.scratch 0 (addr a.index) (by decide)).scratch 1 (addr p) (by decide)).scratch 2 (addr a.out) (by decide)
  obtain ⟨s26,h26,c26,result,w25⟩ := invoke ha he cur hk h25 c25
    (by simp (config := {decide := true}) only [s22, s23, s24, s25, vf, vn, vj, putValue, putOther]) (by simp (config := {decide := true}) only [s22, s23, s24, s25, vf, vn, vj, putValue, putOther]) (by simp (config := {decide := true}) only [s22, s23, s24, s25, vf, vn, vj, putValue, putOther])
  have read : s26.mem.canRead (addr a.out) 8 = true := by
    apply wordCanRead _ _ _ h26.memory.ok.perm h26.memory.ok.lazy
    intro j hj
    exact (ha.2.writePerm _ (addr_within_sub he.outFit (by decide : 0+8 ≤ 8) hj)).1
  let s27 := put s26 9 (addr (hit a.key z).toNat)
  have h27 : Ready e m a s27 27 := h26.write 9 (addr (hit a.key z).toNat) (by decide) (by decide)
  have w26 : Prefix e s26 s27 [rd e 26 a.out] := by
    refine stepAt ha.1 h26.live h26.memory.ok.loaded h26.pc (by decide)
      (show instructions[26]! = field 9 22 0 from rfl) rfl rfl ?_ ?_
    · change Event.mk s26.pc s26.sp [⟨false,value s26 22+0#64,8⟩] none = _
      rw [h26.pc,h26.sp,c26.out,BitVec.add_zero];rfl
    · have loc : get s26 22 + 0 = addr a.out := (BitVec.add_zero _).trans c26.out
      rw [loadField _ _ _ _ _ (by rw [loc];exact read), loc, result]
  have c27 := c26.scratch 9 (addr (hit a.key z).toNat) (by decide)
  have result27 : value s27 9 = addr (hit a.key z).toNat := putValue _ _ _ (by decide)
  unfold Decided
  cases ht : hit a.key z with
  | false =>
    let s28 := s27.advancePC
    have h28 : Ready e m a s28 28 := h27.follow
    have w27 : Prefix e s27 s28 [quiet e 27] := by
      refine stepAt ha.1 h27.live h27.memory.ok.loaded h27.pc (by decide) (show instructions[27]! = .cbz .W64 true (r 9) 36 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩) ?_
      rw [cbnz,result27,ht,ite_eq_left (by decide)]
    refine ⟨s28,h28,c27.follow,?_⟩
    have w := (Prefix.append (Prefix.append (Prefix.append (Prefix.append (Prefix.append w22 w23) w24) w25) w26) w27)
    simpa only [attEvents,List.append_assoc,List.cons_append,List.nil_append] using w
  | true =>
    let s36 := s27.setPC (s27.pc+36)
    have h36 : Ready e m a s36 36 := h27.jump 36 (j := 36) (by rfl)
    have w27 : Prefix e s27 s36 [quiet e 27] := by
      refine stepAt ha.1 h27.live h27.memory.ok.loaded h27.pc (by decide) (show instructions[27]! = .cbz .W64 true (r 9) 36 from rfl) rfl rfl
        (Event.mk.injEq .. |>.mpr ⟨h27.pc,h27.sp,rfl,rfl⟩) ?_
      rw [cbnz,result27,ht,ite_eq_right (by decide)]
    refine ⟨s36,h36,c27.jump _,?_⟩
    have w := (Prefix.append (Prefix.append (Prefix.append (Prefix.append (Prefix.append w22 w23) w24) w25) w26) w27)
    simpa only [attEvents,List.append_assoc,List.cons_append,List.nil_append] using w

end Lantern.ARM64.ProduceSlashed
