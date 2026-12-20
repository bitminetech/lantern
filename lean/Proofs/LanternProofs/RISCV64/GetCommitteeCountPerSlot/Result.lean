import LanternProofs.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Cycle


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)

open Lantern.RISCV64.lantern_get_seed (isRetInst)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

open ForkDataRoot (Put)
abbrev finalPos (e : Setup) (k : Nat) := (if e.pr = .mainnet then 410 else 404) + k

def resultLog (e : Setup) (pr : Preset) (n : Nat) :=
  [quiet e (pos e 30),quiet e (pos e 34),quiet e (finalPos e 0)] ++
  (if (divided pr n).toNat < maximum pr then [] else [quiet e (finalPos e 4)]) ++
  [quiet e (finalPos e 6)] ++
  if capped pr n ≠ 0 then [] else [quiet e (finalPos e 10)]

theorem exec402 (ha : Admitted e m a) (h : Ready e (pos e 30) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (pos e 34) v t ∧ Segment e u s v t [quiet e (pos e 30)] ∧
      Put s t 5 (s.reg 5 >>> divisorShift e.pr) := by
  apply write32 ha h (by unfold pos;cases e.pr <;> decide) (by unfold pos;cases e.pr <;> decide)
    (i402 e.pr)
    (by unfold pos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    ?_ ?_ (by cases e.pr <;> rfl) 5 (by decide) _ (by cases e.pr <;> rfl)
  · exact Event.mk.injEq .. |>.mpr ⟨by cases e.pr <;> exact h.pc,by cases e.pr <;> exact sp,by cases e.pr <;> rfl,by cases e.pr <;> rfl⟩
  · have dec := decode402 e.pr (deltas e.layout e.pr) u h.board
    rw [show pos e 30 = (if e.pr = .mainnet then 402 else 398) by unfold pos;cases e.pr <;> rfl]
    exact dec
  · cases e.pr
    · exact lantern_store_size.retireSrl u s h.agree h.board 5 5 12
    · exact lantern_store_size.retireSrl u s h.agree h.board 5 5 5

theorem exec414 (ha : Admitted e m a) (h : Ready e (finalPos e 4) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (finalPos e 6) v t ∧ Segment e u s v t [quiet e (finalPos e 4)] ∧
      Put s t 5 (s.reg 6) := by
  apply write16 ha h (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide)
    (by unfold finalPos;cases e.pr <;> decide) i414
    (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    ?_ ?_ rfl 5 (by decide) _ rfl
  · exact Event.mk.injEq .. |>.mpr ⟨by cases e.pr <;> exact h.pc,by cases e.pr <;> exact sp,by cases e.pr <;> rfl,by cases e.pr <;> rfl⟩
  · have dec := decode414 e.pr (deltas e.layout e.pr) u h.board
    rw [show finalPos e 4 = (if e.pr = .mainnet then 414 else 408) by unfold finalPos;cases e.pr <;> rfl]
    exact dec
  · exact lantern_seen_size.retireCMv u s h.agree h.board 5 6

theorem exec420 (ha : Admitted e m a) (h : Ready e (finalPos e 10) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (finalPos e 12) v t ∧ Segment e u s v t [quiet e (finalPos e 10)] ∧
      Put s t 5 (1) := by
  apply write16 ha h (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide)
    (by unfold finalPos;cases e.pr <;> decide) i420
    (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    ?_ ?_ rfl 5 (by decide) _ rfl
  · exact Event.mk.injEq .. |>.mpr ⟨by cases e.pr <;> exact h.pc,by cases e.pr <;> exact sp,by cases e.pr <;> rfl,by cases e.pr <;> rfl⟩
  · have dec := decode420 e.pr (deltas e.layout e.pr) u h.board
    rw [show finalPos e 10 = (if e.pr = .mainnet then 420 else 414) by unfold finalPos;cases e.pr <;> rfl]
    exact dec
  · exact lantern_seen_size.retireCLi u s h.agree h.board 5 1


theorem exec406 (ha : Admitted e m a) (h : Ready e (pos e 34) u s) (sp : s.reg 2 = addr (frame e)) :
    ∃ v t, Ready e (finalPos e 0) v t ∧ Segment e u s v t [quiet e (pos e 34)] ∧
      Put s t 6 (addr (maximum e.pr)) := by
  have dec := decode406 e.pr (deltas e.layout e.pr) u h.board
  cases hp : e.pr <;> rw [hp] at dec
  · rw [show finalPos e 0 = pos e 34 + 4 by unfold finalPos pos;rw [hp];rfl]
    refine write32 ha h (by unfold pos;rw [hp];decide) (by unfold pos;rw [hp];decide)
      (i406 .mainnet) (by unfold pos;rw [hp];simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pos;rw [hp];exact dec) (lantern_validator_room.retireAddi u s h.agree h.board 6 0 64) rfl 6 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  · rw [show finalPos e 0 = pos e 34 + 2 by unfold finalPos pos;rw [hp];rfl]
    refine write16 ha h (by unfold pos;rw [hp];decide) (by unfold pos;rw [hp];decide)
      (by unfold pos;rw [hp];decide) (i406 .minimal) (by unfold pos;rw [hp];simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
      (by unfold pos;rw [hp];exact dec) (lantern_seen_size.retireCLi u s h.agree h.board 6 4) rfl 6 (by decide) _ rfl
      (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)

private theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have hb : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]; simp [h]
  exact congrArg BitVec.ofBool hb

private theorem mod2_add_even {a b : Addr} (ha : a.toNat % 2 = 0) (hb : b.toNat % 2 = 0) :
    (a + b).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem jump410 (ha : Admitted e m a) (h : Ready e (finalPos e 0) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : (s.reg 5).toNat < (s.reg 6).toNat ↔ flag) :
    ∃ v t, Ready e (if flag then finalPos e 6 else finalPos e 4) v t ∧
      Segment e u s v t [quiet e (finalPos e 0)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold finalPos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : finalPos e 0 % 2 = 0 := by unfold finalPos;cases e.pr <;> decide
    omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBltu u s h.agree h.board 5 6 6 (access0_of_mod2 (mod2_add_even hp (by decide)))
  have rt : Retired u s 4 i410 := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i410 =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 6 6 .BLTU) := by
      change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (6#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if (s.reg 5).toNat < (s.reg 6).toNat then s.pc + (6#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then finalPos e 6 else finalPos e 4)}
  have cpu : cpuStep s i410 = t := by
    change (if decide ((s.reg 5).toNat < (s.reg 6).toNat) then {s with pc := s.pc + (6#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold finalPos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  have dec := decode410 e.pr (deltas e.layout e.pr) u h.board
  rw [← show finalPos e 0 = (if e.pr = .mainnet then 410 else 404) by unfold finalPos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide)
    _ (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (finalPos e 0)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩

theorem jump416 (ha : Admitted e m a) (h : Ready e (finalPos e 6) u s)
    (sp : s.reg 2 = addr (frame e)) (flag : Prop) [Decidable flag] (test : s.reg 5 ≠ s.reg 0 ↔ flag) :
    ∃ v t, Ready e (if flag then finalPos e 12 else finalPos e 10) v t ∧
      Segment e u s v t [quiet e (finalPos e 6)] ∧ t.mem = s.mem ∧ ∀ r, t.reg r = s.reg r := by
  have hp : s.pc.toNat % 2 = 0 := by
    rw [h.pc,pcNat h.code (by unfold finalPos;cases e.pr <;> decide)]
    have := h.code.aligned
    have even : finalPos e 6 % 2 = 0 := by unfold finalPos;cases e.pr <;> decide
    omega
  obtain ⟨v,w,b,ag,sys⟩ := lantern_validator_room.retireBne u s h.agree h.board 5 0 6 (by decide) hp
  have rt : Retired u s 4 i416 := by
    refine ⟨v,w,b,?_,sys⟩
    have eq : cpuStep s i416 =
        lantern_validator_room.cpuStep s (lantern_validator_room.branch 5 0 6 .BNE) := by
      change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (6#13).signExtend 64} else cpuAdvance s 4) =
        {s with pc := if s.reg 5 ≠ s.reg 0 then s.pc + (6#13).signExtend 64 else (cpuAdvance s 4).pc}
      simp only [decide_eq_true_eq];split <;> rfl
    rw [eq];exact ag
  let t := {s with pc := start e + addr (if flag then finalPos e 12 else finalPos e 10)}
  have cpu : cpuStep s i416 = t := by
    change (if decide (s.reg 5 ≠ s.reg 0) then {s with pc := s.pc + (6#13).signExtend 64} else cpuAdvance s 4) = _
    simp only [decide_eq_true_eq,test]
    by_cases yes : flag
    · simp only [t,yes,↓reduceIte,h.pc,BitVec.add_assoc];unfold finalPos;cases e.pr <;> rfl
    · simp only [t,yes,↓reduceIte];exact congrArg (fun pc => {s with pc := pc}) (StateCopySize.advanceAt h.pc 4)
  have dec := decode416 e.pr (deltas e.layout e.pr) u h.board
  rw [← show finalPos e 6 = (if e.pr = .mainnet then 416 else 410) by unfold finalPos;cases e.pr <;> rfl] at dec
  obtain ⟨v,l,w⟩ := execute32 ha h (by unfold finalPos;cases e.pr <;> decide) (by unfold finalPos;cases e.pr <;> decide)
    _ (by unfold finalPos;cases e.pr <;> simp (config := {decide := true}) only [beginAt,half,halfAt,linkedByte,seedSite,keySite,findSite,Nat.reduceAdd,↓reduceIte])
    dec rt rfl cpu h.code (quiet e (finalPos e 6)) (Event.mk.injEq .. |>.mpr ⟨h.pc,sp,rfl,rfl⟩)
  exact ⟨_,_,⟨l,rfl⟩,w,rfl,fun _ => rfl⟩


theorem finishCount (ha : Admitted e m a) (ok : Completed m a n)
    (h : Ready e (pos e 30) u s) (sp : s.reg 2 = addr (frame e)) (val : s.reg 5 = addr n) :
    ∃ v t, Ready e (finalPos e 12) v t ∧ Segment e u s v t (resultLog e a.preset n) ∧
      t.mem = s.mem ∧ t.reg 5 = addr (answer m a) ∧ ∀ k, k ≠ 5 → k ≠ 6 → t.reg k = s.reg k := by
  obtain ⟨u1,s1,h1,p0,x0⟩ := exec402 ha h sp
  obtain ⟨u2,s2,h2,p1,x1⟩ := exec406 ha h1 ((x0.other 2 (by decide)).trans sp)
  have sp2 := (x1.other 2 (by decide)).trans ((x0.other 2 (by decide)).trans sp)
  have down : s2.reg 5 = divided a.preset n := by
    rw [x1.other 5 (by decide),x0.value,val,ha.preset];rfl
  have cap := x1.value
  rw [ha.preset] at cap
  obtain ⟨u3,s3,h3,p2,m2,r2⟩ := jump410 ha h2 sp2 ((divided a.preset n).toNat < maximum a.preset)
    (by rw [down,cap,maximumNat])
  have sp3 := (r2 2).trans sp2
  let head := [quiet e (pos e 30),quiet e (pos e 34),quiet e (finalPos e 0)] ++
    (if (divided a.preset n).toNat < maximum a.preset then [] else [quiet e (finalPos e 4)])
  have headRun : ∃ w t, Ready e (finalPos e 6) w t ∧ Segment e u s w t head ∧ t.mem = s.mem ∧
      t.reg 5 = capped a.preset n ∧ ∀ k, k ≠ 5 → k ≠ 6 → t.reg k = s.reg k := by
    have reg (k : Reg) (n5 : k ≠ 5) (n6 : k ≠ 6) : s3.reg k = s.reg k :=
      (r2 k).trans ((x1.other k n6).trans (x0.other k n5))
    have mem := m2.trans (x1.mem.trans x0.mem)
    by_cases small : (divided a.preset n).toNat < maximum a.preset
    · rw [ite_eq_left small] at h3
      refine ⟨u3,s3,h3,?_,mem,?_,reg⟩
      · unfold head;rw [ite_eq_left small];exact p0.join (p1.join p2)
      · rw [capped,ite_eq_left small,r2,down]
    · rw [ite_eq_right small] at h3
      obtain ⟨u4,s4,h4,p3,x3⟩ := exec414 ha h3 sp3
      refine ⟨u4,s4,h4,?_,x3.mem.trans mem,?_,fun k n5 n6 => (x3.other k n5).trans (reg k n5 n6)⟩
      · unfold head;rw [ite_eq_right small];exact p0.join (p1.join (p2.join p3))
      · rw [capped,ite_eq_right small,x3.value,r2,cap]
  obtain ⟨v,t,ht,headPath,mem,value,reg⟩ := headRun
  have sp4 := (reg 2 (by decide) (by decide)).trans sp
  obtain ⟨u5,s5,h5,p4,m4,r4⟩ := jump416 ha ht sp4 (capped a.preset n ≠ 0)
    (by rw [value,show t.reg 0 = 0 from rfl])
  have mem5 := m4.trans mem
  have reg5 (k : Reg) (n5 : k ≠ 5) (n6 : k ≠ 6) := (r4 k).trans (reg k n5 n6)
  by_cases nz : capped a.preset n ≠ 0
  · rw [ite_eq_left nz] at h5
    refine ⟨u5,s5,h5,?_,mem5,?_,reg5⟩
    · unfold resultLog;rw [ite_eq_left nz,List.append_nil];exact headPath.join p4
    · rw [r4,value,← capResult ok,ite_eq_right nz]
  · rw [ite_eq_right nz] at h5
    obtain ⟨u6,s6,h6,p5,x5⟩ := exec420 ha h5 ((r4 2).trans sp4)
    refine ⟨u6,s6,h6,?_,x5.mem.trans mem5,?_,fun k n5 n6 => (x5.other k n5).trans (reg5 k n5 n6)⟩
    · unfold resultLog;rw [ite_eq_right nz,List.append_assoc _ [_] [_]];exact headPath.join (p4.join p5)
    · rw [x5.value,← capResult ok,ite_eq_left (Classical.byContradiction nz)]

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
