import LanternProofs.RISCV64.lantern_node_eth1_check.Publish

namespace Lantern.Proofs.RISCV64.lantern_node_eth1_check

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 12000

def loadHalf (n : Nat) : BitVec 16 :=
  #[0x6082,0x64a2,0x6942,0x69e2,0x7a02,0x7aa2,0x7b42,0x7be2,0x6c06,0x6ca6,0x6d46][n]!

theorem loadDecoded (n : Fin 11) (m : SailMachine) (board : ScalarBoard m) :
    (ext_decode_compressed (loadHalf n.val)).run m = .ok (spLoad (startHalf n.val) (saveReg n.val)) m := by
  obtain ⟨n,hn⟩ := n
  rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
  | exact decode_6082 m board
  | exact decode_64a2 m board
  | exact decode_6942 m board
  | exact decode_69e2 m board
  | exact decode_7a02 m board
  | exact decode_7aa2 m board
  | exact decode_7b42 m board
  | exact decode_7be2 m board
  | exact decode_6c06 m board
  | exact decode_6ca6 m board
  | exact decode_6d46 m board

theorem loadEncoding (p : Preset) (f : Fork) (n : Fin 11) :
    AtHalf p f (flagEnd p f+10+2*n.val) (loadHalf n.val) := by
  cases p <;> cases f <;> decide +revert

theorem restoreEncoding (p : Preset) (f : Fork) :
    AtHalf p f (flagEnd p f+10+22) 0x6125 ∧
      AtHalf p f (flagEnd p f+10+24) 0x8082 := by
  cases p <;> cases f <;> decide

theorem saveRegOk (n : Fin 11) :
    saveReg n.val ≠ 0#5 ∧ saveReg n.val ≠ 2#5 ∧ saveReg n.val ≠ 5#5 ∧ saveReg n.val ≠ 6#5 ∧
      saveReg n.val ≠ 7#5 ∧ saveReg n.val ≠ 10#5 ∧ saveReg n.val ≠ 17#5 := by decide +revert

def loadRows (e : Env) (a : Args) (n : Nat) : List Event :=
  (List.range n).map fun k => row e (publishEnd a+2*k) (low e) [⟨false,slot e (8*k),8⟩]

def leaveRows (e : Env) (a : Args) : List Event :=
  loadRows e a 11 ++ [row e (publishEnd a+22) (low e), row e (publishEnd a+24) (e.cpu.reg 2#5)]

theorem loadStackSlot {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (n : Nat) (hn : n < 11) (s : Cursor e a (publishEnd a+2*n)) (h : Leaving m s) :
    ∃ t : Cursor e a (publishEnd a+2*(n+1)),
      Segment s [row e (publishEnd a+2*n) (low e) [⟨false,slot e (8*n),8⟩]] t ∧ Leaving m t := by
  let k : Fin 11 := ⟨n,hn⟩
  let d := saveReg n
  let ins := spLoad (startHalf n) d
  have enc := loadEncoding a.preset a.fork k
  have loc : s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3) = slot e (8*n) := by
    rw [h.sp, show (startHalf n).zeroExtend 64 <<< 3 = addr (8*n) from slotScale k]
    exact slotAddress e _
  have geom := slotGeom ha (n := 8*n) (by omega) (by omega)
  have done : Stepped s ins := step_spLoad _ _ _ _ _ _ enc.1 enc.2 _ enc.3 enc.4 _ _
    (loadDecoded k _ s.board) s.board s.agrees s.code (readImage ha) s.pc
    (loc.symm ▸ geom.1) (loc.symm ▸ geom.2.1) (loc.symm ▸ geom.2.2)
  have restore : cpuStep s.cpu ins = cpuPut (cpuAdvance s.cpu 2) d (e.cpu.reg d) := by
    change cpuPut _ _ (read64Mem s.cpu.mem (s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3))) = _
    rw [loc, h.memory.saved n hn]
  have data : accesses s.cpu ins = [⟨false,slot e (8*n),8⟩] := by
    change [DataAccess.mk false (s.cpu.reg 2#5 + ((startHalf n).zeroExtend 64 <<< 3)) 8] = _
    rw [loc]
  obtain ⟨t,walked,ht⟩ := putNext s ins 2 d _ _ _ done rfl h.sp data restore
  obtain ⟨d0,d2,d5,d6,d7,d10,d17⟩ := saveRegOk k
  have keep (r : Reg) : t.cpu.reg r = s.cpu.reg r := by
    rw [ht]
    by_cases eq : r = d
    · subst r
      exact (putSelf _ _ _ _ d0).trans (h.kept d d2 d5 d6 d7 d10 d17).symm
    · exact putOther _ _ _ _ _ eq
  exact ⟨t, walked, ⟨(keep 2#5).trans h.sp, fun r h₂ h₅ h₆ h₇ h₁₀ h₁₇ =>
    (keep r).trans (h.kept r h₂ h₅ h₆ h₇ h₁₀ h₁₇), (keep 10#5).trans h.status,
    by rw [ht,cpuPut_mem,cpuAdvance_mem]; exact h.memory⟩⟩

theorem loadStack {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : Cursor e a (publishEnd a)) (h : Leaving m s) (n : Nat) (hn : n ≤ 11) :
    ∃ t : Cursor e a (publishEnd a+2*n), Segment s (loadRows e a n) t ∧ Leaving m t := by
  induction n with
  | zero =>
    have eq : publishEnd a+2*0 = publishEnd a := by simp
    subst_vars
    exact ⟨s, ⟨fun _ _ _ h => h, fun _ _ => rfl⟩, h⟩
  | succ n ih =>
    obtain ⟨u,seg,hu⟩ := ih (by omega)
    obtain ⟨t,step,ht⟩ := loadStackSlot ha n (by omega) u hu
    refine ⟨t,?_ ,ht⟩
    simpa only [loadRows,List.range_succ,List.map_append,List.map_singleton] using seg.append step

structure Exited (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pre : Cursor e a (publishEnd a+24))
    (f : Final) : Prop where
  beforeSP : pre.cpu.reg 2#5 = e.cpu.reg 2#5
  beforeLink : pre.cpu.reg 1#5 = e.cpu.reg 1#5
  returnCpu : f.cpu = cpuStep pre.cpu cret
  abi : Returned e f
  sys : SystemRegistersAgree pre.sail f.sail
  output : PublishedMem e m a f.cpu.mem
  status : f.cpu.reg 10#5 = 0

theorem finish {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : Cursor e a (publishEnd a+22)) (h : Leaving m s) :
    ∃ (pre : Cursor e a (publishEnd a+24)) (f : Final),
      Segment s [row e (publishEnd a+22) (low e)] pre ∧ Exited e m a pre f ∧
      SailWalk e.canRead pre.sail pre.cpu f.sail f.cpu [row e (publishEnd a+24) (e.cpu.reg 2#5)] := by
  obtain ⟨rel, ret⟩ := restoreEncoding a.preset a.fork
  have done : Stepped s release :=
    step_adjustSp _ _ _ _ _ _ rel.1 rel.2 _ rel.3 rel.4 true (decode_6125 _ s.board)
      s.board s.agrees s.code (readImage ha) s.pc
  have eq : cpuStep s.cpu release = cpuPut (cpuAdvance s.cpu 2) 2 (e.cpu.reg 2#5) := by
    change cpuPut _ _ (s.cpu.reg 2#5+96) = _
    rw [h.sp,lowEq ha]
    have cancel : e.cpu.reg 2#5-96+96 = e.cpu.reg 2#5 := by bv_omega
    rw [cancel]
  obtain ⟨pre, segment, hp⟩ := putNext s release 2 2 _ _ [] done rfl h.sp rfl eq
  have rsp : pre.cpu.reg 2#5 = e.cpu.reg 2#5 := hp.symm ▸ putSelf _ _ _ _ (by decide)
  have other (r : Reg) (hne : r ≠ 2#5) : pre.cpu.reg r = s.cpu.reg r := hp.symm ▸ putOther _ _ _ _ _ hne
  have ra : pre.cpu.reg 1#5 = e.cpu.reg 1#5 := (other _ (by decide)).trans
    (h.kept _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have raEven : (pre.cpu.reg 1#5).toNat % 2 = 0 := by rw [ra]; exact ha.2.raEven
  obtain ⟨sail,retired,_,agrees,sys⟩ := step_ret _ _ _ _ _ _ ret.1 ret.2 ret.3
    pre.board pre.agrees pre.code (readImage ha) pre.pc raEven
  let f : Final := ⟨sail,cpuStep pre.cpu cret⟩
  have abi : Returned e f := by
    refine ⟨?_,?_⟩
    · change pre.cpu.reg 1#5 &&& ~~~(1#64) = e.cpu.reg 1#5
      exact (mask1_eq_of_even _ raEven).trans ra
    · intro n hn
      have held (r : Reg) (h₂ : r ≠ 2#5) (h₅ : r ≠ 5#5) (h₆ : r ≠ 6#5) (h₇ : r ≠ 7#5)
          (h₁₀ : r ≠ 10#5) (h₁₇ : r ≠ 17#5) : f.cpu.reg r = e.cpu.reg r :=
        (other r h₂).trans (h.kept r h₂ h₅ h₆ h₇ h₁₀ h₁₇)
      simp only [lp64dPreservedRegs,List.mem_cons,List.not_mem_nil,or_false] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact rsp | exact held _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨pre,f,segment,⟨rsp,ra,rfl,abi,sys,?_,(other 10#5 (by decide)).trans h.status⟩,?_⟩
  · change PublishedMem e m a pre.cpu.mem
    rw [hp,cpuPut_mem,cpuAdvance_mem]
    exact h.memory
  · have actual := GenericSailWalk.last (canRead := e.canRead) (dataAccessesAt := accesses) (cpuStep := cpuStep)
      (by decide : isRetIns cret = true) retired rfl agrees
    rw [pre.pc,rsp] at actual
    exact actual

theorem leave {e : Env} {a : Args} {m : Lantern.Reference.Memory} (ha : admitted e m a)
    (s : Cursor e a (publishEnd a)) (h : Leaving m s) :
    ∃ (pre : Cursor e a (publishEnd a+24)) (f : Final),
      Exited e m a pre f ∧ SailWalk e.canRead s.sail s.cpu f.sail f.cpu (leaveRows e a) ∧
      SystemRegistersAgree s.sail f.sail := by
  obtain ⟨u, loads, hu⟩ := loadStack ha s h 11 (by decide)
  obtain ⟨pre,f,adjust,exited,last⟩ := finish ha u hu
  have walked := loads.append adjust
  exact ⟨pre,f,exited,walked.walk _ _ _ last,walked.sys.trans exited.sys⟩

end Lantern.Proofs.RISCV64.lantern_node_eth1_check
