import LanternProofs.ARM64.BaseReward.Load

namespace Lantern.Proofs.ARM64.BaseReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseRewardPerIncrement Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem


variable {e : Contract.Env} {m : Lantern.Reference.Memory} {a : Args}
    {l : Site} {t : Arm64.State}

def rootArgs (e : Contract.Env) : IntegerSquareroot.Args :=
  ⟨tmp e,(e.state.sp - 16#64).toNat⟩

abbrev rootWords := Lantern.Models.ARM64.lantern_integer_squareroot.words0

def rootEnv (e : Contract.Env) (l : Site) (s : Arm64.State) : Contract.Env :=
  { e with state := s, base := l.root, textBytes := 80, entryOffset := 0, stackBytes := 0
           prog := Arm64.Program.ofWords l.root rootWords.toList, mkEvent := mkEvent }

structure AtRoot (e : Contract.Env) (l : Site) (t s : Arm64.State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.root
  sp : s.sp = e.state.sp - 48#64
  n : s.readReg64 (argReg 0) = e.state.sp - 24#64
  dest : s.readReg64 (argReg 1) = e.state.sp - 16#64
  ra : s.readReg64 (argReg 30) = e.base + 36#64
  mem : s.mem = t.mem
  preserved : ∀ j, 18 ≤ j → j ≤ 28 → s.readReg64 (argReg j) = e.state.readReg64 (argReg j)

theorem rootEntry (v : Valid e m a) :
    IntegerSquareroot.spec.entry t.mem.read8 (rootArgs e) := by
  have r := v.stackRoom
  refine ⟨bv64_sub24_aligned8 _ (by omega) v.spAligned,bv64_sub16_aligned8 _ (by omega) v.spAligned,?_,?_,?_⟩
  · change Fits (e.state.sp - 24#64).toNat 8
    rw [bv64_sub24_toNat _ (by omega)]
    unfold Fits; omega
  · change Fits (e.state.sp - 16#64).toNat 8
    rw [bv64_sub16_toNat _ (by omega)]
    unfold Fits; omega
  · left
    change (e.state.sp - 24#64).toNat + 8 ≤ (e.state.sp - 16#64).toNat
    rw [bv64_sub24_toNat _ (by omega),bv64_sub16_toNat _ (by omega)]; omega

theorem rootIn (v : Valid e m a) (p : Lantern.Reference.Address)
    (hp : Within (rootArgs e).out 8 p) : stack e p := by
  have := v.stackRoom
  change Within (e.state.sp - 16#64).toNat 8 p at hp
  rw [bv64_sub16_toNat _ (by omega)] at hp
  unfold stack
  rw [v.stackBytes]
  unfold Within at hp
  omega

theorem rootAdmissible {s : Arm64.State} (h : Layout e a l) (v : Valid e m a)
    (r : Resume e m a t) (pre : AtRoot e l t s) :
    _root_.Lantern.ARM64.lantern_integer_squareroot.machine.admissible
      (rootEnv e l s) t.mem.read8 (rootArgs e) := by
  have room := v.stackRoom
  have no (p : Lantern.Reference.Address) (hp : stack (rootEnv e l s) p) : False := by
    change s.sp.toNat - 0 ≤ p.toNat ∧ p.toNat < s.sp.toNat at hp
    omega
  refine ⟨⟨_,List.mem_cons_self,rfl,rfl,rfl,rfl,fun _ _ => rfl,?_⟩,?_,h.rootFits,pre.run,
    ?_,?_,by simp [IntegerSquareroot.argList],?_,?_,?_,rfl,Nat.zero_le _,
    fun p hp => (no p hp).elim,fun p hp hi => (h.rootApart p hi).1 (rootIn v p hp),
    fun p hp => (no p hp).elim,?_,?_⟩
  · funext i st
    cases i <;> rfl
  · change (Arm64.Program.ofWords l.root rootWords.toList).CodeLoaded s.mem
    rw [pre.mem]
    refine codeLoaded_of_mem_eq h.rootLoaded (fun i hi => ?_) r.perm r.lazy
    rw [v.memory]
    apply r.outside
    apply (h.rootApart _ ?_).1
    change i < 80 at hi
    have := h.rootFits
    unfold Fits at this
    change Within l.root.toNat 80 (l.root + BitVec.ofNat 64 i)
    unfold Within
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]; omega
  · simp [rootEnv,pre.pc]
  · intro p; simp only [rootEnv,pre.mem]
  · intro j hj
    change j < 2 at hj
    match j with
    | 0 => exact pre.n.trans (tmpAddr e).symm
    | 1 =>
      change s.readReg64 (argReg 1) = BitVec.ofNat 64 (e.state.sp - 16#64).toNat
      simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq,pre.dest]
    | n + 2 => omega
  · intro x hx
    change x ∈ [tmp e,(e.state.sp - 16#64).toNat] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl <;> exact BitVec.isLt _
  · change s.sp.toNat % 16 = 0
    rw [pre.sp,bv64_sub48_toNat _ (by omega)]
    have := v.spAligned; omega
  · intro p hp
    change s.mem.canRead p 1 = true
    rw [pre.mem]
    exact canRead_of_perm_mono r.perm r.lazy p 1 (v.stackPerm p (tmpIn v p hp)).1
  · intro p hp
    change s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true
    rw [pre.mem,canWrite_of_perm_eq r.perm]
    have ok := v.stackPerm p (rootIn v p hp)
    exact ⟨canRead_of_perm_mono r.perm r.lazy p 1 ok.1,ok.2⟩

end Lantern.Proofs.ARM64.BaseReward
