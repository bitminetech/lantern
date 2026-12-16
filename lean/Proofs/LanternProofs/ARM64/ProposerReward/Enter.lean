import LanternProofs.ARM64.ProposerReward.Pre

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

open BaseReward (apart_of_not_both_within codeLoaded_of_mem_eq canRead_of_perm_mono canWrite_of_perm_eq)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}

theorem spNat (v : Admit e m a) (p : Pre e m a l s) :
    s.sp.toNat = frameBase e a := by
  have := room v
  have := e.state.sp.isLt
  rw [p.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem stackSub {c : Env} (v : Admit e m a) (p : Pre e m a l c.state)
    (limit : own a + c.stackBytes ≤ bound a) (q : Lantern.Reference.Address)
    (hs : stack c q) : stack e q := by
  have := spNat v p
  have := room v
  unfold stack at *
  rw [v.entry.stackBytes]
  omega

theorem tmpIn (v : Admit e m a) (q : Lantern.Reference.Address) (t : Within (tmp e a) 8 q) : stack e q :=
  slotInside v (k:=24) (by decide) _ t

theorem tmpSlot (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) :
    Room a (tmp e a) := by
  have ft : Fits (tmp e a) 8 := slotFits v (k:=24) (by decide)
  rcases ent.base.balance with ⟨_,_,lo,_,_,scr,_,_,_,_,_,_,_,_,st,_,_,en,_,be,sz,_⟩
  have scr2 := scr.2
  change 8 ≤ GetTotalActiveBalance.scratchSize m a.toArgs ∧
    Fits a.scratch (GetTotalActiveBalance.scratchSize m a.toArgs) at scr2
  have ht : 0 < a.stateBytes := by
    have pos : 0 < GetTotalActiveBalance.beaconStateMinBytes a.preset := by cases a.preset <;> decide
    omega
  refine ⟨⟨(frameAlign v).2,ft,?_,?_⟩,?_⟩
  · exact apart_of_not_both_within ft st (by decide) ht
      (fun p t u => h.separate p (.inl (.inl u)) (tmpIn v p t))
  · exact apart_of_not_both_within ft (by rw [sz]; exact scr2.2) (by decide) (by omega)
      (fun p t u => h.separate p (.inl (.inr (.inl u))) (tmpIn v p t))
  · exact apart_of_not_both_within ft ent.base.fits (by decide) (by decide)
      (fun p t u => h.separate p (.inr u) (tmpIn v p t))

theorem inputEq (v : Admit e m a) (ent : Entry m a) (pre : Pre e m a l s) :
    Same m s.mem.read8 a :=
  same ent fun p hp =>
    (pre.frame.preserved p (fun u => (v.entry.stackApart p u).2.1 hp)).symm

theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p) (v : Admit e m a) (pre : Pre e m a l s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq loaded (fun i hi => (pre.frame.preserved _ (apart _ ?_)).trans (v.entry.memory _).symm) pre.frame.perm pre.frame.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem admitCall (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (c : Env)
    (p : Pre e m a l c.state) (base : c.base = l.target) (off : c.entryOffset = 0)
    (limit : own a + c.stackBytes ≤ bound a)
    (load : c.prog.CodeLoaded c.state.mem) (placed : Fits c.base.toNat c.textBytes)
    (sep : ∀ q, image c q → ¬stack e q) :
    GetBaseReward.Entry c.state.mem.read8 (args e a) ∧
    Admissible (GetBaseReward.argsList (args e a)) c.stackBytes
      (GetBaseReward.readable c.state.mem.read8 (args e a))
      (Within (tmp e a) 8) c c.state.mem.read8 ∧
    (∀ q, GetBaseReward.argumentByte (args e a) q → ¬stack c q) ∧
    (∀ q, Within a.state a.stateBytes q → c.state.mem.canRead q 1 = true) ∧
    (∀ q, Within a.scratch a.scratchBytes q →
      c.state.mem.canRead q 1 = true ∧ c.state.mem.canWrite q 1 = true) := by
  have inp := inputEq v ent p
  have sp := spNat v p
  have sub := stackSub v p limit
  have rm := room v
  have enough := v.entry.stackRoom
  have noTmp (q) (hs : stack c q) (ht : Within (tmp e a) 8 q) : False := by
    unfold stack at hs
    unfold Within tmp at ht
    omega
  have move (q) (w : e.state.mem.canRead q 1 = true ∧ e.state.mem.canWrite q 1 = true) :=
    And.intro (p.frame.readPerm q w.1) (p.frame.writePerm q w.2)
  refine ⟨inp.enter ent (tmpSlot h v ent),?_,?_,
    fun q hq => p.frame.readPerm _ (h.state q hq),fun q hq => move _ (h.scratch q hq)⟩
  · refine ⟨load,placed,p.run,by rw [p.pc,base,off];exact (BitVec.add_zero _).symm,fun _ => rfl,by change 4 ≤ 8;decide,
      ?_,?_,by rw [sp];exact (frameAlign v).1,rfl,by omega,?_,?_,?_,?_,?_⟩
    · intro i hi
      change i < 4 at hi
      match i with
      | 0 => exact p.x0
      | 1 => exact p.x1
      | 2 => exact p.x2
      | 3 => exact p.x3
      | _+4 => omega
    · intro x hx
      change x ∈ [a.state,a.index,a.scratch,tmp e a] at hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl
      · exact v.entry.argFit _ (by simp [argsList,GetBaseReward.argsList])
      · exact v.entry.argFit _ (by simp [argsList,GetBaseReward.argsList])
      · exact v.entry.argFit _ (by simp [argsList,GetBaseReward.argsList])
      · have fit := (tmpSlot h v ent).slot.fits;unfold Fits at fit;omega
    · intro q hs
      exact ⟨fun hi => sep _ hi (sub _ hs),fun rd => (v.entry.stackApart _ (sub _ hs)).2.1
        ((inp.readableEq _).mpr rd),noTmp q hs⟩
    · exact fun q hq hi => sep _ hi (tmpIn v q hq)
    · exact fun q hq => move q (v.entry.stackPerm _ (sub _ hq))
    · exact fun q hq => p.frame.readPerm _ (v.entry.readPerm q ((inp.readableEq _).mpr hq))
    · exact fun q hq => move q (v.entry.stackPerm _ (tmpIn v q hq))
  · intro q hq hs
    rcases hq with (u|u|u)|u
    · exact h.separate q (.inl (.inl u)) (sub _ hs)
    · exact h.separate q (.inl (.inr (.inl u))) (sub _ hs)
    · exact noTmp q hs u

    · exact h.separate q (.inr u) (sub _ hs)

end Lantern.Proofs.ARM64.ProposerReward
