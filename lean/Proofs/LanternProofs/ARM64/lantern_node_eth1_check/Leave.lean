import LanternProofs.ARM64.lantern_node_eth1_check.Publish

namespace Lantern.Proofs.ARM64.lantern_node_eth1_check

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEth1Check
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option linter.unusedSimpArgs false

def restoreEvents (e : Env) (a : Args) : List Event :=
  let j := publishEnd a
  [frameEvent e j (pairAccess e false 80), frameEvent e (j+1) (pairAccess e false 64),
   frameEvent e (j+2) (pairAccess e false 48), frameEvent e (j+3) (pairAccess e false 32),
   frameEvent e (j+4) (pairAccess e false 16), frameEvent e (j+5) (pairAccess e false 0),
   ⟨e.base + addr (4*(j+6)), e.state.sp, [], none⟩]

theorem restoreDecode (p : Preset) (f : Fork) (i : Fin 7) :
    flagEnd p f + 2 + i.val < (words p f).size ∧
    (instructions p f)[flagEnd p f+2+i.val]! = restores[i.val]! := by
  cases p <;> cases f <;> decide +revert

theorem writeRegSame (s : State) (d : Nat) (hd : d < 31) (val : BitVec 64) :
    value (s.writeReg64 (r d) val) d = val := by
  exact putValue _ _ _ (by omega)

theorem writeRegOther (s : State) (d k : Nat) (val : BitVec 64) (hd : d < 32)
    (hk : k < 32) (ne : k ≠ d) : value (s.writeReg64 (r d) val) k = value s k :=
  putOther _ _ _ _ hd hk ne

theorem writeRegKeeps (s : State) (d : Nat) (hd : d < 31) (k : Nat) (hk : k < 32) :
    value (s.writeReg64 (r d) (value s d)) k = value s k := by
  by_cases eq : k = d
  · subst k; exact writeRegSame _ _ hd _
  · exact writeRegOther _ _ _ _ (by omega) hk eq

private theorem keepEntry (e : Env) (s : State) (d k : Nat) (hd : d < 31)
    (hk : k < 32) (h : value s d = value e.state d) :
    value (s.writeReg64 (r d) (value e.state d)) k = value s k := by
  rw [← h]
  exact writeRegKeeps s d hd k hk

theorem popPair {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} {i : Nat} (hi : i < 5) (h : LeaveCursor e m a s (publishEnd a+i)) :
    ∃ t, LeaveCursor e m a t (publishEnd a+i+1) ∧
      Prefix e s t [frameEvent e (publishEnd a+i) (pairAccess e false (80-16*i))] := by
  let n := 80-16*i
  let k := 27-2*i
  have hn : n+16 ≤ 96 := by dsimp [n]; omega
  have hk : 19 ≤ k ∧ k+1 ≤ 28 := by dsimp [k]; omega
  have s₀ : Saved e n k := by
    have hs := Saved.pair (e := e) (8-2*i) (by omega)
    rwa [show 16+8*(8-2*i) = n by dsimp [n]; omega,
      show 19+(8-2*i) = k by dsimp [k]; omega] at hs
  have s₁ : Saved e (n+8) (k+1) := by
    have hs := Saved.pair (e := e) (9-2*i) (by omega)
    rwa [show 16+8*(9-2*i) = n+8 by dsimp [n]; omega,
      show 19+(9-2*i) = k+1 by dsimp [k]; omega] at hs
  let mid := s.writeReg64 (r k) (value e.state k)
  let t := (mid.writeReg64 (r (k+1)) (value e.state (k+1))).advancePC
  have g₀ : value s k = value e.state k := h.kept k (by omega) (by omega) (by omega)
  have g₁ : value mid (k+1) = value e.state (k+1) :=
    (keepEntry _ _ k _ (by omega) (by omega) g₀).trans (h.kept _ (by omega) (by omega) (by omega))
  have kept (j : Nat) (hj : j < 32) : value t j = value s j := by
    exact (keepEntry _ _ (k+1) _ (by omega) hj g₁).trans (keepEntry _ _ k _ (by omega) hj g₀)
  have decoded (j : Fin 5) : restores[j.val]! = loadPair (27-2*j.val) (80-16*j.val) := by decide +revert
  have code := restoreDecode a.preset a.fork ⟨i, by omega⟩
  have loc : s.sp + addr n = slot e n := by rw [h.sp, slotLow]
  have loc' : s.sp + addr n + addr 8 = slot e (n+8) := by rw [loc, slotAdd]
  have read₀ : s.mem.canRead (s.sp+addr n) 8 = true := by
    rw [loc]; exact h.memory.permissions.stackCanRead ha n (by omega)
  have read₁ : s.mem.canRead (s.sp+addr n+8) 8 = true := by
    rw [← show addr 8 = (8 : BitVec 64) from rfl, loc']
    exact h.memory.permissions.stackCanRead ha (n+8) (by omega)
  have aligned : s.spAligned = true := armSpAligned _ (h.sp ▸ lowAligned ha)
  have step : e.prog.evalInst (loadPair k n) s = t := by
    unfold Program.evalInst
    change execInstWithSvc _ (.ldp .W64 false (.gpr (BitVec.ofNat 5 k))
      (.gpr (BitVec.ofNat 5 (k+1))) (.Offset .sp (addr n))) s = _
    rw [step_ldp_sp_off _ _ _ _ aligned read₀ read₁, loc, ← show addr 8 = 8#64 from rfl,
      slotAdd, h.memory.saved _ _ s₀, h.memory.saved _ _ s₁]
    rfl
  have pc : t.pc = e.base + addr (4*(publishEnd a+i+1)) := pcNext h.pc
  refine ⟨t, ⟨pc, h.live, h.sp, h.fp, fun j l u ne => (kept j (by omega)).trans (h.kept j l u ne),
    (kept 0 (by decide)).trans h.status, h.memory⟩, ?_⟩
  refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc code.1
    (code.2.trans (decoded ⟨i,hi⟩)) rfl rfl ?_ step
  change Event.mk s.pc s.sp [⟨false, s.sp+addr n, 8⟩, ⟨false,s.sp+addr n+8,8⟩] none = _
  rw [← show addr 8 = (8 : BitVec 64) from rfl, loc', loc, h.sp, h.pc]
  rfl

structure Exited (e : Env) (m : Lantern.Reference.Memory) (a : Args) (pre final : State) : Prop where
  beforeSP : pre.sp = e.state.sp
  beforePC : pre.pc = e.base + addr (4*(publishEnd a+6))
  beforeLink : value pre 30 = ret e
  resultState : final = pre.setPC (ret e)
  preserved : machine.returned e final
  status : value final 0 = 0
  memory : PublishedMem e m a final.mem

theorem finish {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} (h : LeaveCursor e m a s (publishEnd a+5)) :
    ∃ pre t, Exited e m a pre t ∧
      DWalk e.prog e.mkEvent 0 s t [frameEvent e (publishEnd a+5) (pairAccess e false 0),
        ⟨e.base + addr (4*(publishEnd a+6)), e.state.sp, [], none⟩] := by
  let mid := s.writeReg64 .sp e.state.sp
  let mid' := mid.writeReg64 (r 29) (value e.state 29)
  let pre := (mid'.writeReg64 (r 30) (value e.state 30)).advancePC
  let t := pre.setPC (ret e)
  have initialSP : s.sp + 96 = e.state.sp := by rw [h.sp, lowEq ha]; bv_omega
  have a₀ : s.sp = slot e 0 := by rw [h.sp, ← slotLow, show addr 0 = 0#64 from rfl, BitVec.add_zero]
  have a₁ : s.sp + 8#64 = slot e 8 := by rw [h.sp]; exact slotLow e 8
  have read₀ : s.mem.canRead s.sp 8 = true := by rw [a₀]; exact h.memory.permissions.stackCanRead ha 0 (by decide)
  have read₁ : s.mem.canRead (s.sp+8#64) 8 = true := by rw [a₁]; exact h.memory.permissions.stackCanRead ha 8 (by decide)
  have aligned : s.spAligned = true := armSpAligned _ (h.sp ▸ lowAligned ha)
  have pc : pre.pc = e.base + addr (4*(publishEnd a+6)) := pcNext h.pc
  have preLive : pre.status = .Running := h.live
  have preSp : pre.sp = e.state.sp := rfl
  have preLink : value pre 30 = ret e := writeRegSame _ _ (by decide) _
  have preFP : floatingState pre = floatingState e.state := h.fp
  have regMid (j : Nat) : value mid j = value s j := rfl
  have regAfter (j : Nat) (hj : j < 32) (h29 : j ≠ 29) (h30 : j ≠ 30) :
      value pre j = value s j := by
    exact (writeRegOther _ _ _ _ (by decide) hj h30).trans
      ((writeRegOther _ _ _ _ (by decide) hj h29).trans (regMid j))
  have reg29 : value pre 29 = value e.state 29 :=
    (writeRegOther mid' 30 29 _ (by decide) (by decide) (by decide)).trans (writeRegSame mid 29 (by decide) _)
  have step : e.prog.evalInst loadFirst s = pre := by
    unfold Program.evalInst
    change execInstWithSvc _ (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 96)) s = _
    rw [step_ldp_sp_post _ _ _ _ aligned read₀ read₁, initialSP, a₁, a₀,
      h.memory.saved 0 29 .first, h.memory.saved 8 30 .link]
    rfl
  have ret := restoreDecode a.preset a.fork ⟨6, by decide⟩
  have hf : e.prog.fetchMem pre.mem pre.pc = some iRet := (fetch ha.1 (s := pre) h.memory.permissions.loaded ⟨publishEnd a+6,ret.1⟩ pc).trans
    (congrArg some ret.2)
  have retEval : e.prog.evalInst iRet pre = t := by rw [retStep]; change pre.setPC (value pre 30) = t; rw [preLink]
  have retWalk : DWalk e.prog e.mkEvent 0 pre t
      [⟨e.base + addr (4*(publishEnd a+6)), e.state.sp, [], none⟩] := by
    have last := DWalk.last (mkEv := e.mkEvent) preLive hf (by decide) (by rw [retEval]; exact preLive)
    rw [retEval, ha.1.event] at last
    rw [ha.1.event]
    simpa [event, dataAccesses, pc, preSp] using last
  have ld := restoreDecode a.preset a.fork ⟨5, by decide⟩
  have w : Prefix e s pre [frameEvent e (publishEnd a+5) (pairAccess e false 0)] := by
    refine stepAt ha.1 h.live h.memory.permissions.loaded h.pc ld.1 ld.2 rfl rfl ?_ step
    change Event.mk s.pc s.sp [⟨false,s.sp,8⟩,⟨false,s.sp+8#64,8⟩] none = _
    rw [a₁, h.sp, h.pc]
    rfl
  have returned : Returned e t := by
    refine ⟨rfl, preSp, ?_, (regAfter 18 (by decide) (by decide) (by decide)).trans (h.kept 18 (by decide) (by decide) (by decide))⟩
    intro j lo hi
    by_cases eq : j = 29
    · subst j; exact reg29
    · exact (regAfter j (by omega) eq (by omega)).trans (h.kept _ (by omega) (by omega) eq)
  refine ⟨pre, t, ⟨preSp, pc, preLink, rfl, ⟨returned,preFP⟩, ?_, h.memory⟩, ?_⟩
  · exact (regAfter 0 (by decide) (by decide) (by decide)).trans h.status
  · unfold Prefix at w
    exact w retWalk

theorem leave {e : Env} {m : Lantern.Reference.Memory} {a : Args} (ha : admitted e m a)
    {s : State} (h : LeaveCursor e m a s (publishEnd a)) :
    ∃ pre t, Exited e m a pre t ∧ DWalk e.prog e.mkEvent 0 s t (restoreEvents e a) := by
  obtain ⟨_, h₁, w₁⟩ := popPair ha (i := 0) (by decide) h
  obtain ⟨_, h₂, w₂⟩ := popPair ha (i := 1) (by decide) h₁
  obtain ⟨_, h₃, w₃⟩ := popPair ha (i := 2) (by decide) h₂
  obtain ⟨_, h₄, w₄⟩ := popPair ha (i := 3) (by decide) h₃
  obtain ⟨_, h₅, w₅⟩ := popPair ha (i := 4) (by decide) h₄
  obtain ⟨pre, t, done, endWalk⟩ := finish ha h₅
  have w := Prefix.append (Prefix.append (Prefix.append (Prefix.append w₁ w₂) w₃) w₄) w₅
  unfold Prefix at w
  exact ⟨pre, t, done, w endWalk⟩

end Lantern.Proofs.ARM64.lantern_node_eth1_check
