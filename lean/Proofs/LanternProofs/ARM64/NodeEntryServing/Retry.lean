import LanternProofs.ARM64.NodeEntryServing.Test

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def retryTrace (e : Env) (a : Args) (l : Site) :=
  [atStep e a 11 [⟨false,cell e a 16,8⟩],atStep e a 12 [⟨false,cell e a 24,8⟩],
    atStep e a 13 [⟨false,cell e a 32,8⟩],atStep e a 14,row e a 60 [] (some l.target)]

theorem retry (h : Layout e a l) (v : Admit e m a) (c : Cursor e m a s 11) (slots : Slots e a s)
    (arg3 : s.readReg64 (argReg 3) = addr a.out) :
    ∃ w, Ready e m a l 216 w ∧ w.readReg64 (argReg 30) = wrapperPC e (4*16) ∧
      (∀ i, 18 ≤ i → i ≤ 28 → w.readReg64 (argReg i) = e.state.readReg64 (argReg i)) ∧
      SavedWords e a w 2 ∧ Slots e a w ∧ ∀ f ev, DWalk e.prog e.mkEvent 1 w f ev →
        DWalk e.prog e.mkEvent 0 s f (retryTrace e a l ++ ev) := by
  obtain ⟨s4,c4,p3,m3,v3,r3⟩ := reload (k:=16) (d:=0#5) v c ⟨by decide,dec11⟩ (by decide) (by decide)
  obtain ⟨s5,c5,p4,m4,v4,r4⟩ := reload (k:=24) (d:=1#5) v c4 ⟨by decide,dec12⟩ (by decide) (by decide)
  obtain ⟨s6,c6,p5,m5,v5,r5⟩ := reload (k:=32) (d:=2#5) v c5 ⟨by decide,dec13⟩ (by decide) (by decide)
  have st := evalAdd e.prog s6 (.gpr 2#5) (.gpr 2#5) 216
  rw [v5,m4,m3] at st
  change _ = (s6.writeReg64 (.gpr 2#5) (s.mem.read64 (addr (frameBase e a+32)) + addr 216)).advancePC at st
  rw [slots.entry,← BitVec.ofNat_add] at st
  obtain ⟨s7,c7,p6,m6,_,v6,r6⟩ := assign (x:=i14) (ac:=[]) v c6 ⟨by decide,dec14⟩ rfl rfl rfl (by decide) st
  have pc7 : s7.pc = wrapperPC e 60 := c7.pc
  have sp7 := c7.sp
  have live7 := c7.run
  have fm7 := c7.frame
  let inst := Instr.bl ((callImm (e.base+60#64) l.target).signExtend 64 <<< 2)
  let w := (s7.writeReg64 (.gpr 30#5) (e.base+64#64)).setPC l.target
  have ew : e.prog.evalInst inst s7 = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change s7.pc = e.base + 60#64 at pc7
    rw [pc7,reachTarget2 h,BaseReward.bv64_add_add _ 60#64 4#64 64#64 rfl]
  have fetchCall : e.prog.fetchMem s7.mem s7.pc = some inst := by
    rw [pc7]
    exact caller_fetchAt h.code ⟨15,by decide⟩ s7.mem
      (h.code ▸ fm7.loaded) inst (dec15 _ _)

  refine ⟨w,⟨live7,rfl,sp7,?_,?_,?_,?_,fm7,c7.outside⟩,rfl,?_,c7.kept,⟨?_,?_,?_,?_⟩,?_⟩
  · change s7.readReg64 (.gpr 0#5) = _
    rw [r6 _ (by decide),r5 _ (by decide),r4 _ (by decide),v3];exact slots.table
  · change s7.readReg64 (.gpr 1#5) = _
    rw [r6 _ (by decide),r5 _ (by decide),v4,m3];exact slots.layout
  · exact v6
  · change s7.readReg64 (.gpr 3#5) = _
    rw [r6 _ (by decide),r5 _ (by decide),r4 _ (by decide),r3 _ (by decide)];exact arg3
  · intro i lo hi
    have ne (k : Nat) (hk : k < 18 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide))]
    exact c7.preserved i lo hi
  · change s7.mem.read64 (cell e a 16) = _
    rw [m6,m5,m4,m3];exact slots.table
  · change s7.mem.read64 (cell e a 24) = _
    rw [m6,m5,m4,m3];exact slots.layout
  · change s7.mem.read64 (cell e a 32) = _
    rw [m6,m5,m4,m3];exact slots.entry
  · change s7.mem.read64 (cell e a 40) = _
    rw [m6,m5,m4,m3];exact slots.out
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 s7 f (e.mkEvent inst s7 :: ev) :=
      .step live7 fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have event : e.mkEvent inst s7 = row e a 60 [] (some l.target) := by
      rw [v.matching.mkEvent]
      change s7.pc = e.base + 60#64 at pc7
      change Event.mk s7.pc s7.sp [] (some (s7.pc+((callImm (e.base+60#64) l.target).signExtend 64 <<< 2))) = _
      rw [pc7,sp7,reachTarget2 h] <;> rfl
    rw [event] at last
    exact (p3 _ _ (p4 _ _ (p5 _ _ (p6 _ _ last))))

end Lantern.Proofs.ARM64.NodeEntryServing
