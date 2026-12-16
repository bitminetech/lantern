import LanternProofs.ARM64.ProposerReward.Args

namespace Lantern.Proofs.ARM64.ProposerReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetProposerReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

structure Site extends base : ValidatorReward.Site where
  target : BitVec 64

def args (e : Env) (a : Args) := redirect a (tmp e a)
def child (e : Env) (l : Site) (s : State) : Env :=
  { e with
    state := s,base := l.target,textBytes := 4 * ValidatorReward.count true l.preset,entryOffset := 0,stackBytes := 128,
    prog := .ofWords l.target (ValidatorReward.linkedWords true l.preset l.target l.callee l.root)
    mkEvent := mkEvent }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  code : e.prog = Program.ofWords e.base (linkedWords e.base l.target)
  reach : CallReach (e.base+16#64) l.target
  name : e.calleeName l.target = "lantern_get_base_reward"
  fits : Fits l.target.toNat (4 * ValidatorReward.count true l.preset)
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  apart : ∀ p, image (child e l e.state) p → ¬stack e p ∧ ¬image e p ∧ ¬Within a.out 8 p
  chain : ValidatorReward.Layout (child e l e.state) a l.base
  rest : ∀ p, Within l.callee.toNat l.toSite.extent p ∨ Within l.epoch.toNat 24 p ∨
    Within l.slot.toNat 20 p ∨ Within l.root.toNat 80 p → ¬stack e p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true


def preTrace (e : Env) (a : Args) (l : Site) :=
  (saveTrace e a ++ savedArgs e a) ++ [row e a 12,row e a 16 [] (some l.target)]

structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.target
  sp : s.sp = addr (frameBase e a)
  x0 : s.readReg64 (argReg 0) = addr a.state
  x1 : s.readReg64 (argReg 1) = addr a.index
  x2 : s.readReg64 (argReg 2) = addr a.scratch
  x3 : s.readReg64 (argReg 3) = addr (tmp e a)
  lr : s.readReg64 (argReg 30) = e.base + 20
  rest : ∀ i, 4 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  kept : saved e a s.mem
  frame : FrameMemory e m s.mem
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ ev)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}

theorem beginCall (h : Layout e a l) (v : Admit e m a) : ∃ s, Pre e m a l s := by
  obtain ⟨s,run,pc,sp,live,mem,sv,regs,_⟩ := save v
  have x0 : s.readReg64 (argReg 0) = addr a.state := (regs 0#5 (by decide)).trans (v.entry.argRegs 0 (by simp [argsList,GetBaseReward.argsList]))
  have x1 : s.readReg64 (argReg 1) = addr a.index := (regs 1#5 (by decide)).trans (v.entry.argRegs 1 (by simp [argsList,GetBaseReward.argsList]))
  have x2 : s.readReg64 (argReg 2) = addr a.scratch := (regs 2#5 (by decide)).trans (v.entry.argRegs 2 (by simp [argsList,GetBaseReward.argsList]))
  let u := (s.writeReg64 (.gpr 3#5) (addr (tmp e a))).advancePC
  have eu : e.prog.evalInst i3 s = u := by
    rw [i3,evalAdd]
    change (s.writeReg64 (.gpr 3#5) (s.sp+addr 24)).advancePC = _
    rw [sp,frameAddress];rfl
  have xu := flatOne (s:=s) v.matching mem.loaded live pc (by decide) (by decide) (dec3) rfl rfl eu
  have pu : u.pc = wrapperPC e 16 := by change s.pc + 4#64 = _;rw [pc,advancePc]
  let b := l.target
  let inst := Instr.bl ((callImm (e.base+16#64) b).signExtend 64 <<< 2)
  let w := (u.writeReg64 (.gpr 30#5) (e.base+20#64)).setPC b
  have reach : e.base + 16#64 + ((callImm (e.base+16#64) b).signExtend 64 <<< 2) = b := by
    unfold b;rw [h.reach];bv_omega
  have ew : e.prog.evalInst inst u = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change u.pc = e.base + 16#64 at pu
    rw [pu,reach,BaseReward.bv64_add_add _ 16#64 4#64 20#64 rfl]
  have fetchCall : e.prog.fetchMem u.mem u.pc = some inst := by
    rw [pu]
    exact caller_fetchAt h.code ⟨4,by decide⟩ u.mem
      (h.code ▸ mem.loaded) inst (dec4 _ _)
  refine ⟨w,live,rfl,sp,x0,x1,x2,rfl,rfl,?_,sv,mem,?_⟩
  · intro i lo hi
    have ne (k : Nat) (hk : k < 4 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w u argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 3 (by decide) (by decide)),
        regs _ (ne 29 (by decide) (by decide))]
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 u f (e.mkEvent inst u :: ev) :=
      .step live fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have events : [e.mkEvent i3 s,e.mkEvent inst u] =
        [row e a 12,row e a 16 [] (some b)] := by
      rw [v.matching.mkEvent]
      change u.pc = e.base+16#64 at pu
      change ([⟨s.pc,s.sp,[],none⟩,⟨u.pc,s.sp,[],
        some (u.pc+((callImm (e.base+16#64) b).signExtend 64 <<< 2))⟩] : List Event) = _
      rw [pc,pu,sp,reach]
      rfl
    unfold preTrace
    rw [← events,List.append_assoc]
    exact run _ _ (xu _ _ last)

end Lantern.Proofs.ARM64.ProposerReward
