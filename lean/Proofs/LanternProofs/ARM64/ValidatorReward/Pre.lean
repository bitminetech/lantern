import LanternProofs.ARM64.ValidatorReward.Args

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

structure Site extends BaseReward.Site where
  inc : BitVec 64

def target (a : Args) (l : Site) := if early a then l.callee else l.inc
def args (e : Env) (a : Args) := BalanceCall.redirect a.toArgs (tmp e a)

def incEnv (e : Env) (l : Site) (s : State) : Env :=
  { e with
    state := s,base := l.inc,textBytes := 76,entryOffset := 0,stackBytes := 112,
    prog := .ofWords l.inc (BaseReward.linkedWords l.inc l.callee l.root)
    mkEvent := mkEvent }

def child (e : Env) (l : Site) := BaseReward.child e l.toSite

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  preset : l.preset = a.preset
  code : e.prog = Program.ofWords e.base (linkedWords (early a) a.preset e.base (target a l) l.root)
  reach : CallReach (e.base+24#64) (target a l)
  rootReach : early a = true → CallReach (e.base+40#64) l.root
  incReach : early a = false → CallReach (l.inc+16#64) l.callee ∧ CallReach (l.inc+32#64) l.root
  incName : early a = false → e.calleeName l.inc = "lantern_get_base_reward_per_increment"
  incLoaded : early a = false → (incEnv e l e.state).prog.CodeLoaded e.state.mem
  incFits : early a = false → Fits l.inc.toNat 76
  incApart : early a = false → ∀ p, Within l.inc.toNat 76 p → ¬stack e p ∧ ¬image e p ∧
    ¬Within l.root.toNat 80 p ∧ ¬Within l.callee.toNat l.toSite.extent p ∧
    ¬Within l.epoch.toNat 24 p ∧ ¬Within l.slot.toNat 20 p
  rootName : e.calleeName l.root = "lantern_integer_squareroot"
  rootLoaded : (Arm64.Program.ofWords l.root Lantern.Models.ARM64.lantern_integer_squareroot.words0.toList).CodeLoaded e.state.mem
  rootFits : Fits l.root.toNat 80
  rootApart : ∀ p, Within l.root.toNat 80 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p ∧
    ¬Within l.callee.toNat l.toSite.extent p ∧ ¬Within l.epoch.toNat 24 p ∧ ¬Within l.slot.toNat 20 p
  name : e.calleeName l.callee = "lantern_get_total_active_balance"
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  fits : Fits l.callee.toNat l.toSite.extent
  current : CallReach (l.callee + 20#64) l.epoch
  atSlot : CallReach (l.epoch + 12#64) l.slot
  n1 : e.calleeName l.epoch = "lantern_get_current_epoch"
  n3 : e.calleeName l.slot = "lantern_compute_epoch_at_slot"
  l1 : (Arm64.Program.ofWords l.epoch (lantern_get_total_active_balance.c1LinkedArr l.epoch l.slot).toList).CodeLoaded e.state.mem
  l3 : (Arm64.Program.ofWords l.slot (lantern_get_total_active_balance.c3Words l.preset).toList).CodeLoaded e.state.mem
  fit1 : Fits l.epoch.toNat 24
  fit3 : Fits l.slot.toNat 20
  sep1 : Apart l.callee.toNat l.toSite.extent l.epoch.toNat 24
  sep3 : Apart l.callee.toNat l.toSite.extent l.slot.toNat 20
  sep13 : Apart l.epoch.toNat 24 l.slot.toNat 20
  images : ∀ p, Within l.callee.toNat l.toSite.extent p ∨ Within l.epoch.toNat 24 p ∨
      Within l.slot.toNat 20 p → ¬stack e p ∧ ¬Within a.out 8 p ∧ ¬image e p
  separate : ∀ p, argumentByte a p → ¬stack e p
  state : ∀ p, Within a.state a.stateBytes p → e.state.mem.canRead p 1 = true
  scratch : ∀ p, Within a.scratch a.scratchBytes p →
    e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true


def preTrace (e : Env) (a : Args) (l : Site) :=
  (saveTrace e a ++ savedArgs e a) ++ [row e a 16,row e a 20,row e a 24 [] (some (target a l))]

structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = target a l
  sp : s.sp = addr (frameBase e a)
  x0 : s.readReg64 (argReg 0) = addr a.state
  x1 : s.readReg64 (argReg 1) = addr a.scratch
  x2 : s.readReg64 (argReg 2) = addr (tmp e a)
  lr : s.readReg64 (argReg 30) = e.base + 28
  rest : ∀ i, 3 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  kept : saved e a s.mem
  frame : FrameMemory e m s.mem
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ ev)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}

theorem beginCall (h : Layout e a l) (v : Admit e m a) : ∃ s, Pre e m a l s := by
  obtain ⟨s,run,pc,sp,live,mem,sv,regs,_⟩ := save v
  have x0 : s.readReg64 (argReg 0) = addr a.state := (regs 0#5 (by decide)).trans (v.entry.argRegs 0 (by simp [argsList]))
  have x2 : s.readReg64 (.gpr 2#5) = addr a.scratch := (regs _ (by decide)).trans (v.entry.argRegs 2 (by simp [argsList]))
  let t := (s.writeReg64 (.gpr 1#5) (addr a.scratch)).advancePC
  have et : e.prog.evalInst i4 s = t := by
    change e.prog.evalInst i4 s = (s.writeReg64 (.gpr 1#5) _).advancePC
    rw [← x2]
    simp [Program.evalInst,i4,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
      State.readReg,State.readReg64,State.writeReg] <;> rfl
  have pt : t.pc = wrapperPC e 20 := by change s.pc + 4#64 = _;rw [pc,advancePc]
  have xt := flatOne v.matching mem.loaded live pc (by decide) (by cases early a <;> cases a.preset <;> decide) (dec4 (early a) a.preset) rfl rfl et
  let u := (t.writeReg64 (.gpr 2#5) (addr (tmp e a))).advancePC
  have eu : e.prog.evalInst i5 t = u := by
    rw [i5,evalAdd]
    change (t.writeReg64 (.gpr 2#5) (s.sp+addr 40)).advancePC = _
    rw [sp,frameAddress];rfl
  have xu := flatOne (s:=t) v.matching mem.loaded live pt (by decide) (by cases early a <;> cases a.preset <;> decide) (dec5 (early a) a.preset) rfl rfl eu
  have pu : u.pc = wrapperPC e 24 := by change t.pc + 4#64 = _;rw [pt,advancePc]
  let b := target a l
  let inst := Instr.bl ((callImm (e.base+24#64) b).signExtend 64 <<< 2)
  let w := (u.writeReg64 (.gpr 30#5) (e.base+28#64)).setPC b
  have reach : e.base + 24#64 + ((callImm (e.base+24#64) b).signExtend 64 <<< 2) = b := by
    unfold b;rw [h.reach];bv_omega
  have ew : e.prog.evalInst inst u = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change u.pc = e.base + 24#64 at pu
    rw [pu,reach,BaseReward.bv64_add_add _ 24#64 4#64 28#64 rfl]
  have fetchCall : e.prog.fetchMem u.mem u.pc = some inst := by
    rw [pu]
    exact caller_fetchAt h.code ⟨6,by cases early a <;> cases a.preset <;> decide⟩ u.mem
      (h.code ▸ mem.loaded) inst (dec6 _ _ _ _ _)
  refine ⟨w,live,rfl,sp,?_,?_,?_,?_,?_,sv,mem,?_⟩
  · exact x0
  · rfl
  · rfl
  · rfl
  · intro i lo hi
    have ne (k : Nat) (hk : k < 3 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w u t argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 2 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 1 (by decide) (by decide)),
        regs _ (ne 29 (by decide) (by decide))]
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 u f (e.mkEvent inst u :: ev) :=
      .step live fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have events : [e.mkEvent i4 s,e.mkEvent i5 t,e.mkEvent inst u] =
        [row e a 16,row e a 20,row e a 24 [] (some b)] := by
      rw [v.matching.mkEvent]
      change u.pc = e.base+24#64 at pu
      change ([⟨s.pc,s.sp,[],none⟩,⟨t.pc,s.sp,[],none⟩,⟨u.pc,s.sp,[],
        some (u.pc+((callImm (e.base+24#64) b).signExtend 64 <<< 2))⟩] : List Event) = _
      rw [pc,pt,pu,sp,reach]
      rfl
    unfold preTrace
    rw [← events,List.append_assoc]
    exact run _ _ (xt _ _ (xu _ _ last))

end Lantern.Proofs.ARM64.ValidatorReward
