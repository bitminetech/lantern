import LanternProofs.ARM64.DbFindRoot.Save

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

structure Site where
  target : BitVec 64

def child (e : Env) (l : Site) (s : State) : Env :=
  {e with state := s,base := l.target,textBytes := 152,entryOffset := 0,stackBytes := 0,
          prog := .ofWords l.target Lantern.ARM64.DbFind.words.toList
          mkEvent := mkEvent }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  code : e.prog = Program.ofWords e.base (linkedWords e.base l.target)
  reach : CallReach (e.base+16#64) l.target
  name : e.calleeName l.target = "lantern_db_find"
  fits : Fits l.target.toNat 152
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  apart : ∀ p, image (child e l e.state) p → ¬stack e p ∧ ¬image e p ∧ ¬Within a.out 8 p

def preTrace (e : Env) (a : Args) (l : Site) :=
  (saveTrace e a ++ [row e a 8]) ++ [row e a 12,row e a 16 [] (some l.target)]

structure Pre (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.target
  sp : s.sp = addr (frameBase e a)
  x0 : s.readReg64 (argReg 0) = addr a.table
  x1 : s.readReg64 (argReg 1) = addr a.query
  x2 : s.readReg64 (argReg 2) = addr a.out
  x6 : s.readReg64 (argReg 6) = addr a.table
  x7 : s.readReg64 (argReg 7) = addr a.out
  lr : s.readReg64 (argReg 30) = e.base + 20
  rest : ∀ i, 18 ≤ i → i ≤ 28 → s.readReg64 (argReg i) = e.state.readReg64 (argReg i)
  kept : SavedWords e a s 2
  fp : floatingState s = floatingState e.state
  frame : FrameMemory e m s.mem
  lift : ∀ f ev, DWalk e.prog e.mkEvent 1 s f ev →
    DWalk e.prog e.mkEvent 0 e.state f (preTrace e a l ++ ev)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}

theorem beginCall (h : Layout e a l) (v : Admit e m a) : ∃ s, Pre e m a l s := by
  obtain ⟨s,_,run,_,pc,sp,live,mem,sv,regs,fp,rfl⟩ := setFrameReg v
  have x0 : s.readReg64 (argReg 0) = addr a.table := (regs 0#5 (by decide)).trans (v.entry.argRegs 0 (by simp [argsList,DbFind.argsList]))
  have x1 : s.readReg64 (argReg 1) = addr a.query := (regs 1#5 (by decide)).trans (v.entry.argRegs 1 (by simp [argsList,DbFind.argsList]))
  have x2 : s.readReg64 (argReg 2) = addr a.out := (regs 2#5 (by decide)).trans (v.entry.argRegs 2 (by simp [argsList,DbFind.argsList]))
  let t := (s.writeReg64 (.gpr 6#5) (addr a.table)).advancePC
  have et : e.prog.evalInst i2 s = t := by
    simp [i2,t,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
      State.readReg,State.writeReg,show s.readReg64 .xzr = 0 from rfl,BitVec.zero_or]
    exact congrArg (fun z => (s.writeReg64 (.gpr 6#5) z).advancePC) x0
  have xt := flatOne (s:=s) v.matching mem.loaded live pc (by decide) (by decide) dec2 rfl rfl et
  have pt : t.pc = wrapperPC e 12 := by change s.pc + 4#64 = _;rw [pc,advancePc]
  let u := (t.writeReg64 (.gpr 7#5) (addr a.out)).advancePC
  have eu : e.prog.evalInst i3 t = u := by
    have xt2 : t.readReg64 (argReg 2) = addr a.out := x2
    simp [i3,u,Program.evalInst,execInstWithSvc,execLogicalShift,evalLogical,shiftVal,shift64,
      State.readReg,State.writeReg,show s.readReg64 .xzr = 0 from rfl,show t.readReg64 .xzr = 0 from rfl,BitVec.zero_or]
    exact congrArg (fun z => (t.writeReg64 (.gpr 7#5) z).advancePC) xt2
  have xu := flatOne (s:=t) v.matching mem.loaded live pt (by decide) (by decide) dec3 rfl rfl eu
  have pu : u.pc = wrapperPC e 16 := by change t.pc + 4#64 = _;rw [pt,advancePc]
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
  refine ⟨w,live,rfl,sp,x0,x1,x2,rfl,rfl,rfl,?_,sv,fp,mem,?_⟩
  · intro i lo hi
    have ne (k : Nat) (hk : k < 18 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w u t argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 7 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 6 (by decide) (by decide)),
        regs _ (ne 29 (by decide) (by decide))]
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 u f (e.mkEvent inst u :: ev) :=
      .step live fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have events : [e.mkEvent i2 s,e.mkEvent i3 t,e.mkEvent inst u] =
        [row e a 8,row e a 12,row e a 16 [] (some b)] := by
      rw [v.matching.mkEvent]
      change u.pc = e.base+16#64 at pu
      change ([⟨s.pc,s.sp,[],none⟩,⟨t.pc,s.sp,[],none⟩,⟨u.pc,s.sp,[],
        some (u.pc+((callImm (e.base+16#64) b).signExtend 64 <<< 2))⟩] : List Event) = _
      rw [pc,pt,pu,sp,reach]
      rfl
    unfold preTrace
    rw [List.append_assoc]
    change DWalk _ _ _ _ _ (saveTrace e a ++ ([row e a 8,row e a 12,row e a 16 [] (some b)] ++ ev))
    rw [← events]
    exact run _ _ (xt _ _ (xu _ _ last))

end Lantern.Proofs.ARM64.DbFindRoot
