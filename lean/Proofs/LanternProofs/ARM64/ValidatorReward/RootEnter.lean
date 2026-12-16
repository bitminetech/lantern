import LanternProofs.ARM64.ValidatorReward.Root

namespace Lantern.Proofs.ARM64.ValidatorReward

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.GetBaseReward Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}

def rootTrace (e : Env) (a : Args) (l : Site) :=
  [row e a 32,row e a 36,row e a 40 [] (some l.root)]

theorem callRoot (h : Layout e a l) (v : Admit e m a) (r : Resume e m a s) (old : early a = true) :
    ∃ w, AtRoot e a l s w ∧ ∀ f ev, DWalk e.prog e.mkEvent 1 w f ev →
      DWalk e.prog e.mkEvent 0 s.advancePC f (rootTrace e a l ++ ev) := by
  let y := s.advancePC
  have pc : y.pc = wrapperPC e 32 := by
    change s.pc + 4#64 = _
    rw [r.pc,BaseReward.bv64_add_add _ 28#64 4#64 32#64 rfl];rfl
  have sp : y.sp = addr (frameBase e a) := r.sp
  have live : y.status = .Running := r.run
  have mem := r.frame
  let t := (y.writeReg64 (.gpr 0#5) (addr (tmp e a))).advancePC
  have et : e.prog.evalInst i8 y = t := by
    rw [i8,evalAdd]
    change (y.writeReg64 (.gpr 0#5) (y.sp+addr 40)).advancePC = _
    rw [sp,frameAddress];rfl
  have pt : t.pc = wrapperPC e 36 := by change y.pc + 4#64 = _;rw [pc,advancePc]
  have xt := flatOne (s:=y) v.matching mem.loaded live pc (by decide)
    (by rw [old];cases a.preset <;> decide) (by simp only [old];exact dec8 _) rfl rfl et
  let u := (t.writeReg64 (.gpr 1#5) (addr (frameBase e a+48))).advancePC
  have eu : e.prog.evalInst i9 t = u := by
    rw [i9,evalAdd]
    change (t.writeReg64 (.gpr 1#5) (y.sp+addr 48)).advancePC = _
    rw [sp,frameAddress]
  have xu := flatOne (s:=t) v.matching mem.loaded live pt (by decide)
    (by rw [old];cases a.preset <;> decide) (by simp only [old];exact dec9 _) rfl rfl eu
  have pu : u.pc = wrapperPC e 40 := by change t.pc + 4#64 = _;rw [pt,advancePc]
  let b := l.root
  let inst := Instr.bl ((callImm (e.base+40#64) b).signExtend 64 <<< 2)
  let w := (u.writeReg64 (.gpr 30#5) (e.base+44#64)).setPC b
  have reach : e.base + 40#64 + ((callImm (e.base+40#64) b).signExtend 64 <<< 2) = b := by
    unfold b;rw [h.rootReach old];bv_omega
  have ew : e.prog.evalInst inst u = w := by
    dsimp only [inst,Arm64.Program.evalInst,execInstWithSvc]
    change u.pc = e.base + 40#64 at pu
    rw [pu,reach,BaseReward.bv64_add_add _ 40#64 4#64 44#64 rfl]
  have fetchCall : e.prog.fetchMem u.mem u.pc = some inst := by
    have hc := h.code
    rw [old] at hc
    rw [pu]
    exact caller_fetchAt hc ⟨10,by cases a.preset <;> decide⟩ u.mem
      (hc ▸ mem.loaded) inst (dec10 _ _ _ _)
  refine ⟨w,⟨live,rfl,sp,rfl,rfl,rfl,rfl,?_⟩,?_⟩
  · intro i lo hi
    have ne (k : Nat) (hk : k < 3 ∨ 28 < k) (lt : k < 32) : BitVec.ofNat 5 i ≠ BitVec.ofNat 5 k := by
      intro eq
      have := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    unfold w u t y argReg
    rw [BaseReward.readReg64_setPC,writeReg64_readReg64_diff _ _ _ _ (ne 30 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 1 (by decide) (by decide)),
        BaseReward.readReg64_advancePC,writeReg64_readReg64_diff _ _ _ _ (ne 0 (by decide) (by decide)),
        BaseReward.readReg64_advancePC]
    exact r.preserved i lo hi
  · intro f ev walk
    have last : DWalk e.prog e.mkEvent 0 u f (e.mkEvent inst u :: ev) :=
      .step live fetchCall (by simp [inst,isReturn]) (by rw [depthAfter_call 0 (by rfl),ew];exact walk)
    have events : [e.mkEvent i8 y,e.mkEvent i9 t,e.mkEvent inst u] = rootTrace e a l := by
      rw [v.matching.mkEvent]
      change u.pc = e.base+40#64 at pu
      change ([⟨y.pc,y.sp,[],none⟩,⟨t.pc,y.sp,[],none⟩,⟨u.pc,y.sp,[],
        some (u.pc+((callImm (e.base+40#64) b).signExtend 64 <<< 2))⟩] : List Event) = _
      rw [pc,pt,pu,sp,reach]
      rfl
    rw [← events]
    exact xt _ _ (xu _ _ last)

end Lantern.Proofs.ARM64.ValidatorReward
