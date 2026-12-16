import LanternProofs.ARM64.DbFindRoot.Test

namespace Lantern.Proofs.ARM64.DbFindRoot

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.DbFindRoot Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s t : State}


def calcTrace (e : Env) (a : Args) :=
  [atStep e a 8 [⟨false,addr (a.table+8),8⟩],atStep e a 9]

theorem compute (v : Admit e m a) (ent : Entry m a) (c : Cursor e m a s 8)
    (db : s.readReg64 (argReg 6) = addr a.table) (out : s.readReg64 (argReg 7) = addr a.out)
    (val : s.readReg64 (argReg 0) = addr (found m a)) :
    ∃ t, Cursor e m a t 10 ∧ Prefix e s t (calcTrace e a) ∧
      t.readReg64 (argReg 7) = addr a.out ∧
      t.readReg64 (argReg 0) = addr (found m a + first m a) := by
  have can : s.mem.canRead (addr (a.table+8)) 8 = true := by
    apply canRead8_of_canRead1
    intro j hj
    exact c.frame.readPerm _ (v.entry.readPerm _ (.inl (ent.readFirst _ (BaseReward.within_of_add ent.firstFit hj))))
  have ea : s.readReg64 (.gpr 6#5) + 8#64 = addr (a.table+8) := by
    change s.readReg64 (argReg 6) + 8#64 = _
    rw [db];exact (BitVec.ofNat_add ..).symm
  obtain ⟨t,C,P,V,R⟩ := move (x:=i8) (d:=9#5) (ac:=[⟨false,addr (a.table+8),8⟩])
    v c ⟨by decide,dec8⟩ rfl rfl (ValidatorReward.mkEvent_ldr_off s 9 6 _ _ ea) (by decide)
    (BaseReward.step_ldr_off e.prog s 9 6 (by decide) _ _ ea can)
  have inp : Inputs m s.mem.read8 a := fun q rd =>
    (c.outside q (fun st => (v.entry.stackApart q st).2.1 (.inl rd)) (ent.apart rd)).symm
  have v9 : t.readReg64 (.gpr 9#5) = addr (first m a) := by
    rw [V];apply BitVec.eq_of_toNat_eq
    unfold first
    rw [read64_toNat_eq_u64At _ _ (fun _ => rfl),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (SeenSize.u64At_lt ..),
      inp.table ent (d:=8) (by have := ent.headerFit;omega)]
  have v0 := (R 0#5 (by decide)).trans val
  let u := (t.writeReg64 (.gpr 0#5) (addr (found m a + first m a))).advancePC
  have add : e.prog.evalInst i9 t = u := by
    refine (lantern_app_store_slot.addRegStep e.prog t 0 0 9).trans ?_
    change (t.writeReg64 (.gpr 0#5) (t.readReg64 (.gpr 0#5) + t.readReg64 (.gpr 9#5))).advancePC = _
    rw [v0,v9]
    unfold addr
    rw [← BitVec.ofNat_add]
  have p9 := one (x:=i9) (ac:=[]) v C ⟨by decide,dec9⟩ rfl rfl rfl
  rw [add] at p9
  have rest (k : BitVec 5) (nk : k ≠ 0#5) : u.readReg64 (.gpr k) = t.readReg64 (.gpr k) := by
    unfold u
    rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_diff] <;> first | exact nk | exact Ne.symm nk | decide
  refine ⟨u,tick (d:=0#5) C (by decide) rfl rfl rfl rfl rest,P.append p9,
    (rest 7 (by decide)).trans ((R 7 (by decide)).trans out),?_⟩
  change u.readReg64 (.gpr 0#5) = _
  unfold u
  rw [BaseReward.readReg64_advancePC,writeReg64_readReg64_same _ _ (by decide)]

end Lantern.Proofs.ARM64.DbFindRoot
