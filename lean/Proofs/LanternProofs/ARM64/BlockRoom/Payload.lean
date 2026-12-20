import LanternProofs.BlockRoom.Backend
import LanternProofs.ARM64.BlockRoom.Frame

namespace Lantern.ARM64.BlockRoom

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.BlockRoom
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p h pos n x y : Nat}

private theorem memPC (s : State) (v : BitVec 64) : (s.setPC v).mem = s.mem := rfl

theorem blockPayload (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payload s →
    ∃ t, (if a.withdrawBytes ≤ a.extent-a.first 112 then (backend e m a).finish t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayload a .arm64) := by
  intro s hb hs
  let s740 := s
  obtain ⟨h740,arg0,arg1,mem⟩ := hs
  have vb := he.parent hb
  have withdraw : u64At m (a.table+128) = a.withdrawBytes := by rw [he.layout _ (by decide) (by decide)];simp [Args.field,hb]
  obtain ⟨s744,h744,p740,v740,k740,m740⟩ := readAt ha he h740 (by decide) 3 5 128 (by decide) rfl
    (he.tableWord 128 (by decide) (by decide)) (by rw [arg1];exact addrPlus _ 128) (a.withdrawBytes) (withdraw)
  obtain ⟨s748,h748,p744,v744,k744,m744⟩ := readAt ha he h744 (by decide) 4 5 112 (by decide) rfl
    (he.tableWord 112 (by decide) (by decide)) (by rw [((k740 5 (by decide) (by decide)).trans arg1)];exact addrPlus _ 112) (a.field 112) (he.layout 112 (by decide) (by decide))
  obtain ⟨s752,h752,p748,v748,k748,m748⟩ := register ha h748 (by decide) (show (ops e a)[187]! = regOp .ADD (r 4) (r 4) (r 0) from rfl) rfl rfl
    4 (by decide) (addr (a.slot 112)) (by rw [addRegStep,v744,((k744 0 (by decide) (by decide)).trans ((k740 0 (by decide) (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h748.pc,h748.sp,rfl,rfl⟩)
  obtain ⟨s756,h756,p752,v752,k752,m752⟩ := readAt ha he h752 (by decide) 6 0 0 (by decide) rfl
    (he.sizeWord) (by rw [((k748 0 (by decide) (by decide)).trans ((k744 0 (by decide) (by decide)).trans ((k740 0 (by decide) (by decide)).trans arg0)))];exact BitVec.add_zero _) (a.extent) (he.stateSize)
  obtain ⟨s760,h760,p756,v756,k756,m756⟩ := readAt ha he h756 (by decide) 7 4 0 (by decide) rfl
    (vb.last.word he) (by rw [((k752 4 (by decide) (by decide)).trans v748)];exact BitVec.add_zero _) (a.first 112) (vb.last.value)
  obtain ⟨s764,h764,p760,v760,k760,m760⟩ := register ha h760 (by decide) (show (ops e a)[190]! = regOp .SUB (r 6) (r 6) (r 7) from rfl) rfl rfl
    6 (by decide) (addr (a.extent-a.first 112)) (by rw [subRegStep,((k756 6 (by decide) (by decide)).trans v752),v756,addrMinus (vb.last.inside)] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h760.pc,h760.sp,rfl,rfl⟩)
  let s768 := flags s764 (addr (a.extent-a.first 112)) (addr (a.withdrawBytes))
  have h768 : Ready e m a 192 s768 := h764.flags _ _
  have p764 := one (t:=s768) ha h764 (by decide) (show (ops e a)[191]! = regOp .SUBS .xzr (r 6) (r 3) from rfl) rfl rfl
    (by rw [cmpStep,v760,((k760 3 (by decide) (by decide)).trans ((k756 3 (by decide) (by decide)).trans ((k752 3 (by decide) (by decide)).trans ((k748 3 (by decide) (by decide)).trans ((k744 3 (by decide) (by decide)).trans v740)))))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h764.pc,h764.sp,rfl,rfl⟩)
  by_cases ok : a.withdrawBytes ≤ a.extent-a.first 112
  · simp only [ite_eq_left ok]
    let s772 := s768.advancePC
    have h772 : Ready e m a 193 s772 := h768.inc
    have p768 := one (t:=s772) ha h768 (by decide) (show (ops e a)[192]! = .bCond .CC (156) from rfl) rfl rfl
      (by rw [branch _ _ _ _ false (show ConditionHolds .CC s768.pstate = false from (condCC (addr (a.extent-a.first 112)) (addr (a.withdrawBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt),addrNat (withdrawLt a)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h768.pc,h768.sp,rfl,rfl⟩)
    have k768 : ∀ d, get s772 d = get s768 d := fun d => getPc s768 d _
    have m768 : s772.mem = s768.mem := memPC s768 _
    exact ⟨s772,⟨h772,
        (congrArg (fun b : Arm64.Memory => b.read8) (m768.trans (m760.trans (m756.trans (m752.trans (m748.trans (m744.trans m740))))))).trans mem⟩,
      (p740.join (p744.join (p748.join (p752.join (p756.join (p760.join (p764.join p768)))))))⟩
  · simp only [ite_eq_right ok]
    let s924 := s768.setPC (s768.pc+(156))
    have h924 : Ready e m a 231 s924 := h768.hop (156) (j:=231) rfl
    have p768 := one (t:=s924) ha h768 (by decide) (show (ops e a)[192]! = .bCond .CC (156) from rfl) rfl rfl
      (by rw [branch _ _ _ _ true (show ConditionHolds .CC s768.pstate = true from (condCC (addr (a.extent-a.first 112)) (addr (a.withdrawBytes))).trans (by apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,BitVec.lt_def,addrNat (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt),addrNat (withdrawLt a)];simp <;> omega))] <;> rfl) .none (Event.mk.injEq .. |>.mpr ⟨h768.pc,h768.sp,rfl,rfl⟩)
    have k768 : ∀ d, get s924 d = get s768 d := fun d => getPc s768 d _
    have m768 : s924.mem = s768.mem := memPC s768 _
    exact ⟨s924,⟨h924,
        (congrArg (fun b : Arm64.Memory => b.read8) (m768.trans (m760.trans (m756.trans (m752.trans (m748.trans (m744.trans m740))))))).trans mem⟩,
      (p740.join (p744.join (p748.join (p752.join (p756.join (p760.join (p764.join p768)))))))⟩

end Lantern.ARM64.BlockRoom
