import LanternProofs.X86_64.ValidatorReward.Lookup

namespace Lantern.Proofs.X86_64.ValidatorReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetBaseReward
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000


set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def storePC (l : Site) := if l.k then 97 else 85

def calcTrace (e : Contract.Env) (l : Site) : Trace :=
  if l.k then [word e 82 factor,word e 86 BaseReward.i48,word e 88 divideRoot,word e 93 quarter]
  else [word e 67 increment,word e 74 BaseReward.i48,word e 76 divide,word e 79 multiply]

theorem readHidden (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) : visible viewer (opAddr e l) = [] := by
  unfold opAddr
  split
  · exact masked h v incl 24 (by decide)
  · exact masked h v incl 16 (by decide)

theorem operandSmall (m : Memory) (a : Args) :
    GetBaseRewardPerIncrement.reward (total m a) < 2^63 := by
  exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by decide : GetBaseRewardPerIncrement.numerator < 2^63)


theorem compute_phase0 (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (hk : l.k = true) (ent : Entry m a)
    (root : RootDone e m a l t) (start : Ready e l s (beginPC l+31))
    (mem : s.mem = t.mem) (eff : s.regs.get .rax = addr (effective m a)) :
    ∃ u, Ready e l u (storePC l) ∧ Chunk e viewer s u (calcTrace e l) [] [] [] ∧ u.mem = t.mem ∧
      (u.regs.get .rax).toNat = reward m a := by
  have H : Ready e l s 82 := by unfold beginPC at start;rw [hk] at start;exact start
  have hd82 : instrAt l.k l.preset (disp e l) (rootDisp e l) 82 = some factor :=
    (by rw [hk];rfl)
  obtain ⟨s82,H82,P82,M82,V82,R82⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=[])
    h v H hd82 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_factor s H.live)
  have hd86 : instrAt l.k l.preset (disp e l) (rootDisp e l) 86 = some BaseReward.i48 :=
    (by rw [hk];rfl)
  obtain ⟨s86,H86,P86,M86,V86,R86⟩ := advance (viewer:=viewer) (d:=.rdx) (rd:=[])
    h v H82 hd86 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (BaseReward.c_step_xor_d_self s82 .rdx 2 H82.live)

  have is0 : a.fork = .phase0 := by simpa [h.fork,early] using hk
  have small := ent.scaled is0
  have top : effective m a < 2^63 := by omega
  have num : s86.regs.get .rax = addr (effective m a * 64) := by
    rw [R86 _ (by decide),V82,eff];exact imulPair_q_of_small (effective m a) 64 top (by decide)
  let ea : Ea := {base := some .rsp,disp := 32}
  have ad : ea.addr s86 (s86.rip + 5#64) = opAddr e l := by
    simp [ea,Ea.addr,Ea.offset,H86.sp,frame,own,opAddr,hk,addr];bv_omega
  have amount : (s86.mem.readSize .q (ea.addr s86 (s86.rip + 5#64))).toNat = operand m a := by
    rw [ad,M86,M82,mem,root.value,BitVec.toNat_ofNat,Nat.mod_eq_of_lt root.upper]
  have nz : s86.mem.readSize .q (ea.addr s86 (s86.rip + 5#64)) ≠ 0#64 := by
    intro bad
    rw [bad] at amount
    exact (Nat.ne_of_gt (root.lower hk)) amount.symm
  have hd88 : instrAt l.k l.preset (disp e l) (rootDisp e l) 88 = some divideRoot :=
    (by rw [hk];rfl)

  obtain ⟨s88,eq⟩ : ∃ u, u = X86.step divideRoot s86 := ⟨_,rfl⟩
  have facts := BaseReward.c_step_div_mem s86 ea H86.live rfl V86 nz
  have eq' := eq.symm
  erw [eq'] at facts
  obtain ⟨live,M88,ip,df,V88,R88⟩ := facts
  have H88 : Ready e l s88 93 := by
    refine ⟨live,?_,(R88 _ (by decide) (by decide)).trans H86.sp,df.trans H86.df,
      BaseReward.keepPair H86.saved R88,M88.symm ▸ H86.clean⟩
    rw [ip,H86.ip,BitVec.add_assoc];rfl
  have P88 := single (viewer:=viewer) h v H86.clean H86.ip hd88 (by rw [hk];decide)
    H86.live eq (depthLocal h H86.sp) [] [] [] (by rw [visibleOne (b:=ea.addr s86 (s86.rip + 5#64)) (by rfl),ad];exact readHidden h v incl) rfl rfl
  have hd93 : instrAt l.k l.preset (disp e l) (rootDisp e l) 93 = some quarter :=
    (by rw [hk];rfl)
  obtain ⟨s93,H93,P93,M93,V93,R93⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=[])
    h v H88 hd93 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (c_step_shr_q_nz s88 .rax 2 4 H88.live (by decide))
  refine ⟨s93,?_,?_,M93.trans (M88.trans (M86.trans (M82.trans mem))),?_⟩
  · rw [storePC,hk];exact H93
  · rw [calcTrace,hk];exact (((P82.join P86).join P88).join P93)

  · have less := Nat.lt_of_le_of_lt (Nat.div_le_self _ (operand m a)) small
    rw [V93,V88,amount,num,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
      BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt less,Nat.shiftRight_eq_div_pow]
    simp only [reward,operand,is0,← h.fork,hk,ite_true]
    rfl

theorem compute_later (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (hk : l.k = false) (ok : good m a)
    (root : RootDone e m a l t) (start : Ready e l s (beginPC l+31))
    (mem : s.mem = t.mem) (eff : s.regs.get .rax = addr (effective m a)) :
    ∃ u, Ready e l u (storePC l) ∧ Chunk e viewer s u (calcTrace e l) [] [] [] ∧ u.mem = t.mem ∧
      (u.regs.get .rax).toNat = reward m a := by
  have H : Ready e l s 67 := by unfold beginPC at start;rw [hk] at start;exact start
  have hd67 : instrAt l.k l.preset (disp e l) (rootDisp e l) 67 = some increment :=
    (by rw [hk];rfl)
  obtain ⟨s67,H67,P67,M67,V67,R67⟩ := advance (viewer:=viewer) (d:=.rcx) (rd:=[])
    h v H hd67 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_mov_reg_imm_q .rcx 1000000000#64 7 s H.live)
  have hd74 : instrAt l.k l.preset (disp e l) (rootDisp e l) 74 = some BaseReward.i48 :=
    (by rw [hk];rfl)
  obtain ⟨s74,H74,P74,M74,V74,R74⟩ := advance (viewer:=viewer) (d:=.rdx) (rd:=[])
    h v H67 hd74 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (BaseReward.c_step_xor_d_self s67 .rdx 2 H67.live)

  have late : a.fork ≠ .phase0 := by simpa [h.fork,early] using hk
  have den : s74.regs.get .rcx = addr 1000000000 := (R74 _ (by decide)).trans V67
  have nz : s74.regs.get .rcx ≠ 0#64 := by rw [den];decide
  have hd76 : instrAt l.k l.preset (disp e l) (rootDisp e l) 76 = some divide :=
    (by rw [hk];rfl)

  obtain ⟨s76,eq⟩ : ∃ u, u = X86.step divide s74 := ⟨_,rfl⟩
  have facts := step_div_rcx s74 H74.live V74 nz
  have eq' := eq.symm
  erw [eq'] at facts
  obtain ⟨live,M76,ip,df,V76,R76⟩ := facts
  have H76 : Ready e l s76 79 := by
    refine ⟨live,?_,(R76 _ (by decide) (by decide)).trans H74.sp,df.trans H74.df,
      BaseReward.keepPair H74.saved R76,M76.symm ▸ H74.clean⟩
    rw [ip,H74.ip,BitVec.add_assoc];rfl
  have P76 := single (viewer:=viewer) h v H74.clean H74.ip hd76 (by rw [hk];decide)
    H74.live eq (depthLocal h H74.sp) [] [] [] rfl rfl rfl

  have ad : s76.regs.get .rsp + 24#64 = opAddr e l := by
    simp [H76.sp,frame,own,opAddr,hk,addr];bv_omega
  have rd : accessOf multiply s76 = [⟨false,opAddr e l,8⟩] := by
    rw [← ad];simp [multiply,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]
  have hd79 : instrAt l.k l.preset (disp e l) (rootDisp e l) 79 = some multiply :=
    (by rw [hk];rfl)
  obtain ⟨s79,H79,P79,M79,V79,R79⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=[])
    h v H76 hd79 (by rw [hk];decide) (by simp [sysvCalleeSaved]) (by decide)
    ((visibleOne rd).trans (readHidden h v incl)) rfl rfl (step_product s76 H76.live)
  refine ⟨s79,?_,?_,M79.trans (M76.trans (M74.trans (M67.trans mem))),?_⟩
  · rw [storePC,hk];exact H79
  · rw [calcTrace,hk];exact (((P67.join P74).join P76).join P79)

  · have fit : effective m a < 2^64 := IntegerSquareroot.u64At_lt _ _
    have num : s76.regs.get .rax = addr (effective m a / 1000000000) := by
      rw [V76,den,R74 .rax (by decide),R67 .rax (by decide),eff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
      rfl
    have small : effective m a / 1000000000 < 2^63 := by omega
    have bound := operandSmall m a
    have safe : effective m a / 1000000000 * GetBaseRewardPerIncrement.reward (total m a) < 2^64 :=
      incrementBound m a (GetBaseReward.safe ok)
    rw [V79,num,ad,M76,M74,M67,mem,root.value]
    simp only [operand,← h.fork,hk,Bool.false_eq_true,ite_false,response,reward,late]
    rw [imulPair_q_of_small _ _ small bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt safe]
    rfl

end Lantern.Proofs.X86_64.ValidatorReward
