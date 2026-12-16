import LanternProofs.X86_64.ValidatorReward.Steps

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


open GetTotalActiveBalance (validatorsOffset validatorsPartOffset)

def lookupTrace (e : Contract.Env) (l : Site) : Trace :=
  let i := beginPC l
  [word e i getState,word e (i+4) getIndex,word e (i+9) readIndex,word e (i+12) (partOffset l.preset),
   word e (i+19) getPart,word e (i+22) scale,word e (i+26) balance]

def lookupReads (e : Contract.Env) (m : Memory) (a : Args) :=
  (visible e (addr a.index) ++ visible e (addr (a.state+validatorsOffset a.preset))) ++
    visible e (addr (location m a))

theorem publicWord (v : Valid e m a) (out : Outside e s.mem) {b : Nat} (ft : Fits b 8)
    (rd : ∀ p, Within b 8 p → readable m a p) :
    s.mem.readSize .q (addr b) = addr (u64At m b) := by
  apply BaseReward.readSize_q_of_agree _ _ _ ft
  intro j hj
  have w : Within b 8 (addr (b+j)) := by
    rw [addr,BitVec.ofNat_add];exact within_of_add ft hj
  rw [out _ (fun st => (v.stackApart _ st).2.1 (rd _ w)),v.memory]

theorem lookup (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (incl : ∀ p, stack e p → stack viewer p) (root : RootDone e m a l s) :
    ∃ u, Ready e l u (beginPC l+31) ∧ Chunk e viewer s u (lookupTrace e l) (lookupReads viewer m a) [] [] ∧
      u.mem = s.mem ∧ u.regs.get .rax = addr (effective m a) := by
  have H0 := root.ready
  have dim := dims l
  have hd0 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+0) = some getState :=
    (by unfold beginPC;cases l.k <;> rfl)
  have ea0 : Ea.addr {base:=some .rsp} s (s.rip + addr 4) = localAddr e l 0 := by
    simp [Ea.addr,Ea.offset,H0.sp,localAddr,frame]
  obtain ⟨s4,H4,P0,M4,V4,R4⟩ := memRead (viewer:=viewer) (d:=.rdi) (k:=4)
    (ea:={base:=some .rsp}) h v H0 hd0 (by unfold beginPC;cases l.k <;> decide)
    (by simp [sysvCalleeSaved]) (by decide) rfl ea0
  have hd4 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+4) = some getIndex :=
    (by unfold beginPC;cases l.k <;> rfl)
  have ea4 : Ea.addr {base:=some .rsp,disp:=8} s4 (s4.rip + addr 5) = localAddr e l 8 := by
    simp [Ea.addr,Ea.offset,H4.sp];exact fadd e l 8 (by omega)
  obtain ⟨s9,H9,P4,M9,V9,R9⟩ := memRead (viewer:=viewer) (d:=.rsi) (k:=5)
    (ea:={base:=some .rsp,disp:=8}) h v H4 hd4 (by unfold beginPC;cases l.k <;> decide)
    (by simp [sysvCalleeSaved]) (by decide) rfl ea4

  rw [root.arg0] at V4
  rw [M4,root.arg1] at V9
  have hd9 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+9) = some readIndex :=
    (by unfold beginPC;cases l.k <;> rfl)
  have ea9 : Ea.addr {base:=some .rsi} s9 (s9.rip + addr 3) = addr a.index := by
    simp [Ea.addr,Ea.offset,V9]
  obtain ⟨s12,H12,P9,M12,V12,R12⟩ := memRead (viewer:=viewer) (d:=.rsi) (k:=3)
    (ea:={base:=some .rsi}) h v H9 hd9 (by unfold beginPC;cases l.k <;> decide)
    (by simp [sysvCalleeSaved]) (by decide) rfl ea9

  rw [M9,M4,publicWord (s:=s) v root.outside ent.fits (fun p hp => .inr hp)] at V12
  have base : s12.regs.get .rdi = addr a.state := by rw [R12 _ (by decide),R9 _ (by decide),V4]
  have hd12 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+12) = some (partOffset l.preset) :=
    (by unfold beginPC;cases l.k <;> rfl)
  have ea12 : Ea.addr {base:=some .rdi,disp:=addr (validatorsOffset l.preset)} s12 (s12.rip + addr 7) = addr (a.state+validatorsOffset a.preset) := by
    simp [Ea.addr,Ea.offset,base,h.preset,addr,BitVec.ofNat_add]
  obtain ⟨s19,H19,P12,M19,V19,R19⟩ := memRead (viewer:=viewer) (d:=.rcx) (k:=7)
    (ea:={base:=some .rdi,disp:=addr (validatorsOffset l.preset)}) h v H12 hd12 (by unfold beginPC;cases l.k <;> decide)
    (by simp [sysvCalleeSaved]) (by decide) rfl ea12

  have ft : Fits (a.state+validatorsOffset a.preset) 8 := by
    have le : validatorsOffset a.preset+8 ≤ GetTotalActiveBalance.beaconStateMinBytes a.preset :=
      by cases a.preset <;> decide
    have sz := ent.balance.2.1
    unfold Fits at *;omega
  rw [M12,M9,M4,publicWord (s:=s) v root.outside ft offset_read] at V19
  have hd19 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+19) = some getPart :=
    (by unfold beginPC;cases l.k <;> rfl)

  obtain ⟨s22,H22,P19,M22,V22,R22⟩ := advance (viewer:=viewer) (d:=.rcx) (rd:=[])
    h v H19 hd19 (by unfold beginPC;cases l.k <;> decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_add_reg_reg_q .rcx .rdi 3 s19 H19.live)
  have hd22 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+22) = some scale :=
    (by unfold beginPC;cases l.k <;> rfl)

  obtain ⟨s26,H26,P22,M26,V26,R26⟩ := advance (viewer:=viewer) (d:=.rsi) (rd:=[])
    h v H22 hd22 (by unfold beginPC;cases l.k <;> decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_shl_reg_7_q s22 .rsi 4 H22.live)
  have part : s26.regs.get .rcx = addr (a.state+validatorsPartOffset m a.toArgs) := by
    rw [R26 _ (by decide),V22,R19 .rdi (by decide),base,V19,BitVec.add_comm]
    exact (BitVec.ofNat_add _ _).symm
  have scaled : s26.regs.get .rsi = addr (128*idx m a) := by
    rw [V26,R22 _ (by decide),R19 _ (by decide),V12,BitVec.shiftLeft_eq_mul_twoPow,Nat.mul_comm 128]
    unfold addr;rw [BitVec.ofNat_mul];rfl
  have hd26 : instrAt l.k l.preset (disp e l) (rootDisp e l) (beginPC l+26) = some balance :=
    (by unfold beginPC;cases l.k <;> rfl)
  have ea26 : Ea.addr {base:=some .rcx,index:=some .rsi,scale:=.s1,disp:=80} s26 (s26.rip + addr 5) = addr (location m a) := by
    simp [Ea.addr,Ea.offset,Scale.toVal,part,scaled,location,addr,BitVec.ofNat_add]
  obtain ⟨s31,H31,P26,M31,V31,R31⟩ := memRead (viewer:=viewer) (d:=.rax) (k:=5)
    (ea:={base:=some .rcx,index:=some .rsi,scale:=.s1,disp:=80}) h v H26 hd26 (by unfold beginPC;cases l.k <;> decide)
    (by simp [sysvCalleeSaved]) (by decide) rfl ea26

  have M : s26.mem = s.mem := by rw [M26,M22,M19,M12,M9,M4]
  rw [M,publicWord (s:=s) v root.outside (location_fit ent) (location_read ent)] at V31
  refine ⟨s31,H31,?_,M31.trans M,V31⟩
  have p := ((((((P0.join P4).join P9).join P12).join P19).join P22).join P26)
  have mask0 : visible viewer (localAddr e l 0) = [] := masked h v incl (own l-0) (by omega)
  have mask8 : visible viewer (localAddr e l 8) = [] := masked h v incl (own l-8) (by omega)
  simp only [mask0,mask8,List.nil_append,List.append_nil] at p
  exact p

end Lantern.Proofs.X86_64.ValidatorReward
