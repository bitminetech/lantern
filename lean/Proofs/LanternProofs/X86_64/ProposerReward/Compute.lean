import LanternProofs.X86_64.ProposerReward.Invoke

namespace Lantern.Proofs.X86_64.ProposerReward

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetProposerReward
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

open Lantern.Reference (Memory)

theorem advance (h : Layout e a l) (v : Valid e m a) {i : Nat} (r : Ready e l s i)
    {x : Instr} {d : GPR} {z : Val} {rd : List Val}
    (hd : instrAt (disp e l) i = some x)
    (fit : i+x.len ≤ 52) (dest : d ∉ sysvCalleeSaved) (sp : GPR.rsp ≠ d)
    (read : dataBytes viewer false [(s,x)] = rd)
    (write : dataBytes viewer true [(s,x)] = [])
    (noCall : calls e [(s,x)] = [])
    (step : let t := X86.step x s
            t.ms = none ∧ t.mem = s.mem ∧ t.rip = s.rip + addr x.len ∧ t.flags.df = s.flags.df ∧
            t.regs.get d = z ∧ (∀ g, g ≠ d → t.regs.get g = s.regs.get g)) :
    ∃ t, Ready e l t (i+x.len) ∧ Chunk e viewer s t [word e i x] rd [] [] ∧
      t.mem = s.mem ∧ t.regs.get d = z ∧ ∀ g, g ≠ d → t.regs.get g = s.regs.get g := by
  obtain ⟨live,mem,pc,df,val,reg⟩ := step
  refine ⟨_,⟨live,?_,(reg _ sp).trans r.sp,df.trans r.df,keep dest r.saved reg,mem.symm ▸ r.clean⟩,
    single h v r.clean r.ip hd fit r.live rfl (depthLocal h r.sp) rd [] [] read write noCall,mem,val,reg⟩
  rw [pc,r.ip,BitVec.add_assoc,BitVec.ofNat_add]

private theorem step_mov_reg_imm_d (s : Cpu) (dst : GPR) (v : Val) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.mov .d (.reg dst) (.imm v), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧ s'.flags.df = s.flags.df ∧
    s'.regs.get dst = Value.trunc .d v ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have h := step_mov_reg_imm .d dst v (s := s) (len := len) (by simp [Live, hlive])
  dsimp only; rw [h]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView, Regs.get_set_same]
  · intro g hg; simp [Regs.get_set_ne _ _ _ _ hg.symm]

def calcTrace (e : Contract.Env) : Trace :=
  [word e 23 i23,word e 28 i28,word e 33 i33,word e 35 i35]

theorem compute (h : Layout e a l) (v : Valid e m a) (s : Cpu)
    (r : Resume e m a l t) (ok : good m a) (ready : Ready e l s 23) (mem : s.mem = t.mem) :
    ∃ u, Ready e l u 38 ∧ Chunk e e s u (calcTrace e) [] [] [] ∧
      u.mem = t.mem ∧ (u.regs.get .rax).toNat = reward m a := by
  have ad : s.regs.get .rsp + 8#64 = rsp e - addr 16 := by rw [ready.sp,frame];unfold addr;bv_omega
  have rd : accessOf i23 s = [⟨false,rsp e - addr 16,8⟩] := by
    rw [← ad];simp [i23,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]
  obtain ⟨a1,h1,p1,m1,v1,_⟩ := advance (viewer:=e) (d:=.rax) (rd:=[]) (x:=i23)
    h v ready rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    ((visibleOne rd).trans (masked h v (fun _ x => x) 16 (by decide))) rfl rfl
    (BaseReward.step_mov_load_rsp s .rax 8#64 5 ready.live)
  have amount : (a1.regs.get .rax).toNat = GetBaseReward.reward m a := by
    rw [v1,ad,mem]
    have eq := BaseReward.u64At_eq_readSize_q_toNat t.mem (tmp e) (slotFits h v 16 (by decide))
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
    exact eq.trans (r.result (r.status.trans ok)).2
  obtain ⟨a2,h2,p2,m2,v2,r2⟩ := advance (viewer:=e) (d:=.rcx) (rd:=[]) (x:=i28)
    h v h1 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (step_mov_reg_imm_d a1 .rcx 8 5 h1.live)
  obtain ⟨a3,h3,p3,m3,v3,r3⟩ := advance (viewer:=e) (d:=.rdx) (rd:=[]) (x:=i33)
    h v h2 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide)
    rfl rfl rfl (BaseReward.c_step_xor_d_self a2 .rdx 2 h2.live)
  have den : a3.regs.get .rcx = 8#64 := (r3 _ (by decide)).trans v2
  have nz : a3.regs.get .rcx ≠ 0#64 := by rw [den];decide
  obtain ⟨u,eq⟩ : ∃ x, x = X86.step ValidatorReward.divide a3 := ⟨_,rfl⟩
  have facts := ValidatorReward.step_div_rcx a3 h3.live v3 nz
  rw [← eq] at facts
  obtain ⟨live,m4,ip,df,v4,r4⟩ := facts
  have p4 := single (viewer:=e) (i:=i35) h v h3.clean h3.ip rfl (by decide)
    h3.live eq (depthLocal h h3.sp) [] [] [] rfl rfl rfl
  refine ⟨u,⟨live,?_,(r4 _ (by decide) (by decide)).trans h3.sp,df.trans h3.df,
      BaseReward.keepPair h3.saved r4,m4.symm ▸ h3.clean⟩,((p1.join p2).join p3).join p4,
      m4.trans (m3.trans (m2.trans (m1.trans mem))),?_⟩
  · rw [ip,h3.ip,BitVec.add_assoc];rfl
  · have fit := Nat.lt_of_le_of_lt (Nat.div_le_self (a1.regs.get .rax).toNat (8#64).toNat) (a1.regs.get .rax).isLt
    rw [v4,den,r3 _ (by decide),r2 _ (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,amount]
    rfl

end Lantern.Proofs.X86_64.ProposerReward
