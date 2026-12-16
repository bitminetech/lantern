import LanternProofs.X86_64.SeenAddBlock.Test

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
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

theorem step_i120 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i120 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.imulPair .q (s.regs.get .rax) 48#64).1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rax (.reg .rax) (some 48) (len := 4) hlive rfl rfl
  dsimp only [i120]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]
theorem step_i174 (s : Cpu) (hlive : s.ms = none) :
    let s' := X86.step i174 s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + 4#64 ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get .rax = (Value.imulPair .q (s.regs.get .r8) 48#64).1 ∧
    (∀ g, g ≠ .rax → s'.regs.get g = s.regs.get g) := by
  have h := step_imulr .q .rax (.reg .r8) (some 48) (len := 4) hlive rfl rfl
  dsimp only [i174]
  rw [h]
  refine ⟨hlive, rfl, rfl, by simp [Flags.mulFlags], ?_, ?_⟩
  · simp [Cpu.readOperand, getReg_q, Value.writeView_q]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]
theorem step_jmp_rel (s : Cpu) (disp : Val) (len : Nat) (hlive : Live s)
    (hcanon : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    X86.step ⟨.jmp (.rel disp), len⟩ s =
      { s with rip := s.rip + BitVec.ofNat 64 len + disp } := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, Live] at hlive ⊢; exact hlive
  simp [X86.step, hstop, Cpu.setRipChecked, hcanon]


theorem hitPath (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (hit : found m a ≠ missing) (c : Cursor e l s 120)
    (ptr : s.mem.readSize .q (cell e a 88) = addr (table a))
    (val : s.regs.get .rax = addr (found m a)) (incl : ∀ p, stack e p → stack viewer p) :
    ∃ t, Chunk e viewer s t [word e 120 i120,word e 124 i124,word e 129 i129] [] [] [] ∧
      Cursor e l t 133 ∧ t.mem = s.mem ∧ t.regs.get .rax = addr (dest m a) := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i120 s := ⟨_,rfl⟩
  have facts := step_i120 s c.live
  rw [← eq] at facts
  obtain ⟨live,mem,ip,df,x,reg⟩ := facts
  have cu := tick (t:=u) (k:=4) (g:=.rax) c live mem ip df (by simp [sysvCalleeSaved]) (by decide) reg
  have p := single (viewer:=viewer) (off:=120) (i:=i120) h v c.clean c.ip rfl (by decide)
    c.live eq (depthLocal h c.sp) [] [] [] rfl rfl rfl
  have small : found m a < 2^63 := by
    have := ent.range
    have := ((foundSpec m a).resolve_left hit).1
    omega
  rw [val] at x
  have product := x.trans (ValidatorReward.imulPair_q_of_small _ 48 small (by decide))
  obtain ⟨b,eqb⟩ : ∃ b, b = X86.step i124 u := ⟨_,rfl⟩
  have facts := step_add_reg_mem_q u .rax {base:=some .rsp,disp:=88} 5 live rfl
  erw [← eqb] at facts
  obtain ⟨lb,mb,ib,db,xb,rb⟩ := facts
  have cb := tick (t:=b) (k:=5) (g:=.rax) cu lb mb ib db (by simp [sysvCalleeSaved]) (by decide) rb
  have ea : u.regs.get .rsp + 88#64 = cell e a 88 := by rw [cu.sp];exact cellEq e a 88 (by decide)
  have q := single (viewer:=viewer) (off:=124) (i:=i124) h v cu.clean cu.ip rfl (by decide)
    live eqb (depthLocal h cu.sp) [] [] [] (by
      rw [visibleQ (b:=u.regs.get .rsp + 88#64) (by simp [i124,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ea]
      exact masked h v incl 16 (by decide)) rfl rfl
  have toNext : b.rip + addr 2 + 2#64 = e.base + 133#64 := by rw [cb.ip,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (b.rip + addr 2 + 2#64) = true := by
    rw [toNext];apply bytesLoaded_canonical_at (loadParent h v cb.clean) 133
    rw [linkedBytes_size];decide
  let t := { b with rip:=e.base + 133#64 }
  have st : t = X86.step i129 b := by
    have jump := step_jmp_rel b 2#64 2 (by simp [Live,lb]) can
    change X86.step i129 b = { b with rip := b.rip + addr 2 + 2#64 } at jump
    rw [toNext] at jump;exact jump.symm
  have last := single (viewer:=viewer) (off:=129) (i:=i129) h v cb.clean cb.ip rfl (by decide)
    lb st (depthLocal h cb.sp) [] [] [] rfl rfl rfl
  refine ⟨t,p.join (q.join last),⟨lb,rfl,cb.sp,cb.df,fun k hk => cb.saved k hk,cb.clean⟩,mb.trans mem,?_⟩
  change b.regs.get .rax = _
  simp [Ea.addr,Ea.offset] at xb
  change b.regs.get .rax = u.regs.get .rax + u.mem.readSize .q (u.regs.get .rsp + 88#64) at xb
  rw [xb,ea,mem,ptr,product,BitVec.ofNat_mul,BitVec.add_comm];exact destHit hit

def choose (m : Memory) (a : Args) := if found m a = missing then 0#64 else addr (dest m a)
def pathPC (m : Memory) (a : Args) := if found m a = missing then 138 else 210

theorem chooseNext (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (p : Cursor e l s 133) (val : s.regs.get .rax = choose m a) :
    ∃ t, Chunk e viewer s t [word e 133 i133,word e 136 i136] [] [] [] ∧
      Cursor e l t (pathPC m a) ∧ t.mem = s.mem ∧ t.regs.get .rax = choose m a := by
  obtain ⟨u,eq⟩ : ∃ u, u = X86.step i133 s := ⟨_,rfl⟩
  have facts := BaseReward.c_step_test_self s .rax 3 p.live
  erw [← eq] at facts
  obtain ⟨live,mem,ip,df,zf,reg⟩ := facts
  have pc : u.rip = e.base + 136#64 := by rw [ip,p.ip,BitVec.add_assoc];rfl
  have cl : Clean e u.mem := by rw [mem];exact p.clean
  have sp : u.regs.get .rsp = frame e := by rw [reg,p.sp]
  have c := single (viewer:=viewer) (off:=133) (i:=i133) h v p.clean p.ip rfl (by decide)
    p.live eq (depthLocal h p.sp) [] [] [] rfl rfl rfl
  have sel : (if Cc.eval .ne u.flags then u.rip + 2#64 + 72#64 else u.rip + 2#64) =
      e.base + addr (pathPC m a) := by
    rw [show Cc.eval .ne u.flags = !(Cc.eval .e u.flags) from rfl,zf,val,pc,choose,pathPC]
    split
    · simp only [BitVec.toNat_zero,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,BitVec.add_assoc];rfl
    · rename_i hit
      have nz : (addr (dest m a)).toNat ≠ 0 := fun he => ent.addrNe (.inl hit) (BitVec.eq_of_toNat_eq he)
      rw [decide_eq_false nz];simp only [Bool.not_false,ite_true,BitVec.add_assoc];rfl
  have can : canonical (if Cc.eval .ne u.flags then u.rip + 2#64 + 72#64 else u.rip + 2#64) = true := by
    rw [sel]
    apply bytesLoaded_canonical_at (loadParent h v cl)
    rw [linkedBytes_size]
    unfold pathPC;split <;> decide
  obtain ⟨t,eq'⟩ : ∃ t, t = X86.step i136 u := ⟨_,rfl⟩
  have facts := BaseReward.c_step_jcc u .ne 72#64 2 live can
  erw [← eq'] at facts
  obtain ⟨live',mem',ip',df',reg'⟩ := facts
  have d := single (viewer:=viewer) (off:=136) (i:=i136) h v cl pc rfl (by decide)
    live eq' (depthLocal h sp) [] [] [] rfl rfl rfl
  refine ⟨t,c.join d,⟨live',ip'.trans sel,by rw [reg',sp],by rw [df',df,p.df],?_,
    by rw [mem'];exact cl⟩,mem'.trans mem,by rw [reg',reg,val]⟩
  intro g hg
  rw [reg',reg];exact p.saved g hg

end Lantern.Proofs.X86_64.SeenAddBlock
