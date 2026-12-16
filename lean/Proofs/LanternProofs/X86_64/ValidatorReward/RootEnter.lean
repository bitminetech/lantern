import LanternProofs.X86_64.ValidatorReward.Root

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

def rootTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base+36#64,i36),(e.base+41#64,i41),(e.base+46#64,i46 (rootDisp e l))]

theorem callRoot (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) (old : l.k = true) (ready : Ready e l s 36) :
    ∃ u, Chunk e viewer s u (rootTrace e l) [] [] ["lantern_integer_squareroot"] ∧ AtRoot e viewer l s u := by
  let s36 := s
  have live36 := ready.live
  have pc36 : s36.rip = e.base + 36#64 := ready.ip
  have sp36 := ready.sp
  have cl36 := ready.clean
  have save36 := ready.saved
  obtain ⟨s41,eq36⟩ : ∃ t, t = X86.step i36 s36 := ⟨_,rfl⟩
  have facts36 := step_lea_rdi_local s36 live36
  try dsimp only at facts36
  have st36 := eq36.symm
  dsimp only [i36] at st36
  erw [st36] at facts36
  obtain ⟨live41,mem41,ip41,df41,val41,reg41⟩ := facts36
  have pc41 : s41.rip = e.base + 41#64 := by rw [ip41,pc36,BitVec.add_assoc] <;> rfl
  have c36 := single (viewer := viewer) (off := 36) (i := i36) h v cl36 pc36 (by rw [old];rfl) (by change 36 + 5 ≤ len l.k;cases l.k <;> decide)
    live36 eq36 (depthLocal h sp36) [] [] [] rfl rfl rfl

  have sp41 : s41.regs.get .rsp = frame e l := by rw [reg41 _ (by decide),sp36]
  have cl41 : Clean e s41.mem := mem41.symm ▸ cl36
  have save41 := keep (r := .rdi) (by simp [sysvCalleeSaved]) save36 reg41
  obtain ⟨s46,eq41⟩ : ∃ t, t = X86.step i41 s41 := ⟨_,rfl⟩
  have facts41 := step_lea_rsi_local s41 live41
  try dsimp only at facts41
  have st41 := eq41.symm
  dsimp only [i41] at st41
  erw [st41] at facts41
  obtain ⟨live46,mem46,ip46,df46,val46,reg46⟩ := facts41
  have pc46 : s46.rip = e.base + 46#64 := by rw [ip46,pc41,BitVec.add_assoc] <;> rfl
  have c41 := single (viewer := viewer) (off := 41) (i := i41) h v cl41 pc41 (by rw [old];rfl) (by change 41 + 5 ≤ len l.k;cases l.k <;> decide)
    live41 eq41 (depthLocal h sp41) [] [] [] rfl rfl rfl

  have sp46 : s46.regs.get .rsp = frame e l := by rw [reg46 _ (by decide),sp41]
  have cl46 : Clean e s46.mem := mem46.symm ▸ cl41
  have save46 := keep (r := .rsi) (by simp [sysvCalleeSaved]) save41 reg46
  have ret : s46.rip + 5#64 = e.base + 51#64 := by rw [pc46,BitVec.add_assoc]; rfl
  have target : s46.rip + 5#64 + rootDisp e l = l.root := by rw [ret]; unfold rootDisp; bv_omega
  have callAddr : s46.regs.get .rsp - 8#64 = rsp e - 64#64 := by rw [sp46,frame,own,old,ite_eq_left rfl]; bv_omega
  obtain ⟨s51,eq46⟩ : ∃ t, t = X86.step (i46 (rootDisp e l)) s46 := ⟨_,rfl⟩
  have facts46 := step_call_rel s46 (rootDisp e l) live46 (by rw [target]; exact h.rootCanon)
  try dsimp only at facts46
  have st46 := eq46.symm
  dsimp only [i46] at st46
  erw [st46] at facts46
  obtain ⟨live51,mem51,ip51,df51,val51,reg51⟩ := facts46
  have c46 := single (viewer := viewer) (off := 46) (i := (i46 (rootDisp e l))) h v cl46 pc46 (by rw [old];rfl) (by change 46 + 5 ≤ len l.k;cases l.k <;> decide)
    live46 eq46 (depthLocal h sp46) [] [] ["lantern_integer_squareroot"] rfl (by
      rw [visibleOne (b := s46.regs.get .rsp - 8#64) (by rfl)]
      rw [callAddr]; exact masked h v incl 64 (by decide)) (by
      change [e.calleeName (s46.rip + 5#64 + rootDisp e l)] = _
      rw [target,h.rootName])

  rw [callAddr,ret] at mem51
  refine ⟨s51,(c36.join c41).join c46,live51,ip51.trans target,val51.trans callAddr,?_,
    keep (r := .rsp) (by simp [sysvCalleeSaved]) save46 reg51,?_,?_,?_,?_⟩
  · rw [df51,df46,df41]; exact ready.df
  · rw [reg51 _ (by decide),reg46 _ (by decide),val41,sp36]
    simp only [BaseReward.tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,frame,own,old,ite_true]; bv_omega
  · rw [reg51 _ (by decide),val46,sp41]
    simp only [BaseReward.rootSlot,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq,frame,own,old,ite_true]; bv_omega
  · rw [mem51,readSize_q_writeN_self _ _ _ (slotFits h v 64 (by decide))]
  · rw [mem51,mem46,mem41]

end Lantern.Proofs.X86_64.ValidatorReward
