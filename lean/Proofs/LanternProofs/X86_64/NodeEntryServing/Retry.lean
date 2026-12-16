import LanternProofs.X86_64.NodeEntryServing.Test

namespace Lantern.Proofs.X86_64.NodeEntryServing

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.NodeEntryServing
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem retryTarget (e : Contract.Env) (l : Site) : e.base + 71#64 + (disp e l - 39#64) = l.target := by
  unfold disp;bv_omega

def retryTrace (e : Contract.Env) (l : Site) : Trace :=
  [word e 45 i45,word e 49 i49,word e 54 i54,word e 59 i59,word e 66 (i66 (disp e l))]

theorem retry (h : Layout e a l) (v : Valid e m a) (p45 : Cursor e a s 45)
    (arg3 : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a l 216 71 t ∧ Saved e t ∧ Slots e a t ∧
      Chunk e e s t (retryTrace e l) [] [] [firstName] := by
  obtain ⟨s49,eq45⟩ : ∃ t, t = X86.step i45 s := ⟨_,rfl⟩
  have f45 := loadQ s .rsp 0#64 .rdi 4 p45.live
  erw [← eq45] at f45
  obtain ⟨li45,me45,ip45,df45,va45,rg45⟩ := f45
  have p49 := advance (j:=49) (n:=4) (r:=.rdi) p45 (by simp [sysvCalleeSaved]) (by decide)
    li45 me45 ip45 df45 rg45 rfl
  have ad45 : s.regs.get .rsp + 0#64 = rsp e - addr 40 := by rw [p45.sp];unfold frame addr;bv_omega
  rw [ad45] at va45
  have c45 := single (viewer:=e) (off:=45) (i:=i45) h v (p45.clean v) p45.ip rfl (by decide)
    p45.live eq45 (depthLocal h p45.sp) [] [] [] (by
      rw [visibleOne (b:=s.regs.get .rsp + 0#64) (by simp [i45,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad45];exact masked h v (fun _ x => x) 40 (by decide)) rfl rfl
  rw [p45.slots.table] at va45
  obtain ⟨s54,eq49⟩ : ∃ t, t = X86.step i49 s49 := ⟨_,rfl⟩
  have f49 := loadQ s49 .rsp 8#64 .rsi 5 p49.live
  erw [← eq49] at f49
  obtain ⟨li49,me49,ip49,df49,va49,rg49⟩ := f49
  have p54 := advance (j:=54) (n:=5) (r:=.rsi) p49 (by simp [sysvCalleeSaved]) (by decide)
    li49 me49 ip49 df49 rg49 rfl
  have ad49 : s49.regs.get .rsp + 8#64 = rsp e - addr 32 := by rw [p49.sp];unfold frame addr;bv_omega
  rw [ad49] at va49
  have c49 := single (viewer:=e) (off:=49) (i:=i49) h v (p49.clean v) p49.ip rfl (by decide)
    p49.live eq49 (depthLocal h p49.sp) [] [] [] (by
      rw [visibleOne (b:=s49.regs.get .rsp + 8#64) (by simp [i49,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad49];exact masked h v (fun _ x => x) 32 (by decide)) rfl rfl
  rw [p49.slots.layout] at va49
  obtain ⟨s59,eq54⟩ : ∃ t, t = X86.step i54 s54 := ⟨_,rfl⟩
  have f54 := loadQ s54 .rsp 16#64 .rdx 5 p54.live
  erw [← eq54] at f54
  obtain ⟨li54,me54,ip54,df54,va54,rg54⟩ := f54
  have p59 := advance (j:=59) (n:=5) (r:=.rdx) p54 (by simp [sysvCalleeSaved]) (by decide)
    li54 me54 ip54 df54 rg54 rfl
  have ad54 : s54.regs.get .rsp + 16#64 = rsp e - addr 24 := by rw [p54.sp];unfold frame addr;bv_omega
  rw [ad54] at va54
  have c54 := single (viewer:=e) (off:=54) (i:=i54) h v (p54.clean v) p54.ip rfl (by decide)
    p54.live eq54 (depthLocal h p54.sp) [] [] [] (by
      rw [visibleOne (b:=s54.regs.get .rsp + 16#64) (by simp [i54,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad54];exact masked h v (fun _ x => x) 24 (by decide)) rfl rfl
  rw [p54.slots.entry] at va54

  obtain ⟨s66,eq59⟩ : ∃ y, y = X86.step i59 s59 := ⟨_,rfl⟩
  have fact59 := step_key59 s59 p59.live
  erw [← eq59] at fact59
  obtain ⟨live66,mem66,ip66,dir66,val66,reg66⟩ := fact59
  have p66 := advance (j:=66) (n:=7) (r:=.rdx) p59 (by simp [sysvCalleeSaved]) (by decide)
    live66 mem66 ip66 dir66 reg66 rfl
  have c59 := single (viewer:=e) (off:=59) (i:=i59) h v (p59.clean v) p59.ip rfl
    (by decide) p59.live eq59 (depthLocal h p59.sp) [] [] [] rfl rfl rfl
  have set66 : s66.regs.get .rdx = addr (a.block+216) := by rw [val66,va54];exact (BitVec.ofNat_add ..).symm
  have pc66 := p66.ip
  have sp66 := p66.sp
  have df66 := p66.df
  have save66 := p66.saved
  have ret : s66.rip + 5#64 = e.base + 71#64 := by rw [pc66,BitVec.add_assoc];rfl
  have target : s66.rip + 5#64 + (disp e l - 39#64) = l.target := by rw [ret];exact retryTarget e l
  have ad66 : s66.regs.get .rsp - 8#64 = callAddr e := by rw [sp66,fsub]
  obtain ⟨s71,eq66⟩ : ∃ y, y = X86.step (i66 (disp e l)) s66 := ⟨_,rfl⟩
  have fact66 := step_call_rel s66 ((disp e l - 39#64)) live66 (by rw [target];exact h.canon)
  try dsimp only at fact66
  have tmp66 := eq66.symm
  dsimp only [i66] at tmp66
  erw [tmp66] at fact66
  obtain ⟨live71,mem71,ip71,dir71,val71,reg71⟩ := fact66
  have df71 := dir71.trans df66
  have c66 := single (viewer:=e) (off:=66) (i:=(i66 (disp e l))) h v (p66.clean v) pc66 rfl
    (by change 66+5 ≤ 76;decide) live66 eq66 (depthLocal h sp66) [] [] [firstName] rfl (by rw [visibleOne (b:=s66.regs.get .rsp - 8#64) (by rfl),ad66];exact masked h v (fun _ x => x) 48 (by decide)) (by change [e.calleeName (s66.rip + 5#64 + (disp e l - 39#64))] = _;rw [target,h.name,firstName])
  have save71 := keep (r:=.rsp) (by simp [sysvCalleeSaved]) save66 reg71
  rw [ad66,ret,callAddr] at mem71

  refine ⟨s71,⟨live71,ip71.trans target,val71.trans ad66,df71,?_,?_,?_,?_,?_,?_⟩,save71,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [reg71 _ (by decide),reg66 _ (by decide),rg54 _ (by decide),rg49 _ (by decide),va45]
  · rw [reg71 _ (by decide),reg66 _ (by decide),rg54 _ (by decide),va49]
  · rw [reg71 _ (by decide),set66]
  · rw [reg71 _ (by decide),reg66 _ (by decide),rg54 _ (by decide),rg49 _ (by decide),rg45 _ (by decide),arg3]
  · unfold callAddr;rw [mem71,readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · intro q ns nw
    rw [mem71,writeN_q_unchanged _ _ _ (slotFits h v 48 (by decide)) q
      (fun x => ns (slotIn h v 48 (by decide) q x)),p66.outside q ns nw]
  · rw [mem71,other h v _ 48 40 (by decide) (by decide) (by decide)]
    exact p66.slots.table
  · rw [mem71,other h v _ 48 32 (by decide) (by decide) (by decide)]
    exact p66.slots.layout
  · rw [mem71,other h v _ 48 24 (by decide) (by decide) (by decide)]
    exact p66.slots.entry
  · rw [mem71,other h v _ 48 16 (by decide) (by decide) (by decide)]
    exact p66.slots.out
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem71,other h v _ 48 0 (by decide) (by decide) (by decide)]
    rw [BitVec.sub_zero];exact p66.slots.caller
  · have total := c45.join (c49.join (c54.join (c59.join c66)))
    simp only [List.nil_append,List.append_nil] at total
    exact total

end Lantern.Proofs.X86_64.NodeEntryServing
