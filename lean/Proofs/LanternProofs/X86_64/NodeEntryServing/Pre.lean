import LanternProofs.X86_64.NodeEntryServing.Steps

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


theorem targetEq (e : Contract.Env) (l : Site) : e.base + 32#64 + disp e l = l.target := by
  unfold disp;bv_omega

def firstName := "lantern_node_serving"
def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + addr 0,i0),
    (e.base + addr 4,i4),
    (e.base + addr 8,i8),
    (e.base + addr 13,i13),
    (e.base + addr 18,i18),
    (e.base + addr 23,i23),
    (e.base + addr 27,(i27 (disp e l)))]

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  ready : Ready e a l 72 32 s
  saved : Saved e s
  slots : Slots e a s
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] [firstName]

theorem beginCall (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 : s0.ms = none := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have out0 : Outside e s0.mem := fun _ _ => rfl
  have save0 : Saved e s0 := fun _ _ => rfl
  have df0 : s0.flags.df = false := v.direction
  have arg0 : s0.regs.get .rdi = addr a.table := v.argValues 0 (by simp [argsList])
  have arg1 : s0.regs.get .rsi = addr a.layout := v.argValues 1 (by simp [argsList])
  have arg2 : s0.regs.get .rdx = addr a.block := v.argValues 2 (by simp [argsList])
  have arg3 : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ y, y = X86.step i0 s0 := ⟨_,rfl⟩
  have fact0 := step_sub_rsp s0 live0
  try dsimp only at fact0
  have tmp0 := eq0.symm
  dsimp only [i0] at tmp0
  erw [tmp0] at fact0
  obtain ⟨live4,mem4,ip4,dir4,val4,reg4⟩ := fact0
  have df4 := dir4.trans df0
  have c0 := single (viewer:=viewer) (off:=0) (i:=i0) h v (cleanStack v out0) pc0 rfl
    (by change 0+4 ≤ 76;decide) live0 eq0 (depth0 h sp0) [] [] [] rfl rfl rfl
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have sp4 : s4.regs.get .rsp = frame e := val4
  have save4 := keep (r:=.rsp) (by simp [sysvCalleeSaved]) save0 reg4
  have out4 : Outside e s4.mem := by rw [mem4];exact out0

  have ad4 : s4.regs.get .rsp + 0#64 = rsp e - addr 40 := by
    rw [sp4];unfold frame addr;bv_omega
  obtain ⟨s8,eq4⟩ : ∃ y, y = X86.step i4 s4 := ⟨_,rfl⟩
  have fact4 := step_mov_store_rsp_disp s4 0#64 .rdi 4 live4
  try dsimp only at fact4
  have tmp4 := eq4.symm
  dsimp only [i4] at tmp4
  erw [tmp4] at fact4
  obtain ⟨live8,mem8,ip8,dir8,reg8⟩ := fact4
  have df8 := dir8.trans df4
  have c4 := single (viewer:=viewer) (off:=4) (i:=i4) h v (cleanStack v out4) pc4 rfl
    (by change 4+4 ≤ 76;decide) live4 eq4 (depthLocal h sp4) [] [] [] rfl (by
      rw [visibleOne (b:=s4.regs.get .rsp + 0#64) (by simp [i4,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad4]
      exact masked h v incl 40 (by decide)) rfl
  have pc8 : s8.rip = e.base + 8#64 := by rw [ip8,pc4,BitVec.add_assoc] <;> rfl
  have sp8 : s8.regs.get .rsp = frame e := by rw [reg8,sp4]
  have save8 : Saved e s8 := by intro g hg;rw [reg8];exact save4 g hg
  rw [ad4,reg4 _ (by decide),arg0] at mem8
  have out8 : Outside e s8.mem := by rw [mem8];exact store h v out4 40 (by decide) _

  have ad8 : s8.regs.get .rsp + 8#64 = rsp e - addr 32 := by
    rw [sp8];unfold frame addr;bv_omega
  obtain ⟨s13,eq8⟩ : ∃ y, y = X86.step i8 s8 := ⟨_,rfl⟩
  have fact8 := step_mov_store_rsp_disp s8 8#64 .rsi 5 live8
  try dsimp only at fact8
  have tmp8 := eq8.symm
  dsimp only [i8] at tmp8
  erw [tmp8] at fact8
  obtain ⟨live13,mem13,ip13,dir13,reg13⟩ := fact8
  have df13 := dir13.trans df8
  have c8 := single (viewer:=viewer) (off:=8) (i:=i8) h v (cleanStack v out8) pc8 rfl
    (by change 8+5 ≤ 76;decide) live8 eq8 (depthLocal h sp8) [] [] [] rfl (by
      rw [visibleOne (b:=s8.regs.get .rsp + 8#64) (by simp [i8,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad8]
      exact masked h v incl 32 (by decide)) rfl
  have pc13 : s13.rip = e.base + 13#64 := by rw [ip13,pc8,BitVec.add_assoc] <;> rfl
  have sp13 : s13.regs.get .rsp = frame e := by rw [reg13,sp8]
  have save13 : Saved e s13 := by intro g hg;rw [reg13];exact save8 g hg
  rw [ad8,reg8,reg4 _ (by decide),arg1] at mem13
  have out13 : Outside e s13.mem := by rw [mem13];exact store h v out8 32 (by decide) _

  have ad13 : s13.regs.get .rsp + 16#64 = rsp e - addr 24 := by
    rw [sp13];unfold frame addr;bv_omega
  obtain ⟨s18,eq13⟩ : ∃ y, y = X86.step i13 s13 := ⟨_,rfl⟩
  have fact13 := step_mov_store_rsp_disp s13 16#64 .rdx 5 live13
  try dsimp only at fact13
  have tmp13 := eq13.symm
  dsimp only [i13] at tmp13
  erw [tmp13] at fact13
  obtain ⟨live18,mem18,ip18,dir18,reg18⟩ := fact13
  have df18 := dir18.trans df13
  have c13 := single (viewer:=viewer) (off:=13) (i:=i13) h v (cleanStack v out13) pc13 rfl
    (by change 13+5 ≤ 76;decide) live13 eq13 (depthLocal h sp13) [] [] [] rfl (by
      rw [visibleOne (b:=s13.regs.get .rsp + 16#64) (by simp [i13,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad13]
      exact masked h v incl 24 (by decide)) rfl
  have pc18 : s18.rip = e.base + 18#64 := by rw [ip18,pc13,BitVec.add_assoc] <;> rfl
  have sp18 : s18.regs.get .rsp = frame e := by rw [reg18,sp13]
  have save18 : Saved e s18 := by intro g hg;rw [reg18];exact save13 g hg
  rw [ad13,reg13,reg8,reg4 _ (by decide),arg2] at mem18
  have out18 : Outside e s18.mem := by rw [mem18];exact store h v out13 24 (by decide) _

  have ad18 : s18.regs.get .rsp + 24#64 = rsp e - addr 16 := by
    rw [sp18];unfold frame addr;bv_omega
  obtain ⟨s23,eq18⟩ : ∃ y, y = X86.step i18 s18 := ⟨_,rfl⟩
  have fact18 := step_mov_store_rsp_disp s18 24#64 .rcx 5 live18
  try dsimp only at fact18
  have tmp18 := eq18.symm
  dsimp only [i18] at tmp18
  erw [tmp18] at fact18
  obtain ⟨live23,mem23,ip23,dir23,reg23⟩ := fact18
  have df23 := dir23.trans df18
  have c18 := single (viewer:=viewer) (off:=18) (i:=i18) h v (cleanStack v out18) pc18 rfl
    (by change 18+5 ≤ 76;decide) live18 eq18 (depthLocal h sp18) [] [] [] rfl (by
      rw [visibleOne (b:=s18.regs.get .rsp + 24#64) (by simp [i18,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad18]
      exact masked h v incl 16 (by decide)) rfl
  have pc23 : s23.rip = e.base + 23#64 := by rw [ip23,pc18,BitVec.add_assoc] <;> rfl
  have sp23 : s23.regs.get .rsp = frame e := by rw [reg23,sp18]
  have save23 : Saved e s23 := by intro g hg;rw [reg23];exact save18 g hg
  rw [ad18,reg18,reg13,reg8,reg4 _ (by decide),arg3] at mem23
  have out23 : Outside e s23.mem := by rw [mem23];exact store h v out18 16 (by decide) _

  obtain ⟨s27,eq23⟩ : ∃ y, y = X86.step i23 s23 := ⟨_,rfl⟩
  have fact23 := step_key23 s23 live23
  try dsimp only at fact23
  have tmp23 := eq23.symm
  dsimp only [i23] at tmp23
  erw [tmp23] at fact23
  obtain ⟨live27,mem27,ip27,dir27,val27,reg27⟩ := fact23
  have df27 := dir27.trans df23
  have c23 := single (viewer:=viewer) (off:=23) (i:=i23) h v (cleanStack v out23) pc23 rfl
    (by change 23+4 ≤ 76;decide) live23 eq23 (depthLocal h sp23) [] [] [] rfl rfl rfl
  have pc27 : s27.rip = e.base + 27#64 := by rw [ip27,pc23,BitVec.add_assoc] <;> rfl
  have sp27 : s27.regs.get .rsp = frame e := by rw [reg27 _ (by decide),sp23]
  have save27 := keep (r:=.rdx) (by simp [sysvCalleeSaved]) save23 reg27
  have out27 : Outside e s27.mem := by rw [mem27];exact out23
  have set27 : s27.regs.get .rdx = addr (a.block+72) := by rw [val27,reg23,reg18,reg13,reg8,reg4 _ (by decide),arg2];exact (BitVec.ofNat_add ..).symm

  have ret : s27.rip + 5#64 = e.base + 32#64 := by rw [pc27,BitVec.add_assoc];rfl
  have target : s27.rip + 5#64 + disp e l = l.target := by rw [ret];exact targetEq e l
  have ad27 : s27.regs.get .rsp - 8#64 = callAddr e := by rw [sp27,fsub]
  obtain ⟨s32,eq27⟩ : ∃ y, y = X86.step (i27 (disp e l)) s27 := ⟨_,rfl⟩
  have fact27 := step_call_rel s27 (disp e l) live27 (by rw [target];exact h.canon)
  try dsimp only at fact27
  have tmp27 := eq27.symm
  dsimp only [i27] at tmp27
  erw [tmp27] at fact27
  obtain ⟨live32,mem32,ip32,dir32,val32,reg32⟩ := fact27
  have df32 := dir32.trans df27
  have c27 := single (viewer:=viewer) (off:=27) (i:=(i27 (disp e l))) h v (cleanStack v out27) pc27 rfl
    (by change 27+5 ≤ 76;decide) live27 eq27 (depthLocal h sp27) [] [] [firstName] rfl (by rw [visibleOne (b:=s27.regs.get .rsp - 8#64) (by rfl),ad27];exact masked h v incl 48 (by decide)) (by change [e.calleeName (s27.rip + 5#64 + disp e l)] = _;rw [target,h.name,firstName])
  have save32 := keep (r:=.rsp) (by simp [sysvCalleeSaved]) save27 reg32
  rw [ad27,ret,callAddr] at mem32
  have out32 : Outside e s32.mem := by rw [mem32];exact store h v out27 48 (by decide) _

  refine ⟨s32,⟨live32,ip32.trans target,val32.trans ad27,df32,?_,?_,?_,?_,?_,fun q ns _ => out32 q ns⟩,save32,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · rw [reg32 _ (by decide),reg27 _ (by decide),reg23,reg18,reg13,reg8,reg4 _ (by decide),arg0]
  · rw [reg32 _ (by decide),reg27 _ (by decide),reg23,reg18,reg13,reg8,reg4 _ (by decide),arg1]
  · rw [reg32 _ (by decide),set27]
  · rw [reg32 _ (by decide),reg27 _ (by decide),reg23,reg18,reg13,reg8,reg4 _ (by decide),arg3]
  · unfold callAddr;rw [mem32,readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · rw [mem32,
        other h v _ 48 40 (by decide) (by decide) (by decide),
        mem27,
        mem23,
        other h v _ 16 40 (by decide) (by decide) (by decide),
        mem18,
        other h v _ 24 40 (by decide) (by decide) (by decide),
        mem13,
        other h v _ 32 40 (by decide) (by decide) (by decide),
        mem8,
        readSize_q_writeN_self _ _ _ (slotFits h v 40 (by decide))] <;> rfl
  · rw [mem32,
        other h v _ 48 32 (by decide) (by decide) (by decide),
        mem27,
        mem23,
        other h v _ 16 32 (by decide) (by decide) (by decide),
        mem18,
        other h v _ 24 32 (by decide) (by decide) (by decide),
        mem13,
        readSize_q_writeN_self _ _ _ (slotFits h v 32 (by decide))] <;> rfl
  · rw [mem32,
        other h v _ 48 24 (by decide) (by decide) (by decide),
        mem27,
        mem23,
        other h v _ 16 24 (by decide) (by decide) (by decide),
        mem18,
        readSize_q_writeN_self _ _ _ (slotFits h v 24 (by decide))] <;> rfl
  · rw [mem32,
        other h v _ 48 16 (by decide) (by decide) (by decide),
        mem27,
        mem23,
        readSize_q_writeN_self _ _ _ (slotFits h v 16 (by decide))] <;> rfl
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem32,
      other h v _ 48 0 (by decide) (by decide) (by decide),
      mem27,
      mem23,
      other h v _ 16 0 (by decide) (by decide) (by decide),
      mem18,
      other h v _ 24 0 (by decide) (by decide) (by decide),
      mem13,
      other h v _ 32 0 (by decide) (by decide) (by decide),
      mem8,
      other h v _ 40 0 (by decide) (by decide) (by decide),
      mem4] <;> rfl
  · have all := c0.join (c4.join (c8.join (c13.join (c18.join (c23.join (c27))))))
    simp only [List.nil_append,List.append_nil] at all
    exact all

end Lantern.Proofs.X86_64.NodeEntryServing
