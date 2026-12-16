import LanternProofs.X86_64.DbFindRoot.Setup

namespace Lantern.Proofs.X86_64.DbFindRoot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.DbFindRoot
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

theorem beginCall (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have cl0 : Clean e s0.mem := fun _ _ => rfl
  have state : s0.regs.get .rdi = addr a.table := v.argValues 0 (by simp [argsList,DbFind.argsList])
  have ix : s0.regs.get .rsi = addr a.query := v.argValues 1 (by simp [argsList,DbFind.argsList])
  have scr : s0.regs.get .rdx = addr a.out := v.argValues 2 (by simp [argsList,DbFind.argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (i0) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  have st0 := eq0.symm
  dsimp only [i0] at st0
  erw [st0] at facts0
  obtain ⟨live4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have c0 := single (viewer := viewer) (off := 0) (i := i0) h v cl0 pc0 rfl (by change 0 + 4 ≤ 55; decide)
    live0 eq0 (depth0 h sp0) [] [] [] rfl rfl rfl

  have sp4 : s4.regs.get .rsp = frame e := val4
  have outside4 : Outside e s4.mem := by rw [mem4]; exact fun _ _ => rfl
  have cl4 := cleanStack v outside4
  have save4 := keep (r := .rsp) (by simp [sysvCalleeSaved]) (show Saved e s0 from fun _ _ => rfl) reg4
  obtain ⟨s8,eq4⟩ : ∃ t, t = X86.step i4 s4 := ⟨_,rfl⟩
  have facts4 := step_mov_store_rsp_disp s4 0#64 .rdi 4 live4
  try dsimp only at facts4
  have st4 := eq4.symm
  dsimp only [i4] at st4
  erw [st4] at facts4
  obtain ⟨live8,mem8,ip8,df8,regs8⟩ := facts4
  have pc8 : s8.rip = e.base + 8#64 := by rw [ip8,pc4,BitVec.add_assoc] <;> rfl
  have sp8 : s8.regs.get .rsp = frame e := by rw [regs8,sp4]
  have addr4 : s4.regs.get .rsp + 0#64 = rsp e - BitVec.ofNat 64 24 := by rw [sp4,BitVec.add_zero];rfl
  rw [addr4,reg4 _ (by decide),state] at mem8
  have outside8 : Outside e s8.mem := by
    rw [mem8]
    exact store h v outside4 (24-0) (by omega) _
  have cl8 := cleanStack v outside8
  have c4 := single (viewer:=viewer) (off:=4) (i:=i4) h v cl4 pc4 rfl
    (by change 4 + 4 ≤ 55;decide) live4 eq4 (depthLocal h sp4) [] [] [] rfl (by
      rw [visibleOne (b:=s4.regs.get .rsp + 0#64) (by simp [i4,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr4];exact masked h v incl (24-0) (by omega)) rfl
  obtain ⟨s13,eq8⟩ : ∃ t, t = X86.step i8 s8 := ⟨_,rfl⟩
  have facts := step_mov_store_rsp_disp s8 8#64 .rdx 5 live8
  erw [← eq8] at facts
  obtain ⟨live13,mem13,ip13,df13,reg13⟩ := facts
  have pc13 : s13.rip = e.base + 13#64 := by rw [ip13,pc8,BitVec.add_assoc];rfl
  have sp13 : s13.regs.get .rsp = frame e := by rw [reg13,sp8]
  have addr8 : s8.regs.get .rsp + 8#64 = rsp e - addr 16 := by rw [sp8];unfold frame addr;bv_omega
  rw [addr8,regs8,reg4 _ (by decide),scr] at mem13
  have outside13 : Outside e s13.mem := by rw [mem13];exact store h v outside8 16 (by omega) _
  have cl13 := cleanStack v outside13
  have c8 := single (viewer:=viewer) (off:=8) (i:=i8) h v cl8 pc8 rfl
    (by decide) live8 eq8 (depthLocal h sp8) [] [] [] rfl (by
      rw [visibleOne (b:=s8.regs.get .rsp + 8#64) (by simp [i8,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr8];exact masked h v incl 16 (by omega)) rfl
  have ret : s13.rip + 5#64 = e.base + 18#64 := by rw [pc13,BitVec.add_assoc];rfl
  have dest : s13.rip + 5#64 + disp e l = l.target := by rw [ret];unfold disp;bv_omega
  have retSlot : s13.regs.get .rsp - 8#64 = callAddr e := by rw [sp13,fsub]
  obtain ⟨s18,eq13⟩ : ∃ t, t = X86.step (i13 (disp e l)) s13 := ⟨_,rfl⟩
  have step := step_call_rel s13 (disp e l) live13 (by rw [dest];exact h.canon)
  unfold i13 at eq13
  rw [← eq13] at step
  obtain ⟨live18,mem18,ip18,df18,val18,reg18⟩ := step
  have c13 := single (viewer:=viewer) (off:=13) (i:=i13 (disp e l)) h v cl13 pc13 rfl
    (by change 13+5 ≤ 55;decide)
    live13 eq13 (depthLocal h sp13) [] [] [firstName] rfl (by
      rw [visibleOne (b:=s13.regs.get .rsp - 8#64) (by rfl),retSlot];exact masked h v incl (24+8) (by omega)) (by
      change [e.calleeName (s13.rip + 5#64 + disp e l)] = _
      rw [dest,h.name,firstName])
  rw [retSlot,ret] at mem18
  unfold callAddr at mem18

  have save8 : Saved e s8 := by intro g hg;rw [regs8];exact save4 g hg
  have save13 : Saved e s13 := by intro g hg;rw [reg13];exact save8 g hg
  refine ⟨s18,(((c0.join c4).join c8).join c13),
    live18,ip18.trans dest,?_,val18.trans retSlot,keep (r:=.rsp) (by simp [sysvCalleeSaved]) save13 reg18,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [df18,df13,df8,df4];exact v.direction
  · rw [reg18 _ (by decide),reg13,regs8,reg4 _ (by decide),state]
  · rw [reg18 _ (by decide),reg13,regs8,reg4 _ (by decide),ix]
  · rw [reg18 _ (by decide),reg13,regs8,reg4 _ (by decide),scr]

  · rw [mem18];exact store h v outside13 32 (by omega) _
  · unfold frame
    rw [mem18,other h v _ 32 24 (by omega) (by omega) (by omega),
      mem13,other h v _ 16 24 (by omega) (by omega) (by omega),
      mem8,readSize_q_writeN_self _ _ _ (slotFits h v 24 (by omega))] <;> rfl
  · rw [mem18,other h v _ 32 16 (by omega) (by omega) (by omega),
      mem13,readSize_q_writeN_self _ _ _ (slotFits h v 16 (by omega))] <;> rfl
  · unfold callAddr
    rw [mem18,readSize_q_writeN_self _ _ _ (slotFits h v (24+8) (by omega))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem18,other h v _ (24+8) 0 (by omega) (by omega) (by omega),
      mem13,other h v _ 16 0 (by omega) (by omega) (by omega),
      mem8,other h v _ (24-0) 0 (by omega) (by omega) (by omega),
      mem4,BitVec.sub_zero] <;> rfl

end Lantern.Proofs.X86_64.DbFindRoot
