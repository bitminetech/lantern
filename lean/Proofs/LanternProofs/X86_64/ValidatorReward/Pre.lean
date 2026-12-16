import LanternProofs.X86_64.ValidatorReward.Setup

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

theorem beginCall (h : Layout e a l) (v : Valid e m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have cl0 : Clean e s0.mem := fun _ _ => rfl
  have state : s0.regs.get .rdi = addr a.state := v.argValues 0 (by simp [argsList])
  have dim := dims l
  have ix : s0.regs.get .rsi = addr a.index := v.argValues 1 (by simp [argsList])
  have scr : s0.regs.get .rdx = addr a.scratch := v.argValues 2 (by simp [argsList])
  have dst : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step (i0 l.k) s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp l s0 live0
  try dsimp only at facts0
  have st0 := eq0.symm
  dsimp only [i0] at st0
  erw [st0] at facts0
  obtain ⟨live4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have c0 := single (viewer := viewer) (off := 0) (i := i0 l.k) h v cl0 pc0 rfl (by change 0 + 4 ≤ len l.k; cases l.k <;> decide)
    live0 eq0 (depth0 h sp0) [] [] [] rfl rfl rfl

  have sp4 : s4.regs.get .rsp = frame e l := val4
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
  have sp8 : s8.regs.get .rsp = frame e l := by rw [regs8,sp4]
  have addr4 : s4.regs.get .rsp + 0#64 = localAddr e l 0 := by
    rw [sp4];exact fadd e l 0 (by omega)
  rw [addr4,reg4 _ (by decide),state] at mem8
  have outside8 : Outside e s8.mem := by
    rw [mem8]
    exact store h v outside4 (own l-0) (by omega) _
  have cl8 := cleanStack v outside8
  have c4 := single (viewer:=viewer) (off:=4) (i:=i4) h v cl4 pc4 rfl
    (by change 4 + 4 ≤ len l.k;cases l.k <;> decide) live4 eq4 (depthLocal h sp4) [] [] [] rfl (by
      rw [visibleOne (b:=s4.regs.get .rsp + 0#64) (by simp [i4,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr4];exact masked h v incl (own l-0) (by omega)) rfl
  obtain ⟨s13,eq8⟩ : ∃ t, t = X86.step i8 s8 := ⟨_,rfl⟩
  have facts8 := step_mov_store_rsp_disp s8 8#64 .rsi 5 live8
  try dsimp only at facts8
  have st8 := eq8.symm
  dsimp only [i8] at st8
  erw [st8] at facts8
  obtain ⟨live13,mem13,ip13,df13,regs13⟩ := facts8
  have pc13 : s13.rip = e.base + 13#64 := by rw [ip13,pc8,BitVec.add_assoc] <;> rfl
  have sp13 : s13.regs.get .rsp = frame e l := by rw [regs13,sp8]
  have addr8 : s8.regs.get .rsp + 8#64 = localAddr e l 8 := by
    rw [sp8];exact fadd e l 8 (by omega)
  rw [addr8,regs8,reg4 _ (by decide),ix] at mem13
  have outside13 : Outside e s13.mem := by
    rw [mem13]
    exact store h v outside8 (own l-8) (by omega) _
  have cl13 := cleanStack v outside13
  have c8 := single (viewer:=viewer) (off:=8) (i:=i8) h v cl8 pc8 rfl
    (by change 8 + 5 ≤ len l.k;cases l.k <;> decide) live8 eq8 (depthLocal h sp8) [] [] [] rfl (by
      rw [visibleOne (b:=s8.regs.get .rsp + 8#64) (by simp [i8,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr8];exact masked h v incl (own l-8) (by omega)) rfl
  obtain ⟨s18,eq13⟩ : ∃ t, t = X86.step i13 s13 := ⟨_,rfl⟩
  have facts13 := step_mov_store_rsp_disp s13 16#64 .rcx 5 live13
  try dsimp only at facts13
  have st13 := eq13.symm
  dsimp only [i13] at st13
  erw [st13] at facts13
  obtain ⟨live18,mem18,ip18,df18,regs18⟩ := facts13
  have pc18 : s18.rip = e.base + 18#64 := by rw [ip18,pc13,BitVec.add_assoc] <;> rfl
  have sp18 : s18.regs.get .rsp = frame e l := by rw [regs18,sp13]
  have addr13 : s13.regs.get .rsp + 16#64 = localAddr e l 16 := by
    rw [sp13];exact fadd e l 16 (by omega)
  rw [addr13,regs13,regs8,reg4 _ (by decide),dst] at mem18
  have outside18 : Outside e s18.mem := by
    rw [mem18]
    exact store h v outside13 (own l-16) (by omega) _
  have cl18 := cleanStack v outside18
  have c13 := single (viewer:=viewer) (off:=13) (i:=i13) h v cl13 pc13 rfl
    (by change 13 + 5 ≤ len l.k;cases l.k <;> decide) live13 eq13 (depthLocal h sp13) [] [] [] rfl (by
      rw [visibleOne (b:=s13.regs.get .rsp + 16#64) (by simp [i13,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr13];exact masked h v incl (own l-16) (by omega)) rfl

  let s21 := X86.step i18 s18
  have eq18 : s21 = { s18 with regs := s18.regs.set .rsi (s18.regs.get .rdx),rip := s18.rip + addr 3 } :=
    BaseReward.c_step_mov_reg_reg_q s18 .rsi .rdx 3 live18
  have pc21 : s21.rip = e.base + 21#64 := by rw [eq18];change s18.rip + addr 3 = _;rw [pc18,BitVec.add_assoc];rfl
  have mem21 : s21.mem = s18.mem := by rw [eq18]
  have live21 : s21.ms = none := by rw [eq18];exact live18
  have val21 : s21.regs.get .rsi = s18.regs.get .rdx := by rw [eq18];rfl
  have reg21 : ∀ g, g ≠ .rsi → s21.regs.get g = s18.regs.get g := by
    intro g hg;rw [eq18];cases g <;> first | rfl | contradiction
  have sp21 : s21.regs.get .rsp = frame e l := (reg21 _ (by decide)).trans sp18
  have c18 := single (viewer:=viewer) (off:=18) (i:=i18) h v cl18 pc18 rfl
    (by cases l.k <;> decide) live18 (show s21 = _ from rfl) (depthLocal h sp18) [] [] [] rfl rfl rfl
  obtain ⟨s26,eq21⟩ : ∃ t, t = X86.step i21 s21 := ⟨_,rfl⟩
  have facts := step_lea_rdx_local s21 live21
  rw [← eq21] at facts
  obtain ⟨live26,mem26,ip26,df26,val26,reg26⟩ := facts
  have pc26 : s26.rip = e.base + 26#64 := by rw [ip26,pc21,BitVec.add_assoc];rfl
  have sp26 : s26.regs.get .rsp = frame e l := by rw [reg26 _ (by decide),sp21]
  have cl21 : Clean e s21.mem := mem21.symm ▸ cl18
  have cl26 : Clean e s26.mem := mem26.symm ▸ cl21
  have c21 := single (viewer:=viewer) (off:=21) (i:=i21) h v cl21 pc21 rfl
    (by cases l.k <;> decide) live21 eq21 (depthLocal h sp21) [] [] [] rfl rfl rfl
  have ret : s26.rip + 5#64 = e.base + 31#64 := by rw [pc26,BitVec.add_assoc];rfl
  have dest : s26.rip + 5#64 + disp e l = target l := by rw [ret];unfold disp;bv_omega
  have retSlot : s26.regs.get .rsp - 8#64 = callAddr e l := by rw [sp26,fsub]
  obtain ⟨s31,eq26⟩ : ∃ t, t = X86.step (i26 (disp e l)) s26 := ⟨_,rfl⟩
  have step := step_call_rel s26 (disp e l) live26 (by rw [dest];exact (called h).2)
  unfold i26 at eq26
  rw [← eq26] at step
  obtain ⟨live31,mem31,ip31,df31,val31,reg31⟩ := step
  have c26 := single (viewer:=viewer) (off:=26) (i:=i26 (disp e l)) h v cl26 pc26 rfl
    (by change 26+5 ≤ len l.k;cases l.k <;> decide)
    live26 eq26 (depthLocal h sp26) [] [] [firstName l] rfl (by
      rw [visibleOne (b:=s26.regs.get .rsp - 8#64) (by rfl),retSlot];exact masked h v incl (own l+8) (by omega)) (by
      change [e.calleeName (s26.rip + 5#64 + disp e l)] = _
      rw [dest,(called h).1])
  rw [retSlot,ret] at mem31
  unfold callAddr at mem31
  unfold localAddr at mem18 mem13 mem8
  have save18 : Saved e s18 := by intro g hg;rw [regs18,regs13,regs8];exact save4 g hg
  have save21 := keep (r:=.rsi) (by simp [sysvCalleeSaved]) save18 reg21
  have save26 := keep (r:=.rdx) (by simp [sysvCalleeSaved]) save21 reg26
  refine ⟨s31,((((((c0.join c4).join c8).join c13).join c18).join c21).join c26),
    live31,ip31.trans dest,?_,val31.trans retSlot,keep (r:=.rsp) (by simp [sysvCalleeSaved]) save26 reg31,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [df31,df26,eq18];change s18.flags.df = _;rw [df18,df13,df8,df4];exact v.direction
  · rw [reg31 _ (by decide),reg26 _ (by decide),reg21 _ (by decide),regs18,regs13,regs8,reg4 _ (by decide),state]
  · rw [reg31 _ (by decide),reg26 _ (by decide),val21,regs18,regs13,regs8,reg4 _ (by decide),scr]
  · rw [reg31 _ (by decide),val26,sp21]
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact fadd e l 24 (by omega)
  · rw [mem31,mem26,mem21];exact store h v outside18 (own l+8) (by omega) _
  · unfold localAddr
    rw [mem31,other h v _ (own l+8) (own l-16) (by omega) (by omega) (by omega),
      mem26,mem21,mem18,readSize_q_writeN_self _ _ _ (slotFits h v (own l-16) (by omega))] <;> rfl
  · unfold localAddr
    rw [mem31,other h v _ (own l+8) (own l-0) (by omega) (by omega) (by omega),
      mem26,mem21,mem18,other h v _ (own l-16) (own l-0) (by omega) (by omega) (by omega),
      mem13,other h v _ (own l-8) (own l-0) (by omega) (by omega) (by omega),
      mem8,readSize_q_writeN_self _ _ _ (slotFits h v (own l-0) (by omega))] <;> rfl
  · unfold localAddr
    rw [mem31,other h v _ (own l+8) (own l-8) (by omega) (by omega) (by omega),
      mem26,mem21,mem18,other h v _ (own l-16) (own l-8) (by omega) (by omega) (by omega),
      mem13,readSize_q_writeN_self _ _ _ (slotFits h v (own l-8) (by omega))] <;> rfl
  · unfold callAddr
    rw [mem31,readSize_q_writeN_self _ _ _ (slotFits h v (own l+8) (by omega))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem31,other h v _ (own l+8) 0 (by omega) (by omega) (by omega),
      mem26,mem21,mem18,other h v _ (own l-16) 0 (by omega) (by omega) (by omega),
      mem13,other h v _ (own l-8) 0 (by omega) (by omega) (by omega),
      mem8,other h v _ (own l-0) 0 (by omega) (by omega) (by omega),
      mem4,BitVec.sub_zero] <;> rfl

end Lantern.Proofs.X86_64.ValidatorReward
