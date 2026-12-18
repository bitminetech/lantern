import LanternProofs.X86_64.EarlierConsolidation.Chunk

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (readSize_q_writeN_self step_call_rel step_mov_store_rsp_disp step_sub_rsp)
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.EarlierConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


theorem visibleOne {i : Instr} {w : Bool} {b : Val}
    (access : accessOf i s = [⟨w,b,8⟩]) :
    dataBytes e w [(s,i)] = visible e b := by
  simp only [dataBytes,accessList,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    access,List.filter_cons,beq_self_eq_true,↓reduceIte,List.filter_nil]
  rfl


def firstTrace (e : Contract.Env) (l : Site) : Trace :=
  [(e.base + 0#64, i0),
    (e.base + 4#64, i4),
    (e.base + 8#64, i8),
    (e.base + 13#64, i13),
    (e.base + 18#64, (i18 (disp e l)))]

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] [(Lantern.Reference.BalanceChurn.spec .balance).name]
  live : s.ms = none
  pc : s.rip = l.callee
  df : s.flags.df = false
  sp : s.regs.get .rsp = rsp e - 48#64
  saved : Saved e s
  state : s.regs.get .rdi = addr a.state
  config : s.regs.get .rsi = addr a.config
  scratch : s.regs.get .rdx = addr a.scratch
  dest : s.regs.get .rcx = addr (tmp e)
  outside : Outside e s.mem
  cfg : s.mem.readSize .q (rsp e - 40#64) = addr a.config
  out : s.mem.readSize .q (rsp e - 32#64) = addr a.out
  ret : s.mem.readSize .q (rsp e - 48#64) = e.base + 23#64
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

set_option maxHeartbeats 900000 in
theorem beginCall (h : Layout e a l) (v : Valid e m a)
    (inc : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have cl0 : Clean e s0.mem := fun _ _ => rfl
  have state : s0.regs.get .rdi = addr a.state := v.argValues 0 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  have cfg : s0.regs.get .rsi = addr a.config := v.argValues 1 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  have scr : s0.regs.get .rdx = addr a.scratch := v.argValues 2 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  have dst : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList,BalanceChurn.argsList,Lantern.Reference.BalanceChurn.argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step i0 s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  have st0 := eq0.symm
  dsimp only [i0] at st0
  erw [st0] at facts0
  obtain ⟨live4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have c0 := single (viewer:=viewer) (off := 0) (i := i0) h v cl0 pc0 rfl (by change 0 + 4 ≤ 69; decide)
    live0 eq0 (depth0 sp0) [] [] [] rfl rfl rfl

  have sp4 : s4.regs.get .rsp = rsp e - 40#64 := val4
  have outside4 : Outside e s4.mem := by rw [mem4]; exact fun _ _ => rfl
  have cl4 := cleanStack v outside4
  have save4 := keep (r := .rsp) (by simp [sysvCalleeSaved]) (show Saved e s0 from fun _ _ => rfl) reg4
  obtain ⟨s8,eq4⟩ : ∃ t, t = X86.step i4 s4 := ⟨_,rfl⟩
  have facts4 := step_mov_store_rsp_disp s4 0#64 .rsi 4 live4
  try dsimp only at facts4
  have st4 := eq4.symm
  dsimp only [i4] at st4
  erw [st4] at facts4
  obtain ⟨live8,mem8,ip8,df8,regs8⟩ := facts4
  have pc8 : s8.rip = e.base + 8#64 := by rw [ip8,pc4,BitVec.add_assoc] <;> rfl
  have sp8 : s8.regs.get .rsp = rsp e - 40#64 := by rw [regs8,sp4]
  have addr4 : s4.regs.get .rsp + 0#64 = rsp e - 40#64 := by rw [sp4]; bv_omega
  rw [addr4,reg4 _ (by decide),cfg] at mem8
  have outside8 : Outside e s8.mem := by
    rw [mem8]
    exact store h v outside4 40 (by decide) _
  have cl8 := cleanStack v outside8
  have c4 := single (viewer:=viewer) (off := 4) (i := i4) h v cl4 pc4 rfl (by change 4 + 4 ≤ 69; decide)
    live4 eq4 (depth40 sp4) [] [] [] rfl (by
      rw [visibleOne (b := s4.regs.get .rsp + 0#64) (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr4]; exact masked h v inc 40 (by decide)) rfl
  obtain ⟨s13,eq8⟩ : ∃ t, t = X86.step i8 s8 := ⟨_,rfl⟩
  have facts8 := step_mov_store_rsp_disp s8 8#64 .rcx 5 live8
  try dsimp only at facts8
  have st8 := eq8.symm
  dsimp only [i8] at st8
  erw [st8] at facts8
  obtain ⟨live13,mem13,ip13,df13,regs13⟩ := facts8
  have pc13 : s13.rip = e.base + 13#64 := by rw [ip13,pc8,BitVec.add_assoc] <;> rfl
  have sp13 : s13.regs.get .rsp = rsp e - 40#64 := by rw [regs13,sp8]
  have addr8 : s8.regs.get .rsp + 8#64 = rsp e - 32#64 := by rw [sp8]; bv_omega
  rw [addr8,regs8,reg4 _ (by decide),dst] at mem13
  have outside13 : Outside e s13.mem := by
    rw [mem13]
    exact store h v outside8 32 (by decide) _
  have cl13 := cleanStack v outside13
  have c8 := single (viewer:=viewer) (off := 8) (i := i8) h v cl8 pc8 rfl (by change 8 + 5 ≤ 69; decide)
    live8 eq8 (depth40 sp8) [] [] [] rfl (by
      rw [visibleOne (b := s8.regs.get .rsp + 8#64) (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr8]; exact masked h v inc 32 (by decide)) rfl

  obtain ⟨s18,eq13⟩ : ∃ t, t = X86.step i13 s13 := ⟨_,rfl⟩
  have facts13 := step_lea_rcx_rsp16 s13 live13
  try dsimp only at facts13
  have st13 := eq13.symm
  dsimp only [i13] at st13
  erw [st13] at facts13
  obtain ⟨live18,mem18,ip18,df18,val18,reg18⟩ := facts13
  have pc18 : s18.rip = e.base + 18#64 := by rw [ip18,pc13,BitVec.add_assoc] <;> rfl
  have c13 := single (viewer:=viewer) (off := 13) (i := i13) h v cl13 pc13 rfl (by change 13 + 5 ≤ 69; decide)
    live13 eq13 (depth40 sp13) [] [] [] rfl rfl rfl

  have sp18 : s18.regs.get .rsp = rsp e - 40#64 := by rw [reg18 _ (by decide),sp13]
  have cl18 : Clean e s18.mem := mem18.symm ▸ cl13
  have ret : s18.rip + 5#64 = e.base + 23#64 := by rw [pc18,BitVec.add_assoc]; rfl
  have target : s18.rip + 5#64 + disp e l = l.callee := by rw [ret]; unfold disp; bv_omega
  have callAddr : s18.regs.get .rsp - 8#64 = rsp e - 48#64 := by rw [sp18]; bv_omega
  obtain ⟨s23,eq18⟩ : ∃ t, t = X86.step (i18 (disp e l)) s18 := ⟨_,rfl⟩
  have facts18 := step_call_rel s18 (disp e l) live18 (by rw [target]; exact h.canon)
  try dsimp only at facts18
  have st18 := eq18.symm
  dsimp only [i18] at st18
  erw [st18] at facts18
  obtain ⟨live23,mem23,ip23,df23,val23,reg23⟩ := facts18
  have c18 := single (viewer:=viewer) (off := 18) (i := (i18 (disp e l))) h v cl18 pc18 rfl (by change 18 + 5 ≤ 69; decide)
    live18 eq18 (depth40 sp18) [] [] [(Lantern.Reference.BalanceChurn.spec .balance).name] rfl (by
      rw [visibleOne (b := s18.regs.get .rsp - 8#64) (by rfl)]
      rw [callAddr]; exact masked h v inc 48 (by decide)) (by
      change [e.calleeName (s18.rip + 5#64 + disp e l)] = _
      rw [target,h.name])

  rw [callAddr,ret] at mem23
  have save13 : Saved e s13 := by intro g hg; rw [regs13,regs8]; exact save4 g hg
  have save18 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save13 reg18
  refine ⟨s23,((((c0.join c4).join c8).join c13).join c18),live23,ip23.trans target,?_,val23.trans callAddr,
    keep (r := .rsp) (by simp [sysvCalleeSaved]) save18 reg23,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [df23,df18,df13,df8,df4]; exact v.direction
  · rw [reg23 _ (by decide),reg18 _ (by decide),regs13,regs8,reg4 _ (by decide),state]
  · rw [reg23 _ (by decide),reg18 _ (by decide),regs13,regs8,reg4 _ (by decide),cfg]
  · rw [reg23 _ (by decide),reg18 _ (by decide),regs13,regs8,reg4 _ (by decide),scr]
  · rw [reg23 _ (by decide),val18,sp13]
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  · rw [mem23,mem18]; exact store h v outside13 48 (by decide) _
  · rw [mem23,
      other h v _ 48 40 (by decide) (by decide) (by decide),mem18,mem13,
      other h v _ 32 40 (by decide) (by decide) (by decide),mem8,readSize_q_writeN_self _ _ _ (slotFits h v 40 (by decide))]
  · rw [mem23,
      other h v _ 48 32 (by decide) (by decide) (by decide),mem18,mem13,readSize_q_writeN_self _ _ _ (slotFits h v 32 (by decide))]
  · rw [mem23,readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem23,
      other h v _ 48 0 (by decide) (by decide) (by decide),mem18,mem13,
      other h v _ 32 0 (by decide) (by decide) (by decide),mem8,
      other h v _ 40 0 (by decide) (by decide) (by decide),mem4,BitVec.sub_zero] <;> rfl

end Lantern.Proofs.X86_64.EarlierConsolidation
