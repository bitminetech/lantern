import LanternProofs.X86_64.GloasConsolidation.Chunk

namespace Lantern.Proofs.X86_64.GloasConsolidation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GloasConsolidation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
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
    (e.base + 16#64, i16),
    (e.base + 21#64, (i21 (disp e l)))]

structure Pre (e viewer : Contract.Env) (a : Args) (l : Site) (s : Cpu) : Prop where
  chunk : Chunk e viewer e.cpu s (firstTrace e l) [] [] ["lantern_get_total_active_balance"]
  live : s.ms = none
  pc : s.rip = l.callee
  df : s.flags.df = false
  sp : s.regs.get .rsp = rsp e - 48#64
  saved : Saved e s
  state : s.regs.get .rdi = addr a.state
  scratch : s.regs.get .rsi = addr a.scratch
  dest : s.regs.get .rdx = addr (tmp e)
  outside : Outside e s.mem
  cfg : s.mem.readSize .q (rsp e - 40#64) = addr a.config
  out : s.mem.readSize .q (rsp e - 32#64) = addr a.out
  ret : s.mem.readSize .q (rsp e - 48#64) = e.base + 26#64
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)

set_option maxHeartbeats 900000 in
theorem beginCall (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) : ∃ s, Pre e viewer a l s := by
  let s0 := e.cpu
  have live0 := v.live
  have pc0 : s0.rip = e.base + 0#64 := by simpa [h.entry,s0] using v.pc
  have sp0 : s0.regs.get .rsp = rsp e := rfl
  have cl0 : Clean e s0.mem := fun _ _ => rfl
  have state : s0.regs.get .rdi = addr a.state := v.argValues 0 (by simp [argsList,BalanceChurn.argsList])
  have cfg : s0.regs.get .rsi = addr a.config := v.argValues 1 (by simp [argsList,BalanceChurn.argsList])
  have scr : s0.regs.get .rdx = addr a.scratch := v.argValues 2 (by simp [argsList,BalanceChurn.argsList])
  have dst : s0.regs.get .rcx = addr a.out := v.argValues 3 (by simp [argsList,BalanceChurn.argsList])
  obtain ⟨s4,eq0⟩ : ∃ t, t = X86.step i0 s0 := ⟨_,rfl⟩
  have facts0 := step_sub_rsp s0 live0
  try dsimp only at facts0
  have st0 := eq0.symm
  dsimp only [i0] at st0
  erw [st0] at facts0
  obtain ⟨live4,mem4,ip4,df4,val4,reg4⟩ := facts0
  have pc4 : s4.rip = e.base + 4#64 := by rw [ip4,pc0,BitVec.add_assoc] <;> rfl
  have c0 := single (viewer := viewer) (off := 0) (i := i0) h v cl0 pc0 rfl (by change 0 + 4 ≤ 80; decide)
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
  have c4 := single (viewer := viewer) (off := 4) (i := i4) h v cl4 pc4 rfl (by change 4 + 4 ≤ 80; decide)
    live4 eq4 (depth40 sp4) [] [] [] rfl (by
      rw [visibleOne (b := s4.regs.get .rsp + 0#64) (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr4]; exact masked h v incl 40 (by decide)) rfl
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
  have c8 := single (viewer := viewer) (off := 8) (i := i8) h v cl8 pc8 rfl (by change 8 + 5 ≤ 80; decide)
    live8 eq8 (depth40 sp8) [] [] [] rfl (by
      rw [visibleOne (b := s8.regs.get .rsp + 8#64) (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr8]; exact masked h v incl 32 (by decide)) rfl

  obtain ⟨s16,eq13⟩ : ∃ t, t = X86.step i13 s13 := ⟨_,rfl⟩
  have mov := eq13.trans (c_step_mov_reg_reg_q s13 .rsi .rdx 3 live13)
  have live16 : s16.ms = none := by rw [mov]; exact live13
  have mem16 : s16.mem = s13.mem := by rw [mov]
  have pc16 : s16.rip = e.base + 16#64 := by
    rw [mov]; change s13.rip + 3#64 = _; rw [pc13,BitVec.add_assoc]; rfl
  have df16 : s16.flags.df = s13.flags.df := by rw [mov]
  have val16 : s16.regs.get .rsi = addr a.scratch := by
    rw [mov]; dsimp only; rw [regs_set_same,regs13,regs8,reg4 _ (by decide),scr]
  have reg16 : ∀ g, g ≠ .rsi → s16.regs.get g = s13.regs.get g := by
    intro g ng; rw [mov]; exact regs_set_ne _ _ _ (Ne.symm ng) _
  have sp16 : s16.regs.get .rsp = rsp e - 40#64 := by rw [reg16 _ (by decide),sp13]
  have cl16 : Clean e s16.mem := mem16.symm ▸ cl13
  have c13 := single (viewer := viewer) (off := 13) (i := i13) h v cl13 pc13 rfl (by change 13 + 3 ≤ 80; decide)
    live13 eq13 (depth40 sp13) [] [] [] rfl rfl rfl
  obtain ⟨s21,eq16⟩ : ∃ t, t = X86.step i16 s16 := ⟨_,rfl⟩
  have facts16 := step_lea_rdx_rsp16 s16 live16
  try dsimp only at facts16
  have st16 := eq16.symm
  dsimp only [i16] at st16
  erw [st16] at facts16
  obtain ⟨live21,mem21,ip21,df21,val21,reg21⟩ := facts16
  have pc21 : s21.rip = e.base + 21#64 := by rw [ip21,pc16,BitVec.add_assoc] <;> rfl
  have c16 := single (viewer := viewer) (off := 16) (i := i16) h v cl16 pc16 rfl (by change 16 + 5 ≤ 80; decide)
    live16 eq16 (depth40 sp16) [] [] [] rfl rfl rfl

  have sp21 : s21.regs.get .rsp = rsp e - 40#64 := by rw [reg21 _ (by decide),sp16]
  have cl21 : Clean e s21.mem := mem21.symm ▸ cl16
  have ret : s21.rip + 5#64 = e.base + 26#64 := by rw [pc21,BitVec.add_assoc]; rfl
  have target : s21.rip + 5#64 + disp e l = l.callee := by rw [ret]; unfold disp; bv_omega
  have callAddr : s21.regs.get .rsp - 8#64 = rsp e - 48#64 := by rw [sp21]; bv_omega
  obtain ⟨s26,eq21⟩ : ∃ t, t = X86.step (i21 (disp e l)) s21 := ⟨_,rfl⟩
  have facts21 := step_call_rel s21 (disp e l) live21 (by rw [target]; exact h.canon)
  try dsimp only at facts21
  have st21 := eq21.symm
  dsimp only [i21] at st21
  erw [st21] at facts21
  obtain ⟨live26,mem26,ip26,df26,val26,reg26⟩ := facts21
  have c21 := single (viewer := viewer) (off := 21) (i := (i21 (disp e l))) h v cl21 pc21 rfl (by change 21 + 5 ≤ 80; decide)
    live21 eq21 (depth40 sp21) [] [] ["lantern_get_total_active_balance"] rfl (by
      rw [visibleOne (b := s21.regs.get .rsp - 8#64) (by rfl)]
      rw [callAddr]; exact masked h v incl 48 (by decide)) (by
      change [e.calleeName (s21.rip + 5#64 + disp e l)] = _
      rw [target,h.name])

  rw [callAddr,ret] at mem26
  have save13 : Saved e s13 := by intro g hg; rw [regs13,regs8]; exact save4 g hg
  have save21 := keep (r := .rdx) (by simp [sysvCalleeSaved]) (keep (r := .rsi) (by simp [sysvCalleeSaved]) save13 reg16) reg21
  refine ⟨s26,(((((c0.join c4).join c8).join c13).join c16).join c21),live26,ip26.trans target,?_,val26.trans callAddr,
    keep (r := .rsp) (by simp [sysvCalleeSaved]) save21 reg26,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [df26,df21,df16,df13,df8,df4]; exact v.direction
  · rw [reg26 _ (by decide),reg21 _ (by decide),reg16 _ (by decide),regs13,regs8,reg4 _ (by decide),state]
  · rw [reg26 _ (by decide),reg21 _ (by decide),val16]
  · rw [reg26 _ (by decide),val21,sp16]
    simp only [tmp,slot,addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  · rw [mem26,mem21,mem16]; exact store h v outside13 48 (by decide) _
  · rw [mem26,
      other h v _ 48 40 (by decide) (by decide) (by decide),mem21,mem16,mem13,
      other h v _ 32 40 (by decide) (by decide) (by decide),mem8,readSize_q_writeN_self _ _ _ (slotFits h v 40 (by decide))]
  · rw [mem26,
      other h v _ 48 32 (by decide) (by decide) (by decide),mem21,mem16,mem13,readSize_q_writeN_self _ _ _ (slotFits h v 32 (by decide))]
  · rw [mem26,readSize_q_writeN_self _ _ _ (slotFits h v 48 (by decide))]
  · rw [← BitVec.sub_zero (rsp e)]
    rw [mem26,
      other h v _ 48 0 (by decide) (by decide) (by decide),mem21,mem16,mem13,
      other h v _ 32 0 (by decide) (by decide) (by decide),mem8,
      other h v _ 40 0 (by decide) (by decide) (by decide),mem4,BitVec.sub_zero] <;> rfl

end Lantern.Proofs.X86_64.GloasConsolidation
