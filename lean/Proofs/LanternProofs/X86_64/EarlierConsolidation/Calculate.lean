import LanternProofs.X86_64.EarlierConsolidation.Load

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (step_cmp_q_rax_rcx step_mov_load_rsi)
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


private theorem step_sub_reg_reg_q (s : Cpu) (r r' : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.bin .sub .q (.reg r) (.reg r'), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r - s.regs.get r' ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have h := step_sub_reg_reg .q r r' (s := s) (len := len) (by simp [Live, hlive])
  rw [h]
  refine ⟨hlive, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Flags.sub, Flags.fromResult]
  · simp [getReg_q, Value.writeView_q, Flags.subResult]
  · intro g hg; simp [regs_set_ne _ _ _ (Ne.symm hg)]

theorem selectMin (s : Cpu) (dst src : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get dst = (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst) ∧
    (∀ g, g ≠ dst → s'.regs.get g = s.regs.get g) := by
  have hstop : s.stopped = false := by simp [Cpu.stopped, hlive]
  have heq : X86.step ⟨.cmov .b .q dst (.reg src), len⟩ s =
      (s.setReg .q dst (if Cc.eval .b s.flags then s.regs.get src else s.regs.get dst)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
    simp [X86.step, hstop, Op.lockIllegal, Cpu.readOperand, getReg_q]
  rw [heq]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · rw [Cpu.setRip_regs, setReg_q_same]
  · intro g hg; rw [Cpu.setRip_regs, setReg_q_ne _ _ _ _ hg]


theorem chosen (a b : Val) (f : Flags) :
    (if Cc.eval .b (Flags.sub .q a b f) then a else b).toNat = min b.toNat a.toNat := by
  rw [Lantern.Proofs.X86_64.BalanceChurn.cc_b_sub_q]
  by_cases h : a.toNat < b.toNat
  · simp [h,Nat.min_eq_right (Nat.le_of_lt h)]
  · simp [h,Nat.min_eq_left (Nat.le_of_not_gt h)]

def calcTrace (e : Contract.Env) : Trace :=
  [(e.base + 37#64, i37),(e.base + 44#64, i44),(e.base + 47#64, i47),(e.base + 51#64, i51)]

def extraReads (e : Contract.Env) (a : Args) :=
  visible e (addr (a.config + capOffset .balance))

theorem compute (h : Layout e a l) (v : Valid e m a)
    (_inc : ∀ p, stack e p → stack viewer p) (ent : Entry m a) (r : Resume e m a t)
    (s37 : Cpu) (start : Ready e s37 37) (mem : s37.mem = t.mem)
    (cfg : s37.regs.get .rsi = addr a.config)
    (total : (s37.regs.get .rax).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a) :
    ∃ u, Chunk e viewer s37 u (calcTrace e) (extraReads viewer a) [] [] ∧ Ready e u 54 ∧
      u.mem = t.mem ∧ (u.regs.get .rax).toNat = difference m a := by
  have live37 := start.live
  have sp37 := start.sp
  have pc37 := start.ip
  have cl37 := start.clean
  have save37 := start.saved

  obtain ⟨s44,eq37⟩ : ∃ t, t = X86.step (i37) s37 := ⟨_,rfl⟩
  have facts37 := step_mov_load_rsi s37 (BitVec.ofNat 64 (capOffset .balance)) .rcx 7 live37
  try dsimp only at facts37
  have st37 := eq37.symm
  dsimp only [i37] at st37
  erw [st37] at facts37
  obtain ⟨live44,mem44,ip44,df44,val44,reg44⟩ := facts37
  have pc44 : s44.rip = e.base + 44#64 := by rw [ip44,pc37,BitVec.add_assoc] <;> rfl
  have sp44 : s44.regs.get .rsp = rsp e - 40#64 := by rw [reg44 _ (by decide),sp37]
  have cl44 : Clean e s44.mem := mem44.symm ▸ cl37
  have save44 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save37 reg44

  have ad37 : s37.regs.get .rsi + (BitVec.ofNat 64 (capOffset .balance)) = addr (a.config + capOffset .balance) := by
    rw [cfg]
    exact (BitVec.ofNat_add _ _).symm
  have c37 := single (viewer:=viewer) (off := 37) (i := (i37)) h v cl37 pc37 rfl (by change 37 + 7 ≤ 69; decide)
    live37 eq37 (depth40 sp37) (visible viewer (addr (a.config + capOffset .balance))) [] [] (by
      apply visibleOne
      rw [← ad37]
      simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]) rfl rfl
  obtain ⟨s47,eq44⟩ : ∃ t, t = X86.step i44 s44 := ⟨_,rfl⟩
  have facts44 := step_cmp_q_rax_rcx s44 live44
  try dsimp only at facts44
  have st44 := eq44.symm
  dsimp only [i44] at st44
  erw [st44] at facts44
  obtain ⟨live47,mem47,ip47,df47,flags47,regs47⟩ := facts44
  have pc47 : s47.rip = e.base + 47#64 := by rw [ip47,pc44,BitVec.add_assoc] <;> rfl
  have sp47 : s47.regs.get .rsp = rsp e - 40#64 := by rw [regs47,sp44]
  have cl47 : Clean e s47.mem := mem47.symm ▸ cl44
  have save47 : Saved e s47 := by intro g hg; rw [regs47]; exact save44 g hg
  have c44 := single (viewer:=viewer) (off := 44) (i := i44) h v cl44 pc44 rfl (by change 44 + 3 ≤ 69; decide)
    live44 eq44 (depth40 sp44) [] [] [] rfl rfl rfl
  obtain ⟨s51,eq47⟩ : ∃ t, t = X86.step i47 s47 := ⟨_,rfl⟩
  have facts47 := selectMin s47 .rcx .rax 4 live47
  try dsimp only at facts47
  have st47 := eq47.symm
  dsimp only [i47] at st47
  erw [st47] at facts47
  obtain ⟨live51,mem51,ip51,df51,val51,reg51⟩ := facts47
  have pc51 : s51.rip = e.base + 51#64 := by rw [ip51,pc47,BitVec.add_assoc] <;> rfl
  have sp51 : s51.regs.get .rsp = rsp e - 40#64 := by rw [reg51 _ (by decide),sp47]
  have cl51 : Clean e s51.mem := mem51.symm ▸ cl47
  have save51 := keep (r := .rcx) (by simp [sysvCalleeSaved]) save47 reg51
  have c47 := single (viewer:=viewer) (off := 47) (i := i47) h v cl47 pc47 rfl (by change 47 + 4 ≤ 69; decide)
    live47 eq47 (depth40 sp47) [] [] [] rfl rfl rfl
  have cappedValue : (s51.regs.get .rcx).toNat = capped m a := by
    rw [val51,flags47,regs47,chosen,val44,ad37,mem,readConfig v ent r _ rfl,
      reg44 _ (by decide),total]
    rfl
  have fullValue : (s51.regs.get .rax).toNat = full m a := by
    rw [reg51 _ (by decide),regs47,reg44 _ (by decide)]
    exact total
  obtain ⟨s54,eq51⟩ : ∃ t, t = X86.step i51 s51 := ⟨_,rfl⟩
  have facts51 := step_sub_reg_reg_q s51 .rax .rcx 3 live51
  try dsimp only at facts51
  have st51 := eq51.symm
  dsimp only [i51] at st51
  erw [st51] at facts51
  obtain ⟨live54,mem54,ip54,df54,val54,reg54⟩ := facts51
  have pc54 : s54.rip = e.base + 54#64 := by rw [ip54,pc51,BitVec.add_assoc] <;> rfl
  have sp54 : s54.regs.get .rsp = rsp e - 40#64 := by rw [reg54 _ (by decide),sp51]
  have cl54 : Clean e s54.mem := mem54.symm ▸ cl51
  have save54 := keep (r := .rax) (by simp [sysvCalleeSaved]) save51 reg54
  have c51 := single (viewer:=viewer) (off := 51) (i := i51) h v cl51 pc51 rfl (by change 51 + 3 ≤ 69; decide)
    live51 eq51 (depth40 sp51) [] [] [] rfl rfl rfl
  refine ⟨s54,?_,⟨live54,pc54,sp54,by rw [df54,df51,df47,df44,start.df],save54,cl54⟩,
    by rw [mem54,mem51,mem47,mem44,mem],?_⟩
  · simpa only [List.append_nil,List.cons_append,List.nil_append,calcTrace,extraReads] using
      ((c37.join c44).join c47).join c51
  have le := capped_le m a
  have lt : full m a < 2^64 := fullValue ▸ (s51.regs.get .rax).isLt
  rw [val54,BitVec.toNat_sub,cappedValue,fullValue]
  change _ = full m a - capped m a
  omega

end Lantern.Proofs.X86_64.EarlierConsolidation
