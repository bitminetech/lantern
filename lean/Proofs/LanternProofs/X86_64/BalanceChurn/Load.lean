import LanternProofs.X86_64.BalanceChurn.Branch
import LanternProofs.X86_64.BalanceChurn.Arithmetic

namespace Lantern.Proofs.X86_64.BalanceChurn

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.BalanceChurn
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


variable {k : Kind} {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}

theorem configFit (ent : Entry k m a) (off : Nat) (ok : off = divisorOffset k ∨ off = 176) :
    Fits (a.config + off) 8 := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : divisorOffset k ≤ 1368 := by cases k <;> decide
  unfold Fits
  omega


theorem readConfig (v : Valid k e m a) (ent : Entry k m a) (r : Resume e m a t)
    (off : Nat) (ok : off = divisorOffset k ∨ off = 176) :
    (t.mem.readSize .q (addr (a.config + off))).toNat = u64At m (a.config + off) := by
  have fit := configFit ent off ok
  rw [u64At_eq_readSize_q_toNat _ _ fit]
  apply u64At_eq_of_agree
  intro i hi
  have rd : readable k m a (addr (a.config + off + i)) := by
    have wh := within_of_add fit hi
    rw [← BitVec.ofNat_add] at wh
    right
    rcases ok with rfl|rfl
    · exact .inl wh
    · exact .inr wh
  rw [r.outside _ (fun hp => (v.stackApart _ hp).2.1 rd),v.memory]

def loadTrace (e : Contract.Env) : Trace :=
  [(e.base + 31#64, i31),
    (e.base + 35#64, i35),
    (e.base + 40#64, i40)]

theorem load (h : Layout k e a l) (v : Valid k e m a)
    (incl : ∀ p, stack e p → stack viewer p) (r : Resume e m a t)
    (ok : good m a) (s31 : Cpu) (start : Ready e s31 31) (mem : s31.mem = t.mem) :
    ∃ u, Chunk e viewer s31 u (loadTrace e) [] [] [] ∧ Ready e u 42 ∧ u.mem = t.mem ∧
      u.regs.get .rsi = addr a.config ∧ u.regs.get .rdx = 0#64 ∧
      (u.regs.get .rax).toNat = Lantern.Reference.GetTotalActiveBalance.expectedTotalActiveBalance m a.toBalance := by
  have live31 := start.live
  have sp31 := start.sp
  have pc31 := start.ip
  have cl31 := start.clean
  have save31 := start.saved
  obtain ⟨s35,eq31⟩ : ∃ t, t = X86.step i31 s31 := ⟨_,rfl⟩
  have facts31 := step_mov_load_rsp s31 .rsi 0#64 4 live31
  try dsimp only at facts31
  have st31 := eq31.symm
  dsimp only [i31] at st31
  erw [st31] at facts31
  obtain ⟨live35,mem35,ip35,df35,val35,reg35⟩ := facts31
  have pc35 : s35.rip = e.base + 35#64 := by rw [ip35,pc31,BitVec.add_assoc] <;> rfl
  have sp35 : s35.regs.get .rsp = rsp e - 40#64 := by rw [reg35 _ (by decide),sp31]
  have cl35 : Clean e s35.mem := mem35.symm ▸ cl31
  have save35 := keep (r := .rsi) (by simp [sysvCalleeSaved]) save31 reg35
  have addr31 : s31.regs.get .rsp + 0#64 = rsp e - 40#64 := by rw [sp31]; bv_omega
  rw [addr31] at val35
  have c31 := single (viewer := viewer) (off := 31) (i := i31) h v cl31 pc31 rfl (by change 31 + 4 ≤ 94; decide)
    live31 eq31 (depth40 sp31) [] [] [] (by
      rw [visibleOne (b := s31.regs.get .rsp + 0#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr31]; exact masked h v incl 40 (by decide)) rfl rfl
  obtain ⟨s40,eq35⟩ : ∃ t, t = X86.step i35 s35 := ⟨_,rfl⟩
  have facts35 := step_mov_load_rsp s35 .rax 16#64 5 live35
  try dsimp only at facts35
  have st35 := eq35.symm
  dsimp only [i35] at st35
  erw [st35] at facts35
  obtain ⟨live40,mem40,ip40,df40,val40,reg40⟩ := facts35
  have pc40 : s40.rip = e.base + 40#64 := by rw [ip40,pc35,BitVec.add_assoc] <;> rfl
  have sp40 : s40.regs.get .rsp = rsp e - 40#64 := by rw [reg40 _ (by decide),sp35]
  have cl40 : Clean e s40.mem := mem40.symm ▸ cl35
  have save40 := keep (r := .rax) (by simp [sysvCalleeSaved]) save35 reg40
  have addr35 : s35.regs.get .rsp + 16#64 = rsp e - 24#64 := by rw [sp35]; bv_omega
  rw [addr35] at val40
  have c35 := single (viewer := viewer) (off := 35) (i := i35) h v cl35 pc35 rfl (by change 35 + 5 ≤ 94; decide)
    live35 eq35 (depth40 sp35) [] [] [] (by
      rw [visibleOne (b := s35.regs.get .rsp + 16#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr35]; exact masked h v incl 24 (by decide)) rfl rfl
  obtain ⟨s42,eq40⟩ : ∃ t, t = X86.step i40 s40 := ⟨_,rfl⟩
  have facts40 := c_step_xor_d_self s40 .rdx 2 live40
  try dsimp only at facts40
  have st40 := eq40.symm
  dsimp only [i40] at st40
  erw [st40] at facts40
  obtain ⟨live42,mem42,ip42,df42,val42,reg42⟩ := facts40
  have pc42 : s42.rip = e.base + 42#64 := by rw [ip42,pc40,BitVec.add_assoc] <;> rfl
  have sp42 : s42.regs.get .rsp = rsp e - 40#64 := by rw [reg42 _ (by decide),sp40]
  have cl42 : Clean e s42.mem := mem42.symm ▸ cl40
  have save42 := keep (r := .rdx) (by simp [sysvCalleeSaved]) save40 reg42
  have c40 := single (viewer := viewer) (off := 40) (i := i40) h v cl40 pc40 rfl (by change 40 + 2 ≤ 94; decide)
    live40 eq40 (depth40 sp40) [] [] [] rfl rfl rfl
  have same : s42.mem = s31.mem := by rw [mem42,mem40,mem35]
  have finish : Ready e s42 42 :=
    ⟨live42,pc42,sp42,by rw [df42,df40,df35,start.df],save42,cl42⟩

  refine ⟨s42,((c31.join c35).join c40),finish,same.trans mem,?_,val42,?_⟩
  · rw [reg42 _ (by decide),reg40 _ (by decide),val35,mem,r.cfg]
  · rw [reg42 _ (by decide),val40,mem35,mem]
    have addrTmp : addr (tmp e) = rsp e - 24#64 := by
      simp only [addr,tmp,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [← addrTmp,u64At_eq_readSize_q_toNat _ _ (slotFits h v 24 (by decide))]
    exact (r.result (r.status.trans ok)).2

end Lantern.Proofs.X86_64.BalanceChurn
