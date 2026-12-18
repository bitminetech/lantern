import LanternProofs.X86_64.EarlierConsolidation.Branch

namespace Lantern.Proofs.X86_64.EarlierConsolidation

open X86
open Lantern.Proofs.X86_64.BalanceChurn (step_mov_load_rsp u64At_eq_of_agree u64At_eq_readSize_q_toNat)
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

theorem configFit (ent : Entry m a) (off : Nat) (ok : off = capOffset .balance) :
    Fits (a.config + off) 8 := by
  have cfg : a.config + 1928 ≤ 2^64 := ent.cfg
  have ub : capOffset .balance ≤ 1384 := by decide
  unfold Fits
  omega


theorem readConfig (v : Valid e m a) (ent : Entry m a) (r : Resume e m a t)
    (off : Nat) (ok : off = capOffset .balance) :
    (t.mem.readSize .q (addr (a.config + off))).toNat = u64At m (a.config + off) := by
  have fit := configFit ent off ok
  rw [u64At_eq_readSize_q_toNat _ _ fit]
  apply u64At_eq_of_agree
  intro i hi
  have rd : readable m a (addr (a.config + off + i)) := by
    have wh := within_of_add fit hi
    rw [← BitVec.ofNat_add] at wh
    subst off; exact .inr wh
  rw [r.outside _ (fun hp => (v.stackApart _ hp).2.1 rd),v.memory]

def loadTrace (e : Contract.Env) : Trace :=
  [(e.base + 28#64, i28),
    (e.base + 32#64, i32)]

theorem load (h : Layout e a l) (v : Valid e m a)
    (inc : ∀ p, stack e p → stack viewer p) (r : Resume e m a t)
    (ok : good m a) (s28 : Cpu) (start : Ready e s28 28) (mem : s28.mem = t.mem) :
    ∃ u, Chunk e viewer s28 u (loadTrace e) [] [] [] ∧ Ready e u 37 ∧ u.mem = t.mem ∧
      u.regs.get .rsi = addr a.config ∧
      (u.regs.get .rax).toNat = Lantern.Reference.BalanceChurn.rounded .balance m a := by
  have live28 := start.live
  have sp28 := start.sp
  have pc28 := start.ip
  have cl28 := start.clean
  have save28 := start.saved
  obtain ⟨s32,eq28⟩ : ∃ t, t = X86.step i28 s28 := ⟨_,rfl⟩
  have facts28 := step_mov_load_rsp s28 .rsi 0#64 4 live28
  try dsimp only at facts28
  have st28 := eq28.symm
  dsimp only [i28] at st28
  erw [st28] at facts28
  obtain ⟨live32,mem32,ip32,df32,val32,reg32⟩ := facts28
  have pc32 : s32.rip = e.base + 32#64 := by rw [ip32,pc28,BitVec.add_assoc] <;> rfl
  have sp32 : s32.regs.get .rsp = rsp e - 40#64 := by rw [reg32 _ (by decide),sp28]
  have cl32 : Clean e s32.mem := mem32.symm ▸ cl28
  have save32 := keep (r := .rsi) (by simp [sysvCalleeSaved]) save28 reg32
  have addr28 : s28.regs.get .rsp + 0#64 = rsp e - 40#64 := by rw [sp28]; bv_omega
  rw [addr28] at val32
  have c28 := single (viewer:=viewer) (off := 28) (i := i28) h v cl28 pc28 rfl (by change 28 + 4 ≤ 69; decide)
    live28 eq28 (depth40 sp28) [] [] [] (by
      rw [visibleOne (b := s28.regs.get .rsp + 0#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr28]; exact masked h v inc 40 (by decide)) rfl rfl
  obtain ⟨s37,eq32⟩ : ∃ t, t = X86.step i32 s32 := ⟨_,rfl⟩
  have facts32 := step_mov_load_rsp s32 .rax 16#64 5 live32
  try dsimp only at facts32
  have st32 := eq32.symm
  dsimp only [i32] at st32
  erw [st32] at facts32
  obtain ⟨live37,mem37,ip37,df37,val37,reg37⟩ := facts32
  have pc37 : s37.rip = e.base + 37#64 := by rw [ip37,pc32,BitVec.add_assoc] <;> rfl
  have sp37 : s37.regs.get .rsp = rsp e - 40#64 := by rw [reg37 _ (by decide),sp32]
  have cl37 : Clean e s37.mem := mem37.symm ▸ cl32
  have save37 := keep (r := .rax) (by simp [sysvCalleeSaved]) save32 reg37
  have addr32 : s32.regs.get .rsp + 16#64 = rsp e - 24#64 := by rw [sp32]; bv_omega
  rw [addr32] at val37
  have c32 := single (viewer:=viewer) (off := 32) (i := i32) h v cl32 pc32 rfl (by change 32 + 5 ≤ 69; decide)
    live32 eq32 (depth40 sp32) [] [] [] (by
      rw [visibleOne (b := s32.regs.get .rsp + 16#64)
        (by simp [accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset])]
      rw [addr32]; exact masked h v inc 24 (by decide)) rfl rfl
  have same : s37.mem = s28.mem := by rw [mem37,mem32]
  have finish : Ready e s37 37 :=
    ⟨live37,pc37,sp37,by rw [df37,df32,start.df],save37,cl37⟩

  refine ⟨s37,(c28.join c32),finish,same.trans mem,?_,?_⟩
  · rw [reg37 _ (by decide),val32,mem,r.cfg]
  · rw [val37,mem32,mem]
    have addrTmp : addr (tmp e) = rsp e - 24#64 := by
      simp only [addr,tmp,slot,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [← addrTmp,u64At_eq_readSize_q_toNat _ _ (slotFits h v 24 (by decide))]
    exact (r.result (r.status.trans ok)).2

end Lantern.Proofs.X86_64.EarlierConsolidation
