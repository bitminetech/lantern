import LanternProofs.X86_64.ConsolidationUpdate.Resume
import LanternProofs.X86_64.ConsolidationUpdate.Scalar1

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


def codeAt (m : Memory) (a : Args) := BalanceCall.status m a.toBalance
def gateLog (e : Env) (m : Memory) (a : Args) :=
  [entry e 39 i39, entry e 43 i43] ++ if codeAt m a = Status.BUFFER_TOO_SMALL then [] else
    [entry e 49 i49, entry e 54 i54, entry e 57 i57]
def gateData (e : Env) (m : Memory) (a : Args) :=
  if codeAt m a = Status.BUFFER_TOO_SMALL then [] else [rd (low e+32) 8]

structure Base (e : Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat) : Prop where
  ready : Ready e a s i
  original : Original e m s.mem.read
  verdict : s.regs.get .r9 = addr a.verdict

def Gate (e : Env) (m : Memory) (a : Args) (t : Cpu) :=
  if codeAt m a = Status.BUFFER_TOO_SMALL then
    Ready e a t 205 ∧ Original e m t.mem.read ∧ (t.regs.get .rax).toNat = Status.BUFFER_TOO_SMALL
  else if codeAt m a = Status.OK then
    Base e m a t 63 ∧ Saved e t.mem.read ∧ HoldsU64 t.mem.read (tmp e) (rate .consolidation m a)
  else Base e m a t 196

theorem readWord (fit : Fits p 8) {v : Nat} (val : u64At s.mem.read p = v) :
    s.mem.readSize .q (addr p) = addr v := by
  rw [readSize_q_eq_ofNat_u64At _ _ p (fun _ => rfl) fit,val]

theorem gate (ha : admitted e m a) (h : Resume e m a s) :
    ∃ t, Segment e s t (gateLog e m a) (gateData e m a) ∧ Gate e m a t := by
  let s39 := s
  have h39 : Ready e a s39 39 := h.ready
  generalize st39 : step i39 s39 = s43
  obtain ⟨pc39,l39,df39,m39,zf39,r39⟩ := exec39 h39.live st39.symm
  have p39 := single ha h39 i39 rfl (by decide) (by decide) st39.symm (xs:=[]) rfl
  have h43 : Ready e a s43 43 := h39.store pc39 l39 df39 r39 (by unfold Frame;rw [m39];exact h39.frame) rfl

  have test : Cc.eval .e s43.flags = true ↔ codeAt m a = Status.BUFFER_TOO_SMALL := by
    change s43.flags.zf = true ↔ _
    rw [zf39,beq_iff_eq,show codeAt m a = _ from h.status.symm]
    change s.regs.get .rax - 1#64 = 0#64 ↔ (s.regs.get .rax).toNat = 1
    bv_omega
  obtain ⟨s49,h49,p43,m43,r43⟩ := branch43 ha h43 _ test
  have baseMem : s49.mem = s.mem := m43.trans m39
  have st : (s49.regs.get .rax).toNat = codeAt m a := by rw [r43,r39];exact h.status
  unfold gateLog Gate gateData
  by_cases small : codeAt m a = Status.BUFFER_TOO_SMALL
  · rw [ite_eq_left small] at h49
    simp only [ite_eq_left small,List.append_nil]
    exact ⟨s49,p39.join p43,h49,baseMem.symm ▸ h.original,st.trans small⟩
  rw [ite_eq_right small] at h49
  simp only [ite_eq_right small]
  generalize st49 : step i49 s49 = s54
  obtain ⟨pc49,l49,df49,m49,x49,r49⟩ := exec49 h49.live st49.symm
  have loc49 : s49.regs.get .rsp + 24 = addr (low e+32) := by rw [h49.slot];simp [sp,addr,BitVec.ofNat_add,BitVec.add_assoc]
  rw [loc49] at x49
  have p49 := single ha h49 i49 rfl (by decide) (by decide) st49.symm (xs:=[rd (low e+32) 8]) (by simp [accessOf,dataAccesses,operandAccess,i49,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc49)
  have h54 : Ready e a s54 54 := h49.move pc49 l49 df49 m49 .r9 (by simp [sysvCalleeSaved]) r49 (by rw [r49 _ (by decide)];exact h49.slot)
  generalize st54 : step i54 s54 = s57
  obtain ⟨pc54,l54,df54,m54,zf54,r54⟩ := exec54 h54.live st54.symm
  have p54 := single ha h54 i54 rfl (by decide) (by decide) st54.symm (xs:=[]) rfl
  have h57 : Ready e a s57 57 := h54.store pc54 l54 df54 r54 (by unfold Frame;rw [m54];exact h54.frame) rfl

  obtain ⟨t,ht,pt,mt,rt⟩ := branch57 ha h57 (codeAt m a ≠ Status.OK) (by
    change (!s57.flags.zf) = true ↔ _
    rw [zf54,r49 _ (by decide),Bool.not_eq_true',beq_eq_false_iff_ne,← st]
    exact not_congr ⟨fun eq => congrArg BitVec.toNat eq,fun eq => BitVec.eq_of_toNat_eq eq⟩)
  have mem := mt.trans (m54.trans (m49.trans baseMem))
  have verdict : t.regs.get .r9 = addr a.verdict := by
    rw [rt,r54,x49,baseMem,readWord (s:=s) (lowFit ha (i:=32) (by decide)) h.saved.2.2.2]
    rw [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ha.2.1.argValues 5 (by change 5 < 6;decide)
  have b : Base e m a t (if codeAt m a ≠ Status.OK then 196 else 63) :=
    ⟨ht,mem.symm ▸ h.original,verdict⟩
  refine ⟨t,(p39.join p43).join (p49.join (p54.join pt)),?_⟩
  split
  next ok =>
    rw [ite_eq_right (fun h => h ok)] at b
    exact ⟨b,mem.symm ▸ h.saved,mem.symm ▸ h.rateAt (h.status.trans ok)⟩
  next bad =>
    rw [ite_eq_left bad] at b
    exact b

end Lantern.Proofs.X86_64.ConsolidationUpdate
