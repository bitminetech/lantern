import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.CapacityOps

import LanternProofs.X86_64.ActivationChurn.Witness

namespace Lantern.Proofs.X86_64.GetCommitteeCountPerSlot

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000


open lantern_get_seed (fnAccessList fnAccessOf span_iff)
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory} {s t b : Cpu} {i j p n : Nat}


attribute [local irreducible] count seed answer total stride payload
set_option maxHeartbeats 8000000

attribute [local irreducible] required

def capacityLog (e : Setup) (_a : Args) := [
    entry e 32 (i32 e.pr),
    entry e 39 i39,
    entry e 47 i47,
    entry e 51 i51,
    entry e 58 i58,
    entry e 61 i61,
    entry e 65 (i65 e.pr)]

theorem capacity (ha : Admitted e m a) (he : Entry m a)
    (h0 : Ready e 32 s) (base : Anchor e a s)
    (before : Before (stack e.env) m s.mem.read) (scratch : s.regs.get .r12 = addr a.scratch) :
    ∃ t, Ready e (if a.room < required m a then shortPC e else 71) t ∧
      Segment e s t (capacityLog e a) [rd (countAddr a) 8,rd a.scratch 8] ∧ t.mem = s.mem ∧ Anchor e a t := by

  obtain ⟨s1,h1,l1,m1,v1,r1⟩ := run32 ha h0 he before base.state
  obtain ⟨s2,h2,l2,v2,r2,m2⟩ := step39 ha h1
  obtain ⟨s3,h3,l3,v3,r3,m3⟩ := step47 ha h2
  obtain ⟨s4,h4,l4,v4,r4,m4⟩ := step51 ha h3
  obtain ⟨s5,h5,l5,v5,r5,m5⟩ := step58 ha h4
  have need : s5.regs.get .r10 = addr (required m a) := by
    rw [v5,r4 _ (by decide),v3,v2,v1,v4];exact needScale m a
  have loc : s5.regs.get .r12 = addr a.scratch := by rw [r5 .r12 (by decide),r4 .r12 (by decide),r3 .r12 (by decide),r2 .r12 (by decide),r1 .r12 (by decide),scratch]
  have same : s5.mem = s.mem := by rw [m5,m4,m3,m2,m1]
  generalize st : step i61 s5 = s6
  obtain ⟨pc,live,df,m6,flag,regs⟩ := exec61 h5.live st.symm
  have h6 := h5.change pc live df m6 (by rw [regs])
  have read := readWord (s := s5) (scratchInput he).fit
    ((scratchInput he).agree (space ha) (by rw [same];exact before))
  rw [loc,read,roomBound he,need,needBound he] at flag
  have l6 := single ha h5 i61 rfl (by cases e.pr <;> decide) ⟨rfl,rfl⟩ st.symm
    (xs := [rd a.scratch 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,
        Ea.addr,Ea.offset,rd,Size.bytes,loc])
  obtain ⟨t,ht,l7,mt,stay⟩ := jumpCond ha h6 .b (if e.pr = .mainnet then 424 else 421)
    (n := 6) (j := shortPC e) (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    (by unfold shortPC;cases e.pr <;> decide) (by unfold shortPC;cases e.pr <;> rfl) _ flag
  rw [show (⟨.jcc .b (if e.pr = .mainnet then 424 else 421),6⟩ : Instr) = i65 e.pr by cases e.pr <;> rfl] at l7
  have keep_sp : s5.regs.get .rsp = addr (frame e) := by rw [r5 .rsp (by decide),r4 .rsp (by decide),r3 .rsp (by decide),r2 .rsp (by decide),r1 .rsp (by decide),base.sp]
  have keep_state : s5.regs.get .rbx = addr a.state := by rw [r5 .rbx (by decide),r4 .rbx (by decide),r3 .rbx (by decide),r2 .rbx (by decide),r1 .rbx (by decide),base.state]
  have keep_ep : s5.regs.get .rbp = addr a.epoch := by rw [r5 .rbp (by decide),r4 .rbp (by decide),r3 .rbp (by decide),r2 .rbp (by decide),r1 .rbp (by decide),base.ep]
  have keep_cache : s5.regs.get .r15 = addr a.cache := by rw [r5 .r15 (by decide),r4 .r15 (by decide),r3 .r15 (by decide),r2 .r15 (by decide),r1 .r15 (by decide),base.cache]
  have keep_out : s5.regs.get .r13 = addr a.out := by rw [r5 .r13 (by decide),r4 .r13 (by decide),r3 .r13 (by decide),r2 .r13 (by decide),r1 .r13 (by decide),base.out]
  exact ⟨t,ht,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),mt.trans (m6.trans same),⟨by rw [stay,regs];exact keep_sp,
      by rw [stay,regs];exact keep_state,
      by rw [stay,regs];exact keep_ep,
      by rw [stay,regs];exact keep_cache,
      by rw [stay,regs];exact keep_out⟩⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
