import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Enter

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

def beginLog (e : Setup) (a : Args) : Log :=
  saveLog e ++ [entry e 17 i17,
    entry e 20 i20,
    entry e 23 i23,
    entry e 26 i26,
    entry e 29 i29] ++ capacityLog e a

def beginAccess (e : Setup) (a : Args) :=
  saveAccess e ++ [rd (countAddr a) 8,rd a.scratch 8]

theorem beginCount (ha : Admitted e m a) (he : Entry m a) :
    ∃ t, Ready e (if a.room < required m a then shortPC e else 71) t ∧
      Segment e e.cpu t (beginLog e a) (beginAccess e a) ∧
      Before (stack e.env) m t.mem.read ∧ Secured e t ∧ Anchor e a t := by
  obtain ⟨s0,h0,l0,b0,sp0,keep⟩ := saveFrame ha
  obtain ⟨s1,h1,l1,v1,r1,m1⟩ := step17 ha h0
  obtain ⟨s2,h2,l2,v2,r2,m2⟩ := step20 ha h1
  obtain ⟨s3,h3,l3,v3,r3,m3⟩ := step23 ha h2
  obtain ⟨s4,h4,l4,v4,r4,m4⟩ := step26 ha h3
  obtain ⟨s5,h5,l5,v5,r5,m5⟩ := step29 ha h4
  have arg0 : e.cpu.regs.get .rdi = addr a.state :=
    ha.entry.argValues 0 (by change 0 < 5;decide)
  have arg1 : e.cpu.regs.get .rsi = addr a.epoch :=
    ha.entry.argValues 1 (by change 1 < 5;decide)
  have arg2 : e.cpu.regs.get .rdx = addr a.cache :=
    ha.entry.argValues 2 (by change 2 < 5;decide)
  have arg3 : e.cpu.regs.get .rcx = addr a.scratch :=
    ha.entry.argValues 3 (by change 3 < 5;decide)
  have arg4 : e.cpu.regs.get .r8 = addr a.out :=
    ha.entry.argValues 4 (by change 4 < 5;decide)
  have sp5 : s5.regs.get .rsp = addr (frame e) := by
    rw [r5 .rsp (by decide),r4 .rsp (by decide),r3 .rsp (by decide),r2 .rsp (by decide),r1 .rsp (by decide),sp0]
  have anchor : Anchor e a s5 := by
    refine ⟨sp5,?_,?_,?_,?_⟩
    · rw [r5 .rbx (by decide),r4 .rbx (by decide),r3 .rbx (by decide),r2 .rbx (by decide),v1,keep .rdi (by decide),arg0]
    · rw [r5 .rbp (by decide),r4 .rbp (by decide),r3 .rbp (by decide),v2,r1 .rsi (by decide),keep .rsi (by decide),arg1]
    · rw [r5 .r15 (by decide),r4 .r15 (by decide),v3,r2 .rdx (by decide),r1 .rdx (by decide),keep .rdx (by decide),arg2]
    · rw [v5,r4 .r8 (by decide),r3 .r8 (by decide),r2 .r8 (by decide),r1 .r8 (by decide),keep .r8 (by decide),arg4]
  have scratch : s5.regs.get .r12 = addr a.scratch := by
    rw [r5 .r12 (by decide),v4,r3 .rcx (by decide),r2 .rcx (by decide),r1 .rcx (by decide),keep .rcx (by decide),arg3]
  have mem : s5.mem = s0.mem := by rw [m5,m4,m3,m2,m1]
  have before : Before (stack e.env) m s5.mem.read := by rw [mem];exact b0.before
  obtain ⟨t,ht,l6,mt,at'⟩ := capacity ha he h5 anchor before scratch
  refine ⟨_,ht,(l0.join ((((l1.join l2).join l3).join l4).join l5)).join l6,?_,?_,at'⟩
  · rw [mt];exact before
  · unfold Secured;rw [mt,mem];exact fun j hj => b0.word j (Nat.zero_le _) hj

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
