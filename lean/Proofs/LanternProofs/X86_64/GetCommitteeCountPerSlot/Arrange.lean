import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Anchor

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

def setupSeedLog (e : Setup) :=
  [entry e 80 i80,
    entry e 83 i83,
    entry e 86 i86,
    entry e 91 i91,
    entry e 98 i98,
    entry e 101 i101]
def setupSeedAccess (e : Setup) :=
  [wr (area e+32) 4]

theorem setupSeed (ha : Admitted e m a)
    {s0 : Cpu} (h0 : Ready e 80 s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem.read) :
    ∃ t, Ready e (seedPC e) t ∧ Segment e s0 t (setupSeedLog e) (setupSeedAccess e) ∧
      Anchor e a t ∧ t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.epoch) ∧
      t.regs.get .rdx = addr (area e+32) ∧
      t.regs.get .rcx = addr (area e) ∧
      Before (stack e.env) m t.mem.read ∧ Saved e s0 t ∧ u32At t.mem.read (area e+32) = 1 := by
  obtain ⟨s1,h1,l1,v1,r1,m1⟩ := step80 ha h0
  obtain ⟨s2,h2,l2,v2,r2,m2⟩ := step83 ha h1
  obtain ⟨s3,h3,l3,v3,r3,m3⟩ := step86 ha h2
  have z3 : s3.regs.get .rdx = addr (area e) := by
    rw [v3,(r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have keep3_rsp := (r3 .rsp (by decide)).trans ((r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp)))
  have keep3_rbx := (r3 .rbx (by decide)).trans ((r2 .rbx (by decide)).trans ((r1 .rbx (by decide)).trans (base.state)))
  have keep3_rbp := (r3 .rbp (by decide)).trans ((r2 .rbp (by decide)).trans ((r1 .rbp (by decide)).trans (base.ep)))
  have keep3_r15 := (r3 .r15 (by decide)).trans ((r2 .r15 (by decide)).trans ((r1 .r15 (by decide)).trans (base.cache)))
  have keep3_r13 := (r3 .r13 (by decide)).trans ((r2 .r13 (by decide)).trans ((r1 .r13 (by decide)).trans (base.out)))
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  obtain ⟨s4,h4,l4,w,r4⟩ := domainWrite ha h3 (z3)
  rw [mem] at w
  obtain ⟨kept,save⟩ := retain (s := s0) (t := s4) ha before (Saved.refl _ _) w (by omega) (by omega)
  have keep4_rdi := (congrArg (fun v => v.get .rdi) r4).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans (v1.trans (base.state))))
  have keep4_rsi := (congrArg (fun v => v.get .rsi) r4).trans ((r3 .rsi (by decide)).trans (v2.trans ((r1 .rbp (by decide)).trans (base.ep))))
  obtain ⟨s5,h5,l5,v5,r5,m5⟩ := step98 ha h4
  obtain ⟨s6,h6,l6,v6,r6,m6⟩ := step101 ha h5
  have z6 : s6.regs.get .rdx = addr (area e+32) := by
    rw [v6,(r5 .rdx (by decide)).trans ((congrArg (fun v => v.get .rdx) r4).trans (z3))]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s6 :=
    ⟨(r6 .rsp (by decide)).trans ((r5 .rsp (by decide)).trans ((congrArg (fun v => v.get .rsp) r4).trans (keep3_rsp))),
      (r6 .rbx (by decide)).trans ((r5 .rbx (by decide)).trans ((congrArg (fun v => v.get .rbx) r4).trans (keep3_rbx))),
      (r6 .rbp (by decide)).trans ((r5 .rbp (by decide)).trans ((congrArg (fun v => v.get .rbp) r4).trans (keep3_rbp))),
      (r6 .r15 (by decide)).trans ((r5 .r15 (by decide)).trans ((congrArg (fun v => v.get .r15) r4).trans (keep3_r15))),
      (r6 .r13 (by decide)).trans ((r5 .r13 (by decide)).trans ((congrArg (fun v => v.get .r13) r4).trans (keep3_r13)))⟩
  have rest : s6.mem = s4.mem := by rw [m6,m5]
  refine ⟨_,h6,(((((l1.join l2).join l3).join l4).join l5).join l6),next,
    ((r6 .rdi (by decide)).trans ((r5 .rdi (by decide)).trans (keep4_rdi))),
    ((r6 .rsi (by decide)).trans ((r5 .rsi (by decide)).trans (keep4_rsi))),
    (z6),
    ((r6 .rcx (by decide)).trans (v5.trans ((congrArg (fun v => v.get .rdx) r4).trans (z3)))),?_⟩
  unfold Saved;rw [rest];exact ⟨kept,save,w.value⟩

def setupKeyLog (e : Setup) :=
  [entry e 119 i119,
    entry e 122 i122,
    entry e 125 i125]

theorem setupKey (ha : Admitted e m a)
    {s0 : Cpu} (h0 : Ready e 119 s0) (base : Anchor e a s0) :
    ∃ t, Ready e (keyPC e) t ∧ Segment e s0 t (setupKeyLog e) [] ∧
      Anchor e a t ∧ t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.epoch) ∧
      t.regs.get .rdx = addr (area e) ∧
      t.mem = s0.mem := by
  obtain ⟨s1,h1,l1,v1,r1,m1⟩ := step119 ha h0
  obtain ⟨s2,h2,l2,v2,r2,m2⟩ := step122 ha h1
  obtain ⟨s3,h3,l3,v3,r3,m3⟩ := step125 ha h2
  have z3 : s3.regs.get .rdx = addr (area e) := by
    rw [v3,(r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s3 :=
    ⟨(r3 .rsp (by decide)).trans ((r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp))),
      (r3 .rbx (by decide)).trans ((r2 .rbx (by decide)).trans ((r1 .rbx (by decide)).trans (base.state))),
      (r3 .rbp (by decide)).trans ((r2 .rbp (by decide)).trans ((r1 .rbp (by decide)).trans (base.ep))),
      (r3 .r15 (by decide)).trans ((r2 .r15 (by decide)).trans ((r1 .r15 (by decide)).trans (base.cache))),
      (r3 .r13 (by decide)).trans ((r2 .r13 (by decide)).trans ((r1 .r13 (by decide)).trans (base.out)))⟩
  have mem : s3.mem = s0.mem := by rw [m3,m2,m1]
  refine ⟨_,h3,((l1.join l2).join l3),next,
    ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans (v1.trans (base.state)))),
    ((r3 .rsi (by decide)).trans (v2.trans ((r1 .rbp (by decide)).trans (base.ep)))),
    (z3),?_⟩
  exact mem

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
