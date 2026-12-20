import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Arrange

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


attribute [local irreducible] count seed answer total stride
set_option maxHeartbeats 8000000

def startQueryLog (e : Setup) :=
  [entry e 144 i144,
    entry e 147 i147,
    entry e 151 i151,
    entry e 156 i156,
    entry e 164 i164,
    entry e 171 i171,
    entry e 175 i175]
def startQueryAccess (e : Setup) (a : Args) :=
  [rd (a.epoch) 8,
    wr (area e+96+8*0) 8,
    wr (area e+96+8*1) 8,
    wr (area e+96+8*2) 8]

theorem startQuery (ha : Admitted e m a) (he : Entry m a) (hc : Cache m a)
    {s0 : Cpu} (h0 : Ready e 144 s0) (base : Anchor e a s0)
    (before : Before (stack e.env) m s0.mem.read) :
    ∃ t, Ready e 183 t ∧ Segment e s0 t (startQueryLog e) (startQueryAccess e a) ∧
      Anchor e a t ∧ t.regs.get .rdi = addr (a.cache) ∧
      t.regs.get .rdx = addr (area e) ∧
      t.regs.get .rcx = addr (area e+96) ∧
      Filling e m a s0.mem.read t.mem.read 3 := by
  obtain ⟨s1,h1,l1,v1,r1,m1⟩ := step144 ha h0
  have input := (epochInput he)
  have val : u64At s1.mem.read (a.epoch) = u64At m a.epoch := by
    rw [m1]
    exact input.agree (space ha) before
  have loc : s1.regs.get .rbp + addr 0 = addr (a.epoch) := by
    rw [(r1 .rbp (by decide)).trans (base.ep),← BitVec.ofNat_add]
    rfl
  obtain ⟨s2,h2,l2,m2,v2,r2⟩ := readReg (n := 4) ha h1 (by cases e.pr <;> decide)
    .rbp (addr 0) .rsi (by decide) rfl loc input.fit val
  obtain ⟨s3,h3,l3,v3,r3,m3⟩ := step151 ha h2
  have z3 : s3.regs.get .rdx = addr (area e) := by
    rw [v3,(r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp))]
    exact (BitVec.ofNat_add ..).symm
  have keep3_rsp := (r3 .rsp (by decide)).trans ((r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp)))
  have keep3_rbx := (r3 .rbx (by decide)).trans ((r2 .rbx (by decide)).trans ((r1 .rbx (by decide)).trans (base.state)))
  have keep3_rbp := (r3 .rbp (by decide)).trans ((r2 .rbp (by decide)).trans ((r1 .rbp (by decide)).trans (base.ep)))
  have keep3_r15 := (r3 .r15 (by decide)).trans ((r2 .r15 (by decide)).trans ((r1 .r15 (by decide)).trans (base.cache)))
  have keep3_r13 := (r3 .r13 (by decide)).trans ((r2 .r13 (by decide)).trans ((r1 .r13 (by decide)).trans (base.out)))
  obtain ⟨s4,h4,l4,v4,r4,m4⟩ := step156 ha h3
  have z4 : s4.regs.get .rcx = addr (area e+96) := by
    rw [v4,keep3_rsp]
    exact (BitVec.ofNat_add ..).symm
  have keep4_rdi := (r4 .rdi (by decide)).trans ((r3 .rdi (by decide)).trans ((r2 .rdi (by decide)).trans (v1.trans (base.cache))))
  have mem : s4.mem = s0.mem := by rw [m4,m3,m2,m1]
  have draft₀ : Filling e m a s0.mem.read s4.mem.read 0 := by rw [mem];exact Filling.start ha before
  have loc5 : s4.regs.get .rcx + addr 0 = addr (area e+96+8*0) := by
    rw [z4,← BitVec.ofNat_add]
  obtain ⟨s5,h5,l5,w5,r5⟩ := storeImm (n := 7) ha h4 (by cases e.pr <;> decide)
    .rcx (addr 0) 1 rfl loc5 (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega)) (payloadLt (b := s0.mem.read) (q := area e) (i := 0) hc) rfl
  have part5 := (draft₀.push ha w5 (by decide))
  have keep5_rsi := (congrArg (fun v => v.get .rsi) r5).trans ((r4 .rsi (by decide)).trans ((r3 .rsi (by decide)).trans (v2)))
  have loc6 : s5.regs.get .rcx + addr 8 = addr (area e+96+8*1) := by
    rw [(congrArg (fun v => v.get .rcx) r5).trans (z4),← BitVec.ofNat_add]
  obtain ⟨s6,h6,l6,w6,r6⟩ := storeReg (n := 4) ha h5 (by cases e.pr <;> decide)
    .rcx (addr 8) .rsi rfl loc6 (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega)) (payloadLt (b := s0.mem.read) (q := area e) (i := 1) hc) (keep5_rsi)
  have part6 := (part5.push ha w6 (by decide))
  have keep6_rsp := (congrArg (fun v => v.get .rsp) r6).trans ((congrArg (fun v => v.get .rsp) r5).trans ((r4 .rsp (by decide)).trans (keep3_rsp)))
  have keep6_rbx := (congrArg (fun v => v.get .rbx) r6).trans ((congrArg (fun v => v.get .rbx) r5).trans ((r4 .rbx (by decide)).trans (keep3_rbx)))
  have keep6_rbp := (congrArg (fun v => v.get .rbp) r6).trans ((congrArg (fun v => v.get .rbp) r5).trans ((r4 .rbp (by decide)).trans (keep3_rbp)))
  have keep6_r15 := (congrArg (fun v => v.get .r15) r6).trans ((congrArg (fun v => v.get .r15) r5).trans ((r4 .r15 (by decide)).trans (keep3_r15)))
  have keep6_r13 := (congrArg (fun v => v.get .r13) r6).trans ((congrArg (fun v => v.get .r13) r5).trans ((r4 .r13 (by decide)).trans (keep3_r13)))
  have keep6_rdi := (congrArg (fun v => v.get .rdi) r6).trans ((congrArg (fun v => v.get .rdi) r5).trans (keep4_rdi))
  have keep6_rdx := (congrArg (fun v => v.get .rdx) r6).trans ((congrArg (fun v => v.get .rdx) r5).trans ((r4 .rdx (by decide)).trans (z3)))
  have keep6_rcx := (congrArg (fun v => v.get .rcx) r6).trans ((congrArg (fun v => v.get .rcx) r5).trans (z4))
  have loc7 : s6.regs.get .rcx + addr 16 = addr (area e+96+8*2) := by
    rw [keep6_rcx,← BitVec.ofNat_add]
  obtain ⟨s7,h7,l7,w7,r7⟩ := storeImm (n := 8) ha h6 (by cases e.pr <;> decide)
    .rcx (addr 16) 4 rfl loc7 (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega)) (payloadLt (b := s0.mem.read) (q := area e) (i := 2) hc) rfl
  have part7 := (part6.push ha w7 (by decide))
  have next : Anchor e a s7 :=
    ⟨(congrArg (fun v => v.get .rsp) r7).trans (keep6_rsp),
      (congrArg (fun v => v.get .rbx) r7).trans (keep6_rbx),
      (congrArg (fun v => v.get .rbp) r7).trans (keep6_rbp),
      (congrArg (fun v => v.get .r15) r7).trans (keep6_r15),
      (congrArg (fun v => v.get .r13) r7).trans (keep6_r13)⟩
  refine ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),next,
    ((congrArg (fun v => v.get .rdi) r7).trans (keep6_rdi)),
    ((congrArg (fun v => v.get .rdx) r7).trans (keep6_rdx)),
    ((congrArg (fun v => v.get .rcx) r7).trans (keep6_rcx)),?_⟩
  exact part7

def endQueryLog (e : Setup) :=
  [entry e 278 i278,
    entry e 282 i282,
    entry e 290 i290,
    entry e 294 i294,
    entry e 298 i298,
    entry e 305 i305,
    entry e 308 i308]
def endQueryAccess (e : Setup) (a : Args) :=
  [rd (a.cache+8) 8,
    wr (area e+96+8*15) 8,
    wr (area e+232) 8]

theorem endQuery (ha : Admitted e m a) (hc : Cache m a)
    {s0 : Cpu} (h0 : Ready e 278 s0) (base : Anchor e a s0)
    {b₀ : Lantern.Reference.Memory} (draft : Filling e m a b₀ s0.mem.read 15)
    (key : Key m b₀ a (area e)) (src : s0.regs.get .rdi = addr a.cache)
    (dst : s0.regs.get .rcx = addr (area e+96)) :
    ∃ t, Ready e (findPC e) t ∧ Segment e s0 t (endQueryLog e) (endQueryAccess e a) ∧
      Anchor e a t ∧ t.regs.get .rdi = addr (a.cache+24) ∧
      t.regs.get .rsi = addr (area e+96) ∧
      t.regs.get .rdx = addr (area e+224) ∧
      Before (stack e.env) m t.mem.read ∧ SameBytes b₀ t.mem.read (frame e+280) 56 ∧
      Query m t.mem.read a (area e+96) ∧ u64At t.mem.read (area e+232) = a.cache+24 := by
  have input := (capacityInput hc)
  have val : u64At s0.mem.read (a.cache+8) = a.capacity := by
    exact input.agree (space ha) draft.before
  have loc : s0.regs.get .rdi + addr 8 = addr (a.cache+8) := by
    rw [src,← BitVec.ofNat_add]
  obtain ⟨s1,h1,l1,m1,v1,r1⟩ := readReg (n := 4) ha h0 (by cases e.pr <;> decide)
    .rdi (addr 8) .rax (by decide) rfl loc input.fit val
  obtain ⟨s2,h2,l2,v2,r2,m2⟩ := step282 ha h1
  have z2 : s2.regs.get .rax = addr (stride a) := by
    rw [v2,v1]
    exact strideResult a
  have mem : s2.mem = s0.mem := by rw [m2,m1]
  have draft₀ : Filling e m a b₀ s2.mem.read 15 := by rw [mem];exact draft
  have loc3 : s2.regs.get .rcx + addr 120 = addr (area e+96+8*15) := by
    rw [(r2 .rcx (by decide)).trans ((r1 .rcx (by decide)).trans (dst)),← BitVec.ofNat_add]
  obtain ⟨s3,h3,l3,w3,r3⟩ := storeReg (n := 4) ha h2 (by cases e.pr <;> decide)
    .rcx (addr 120) .rax rfl loc3 (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega)) (payloadLt (b := b₀) (q := area e) (i := 15) hc) (z2)
  have part3 := (draft₀.push ha w3 (by decide))
  have keep3_rsp := (congrArg (fun v => v.get .rsp) r3).trans ((r2 .rsp (by decide)).trans ((r1 .rsp (by decide)).trans (base.sp)))
  have keep3_rbx := (congrArg (fun v => v.get .rbx) r3).trans ((r2 .rbx (by decide)).trans ((r1 .rbx (by decide)).trans (base.state)))
  have keep3_rbp := (congrArg (fun v => v.get .rbp) r3).trans ((r2 .rbp (by decide)).trans ((r1 .rbp (by decide)).trans (base.ep)))
  have keep3_r15 := (congrArg (fun v => v.get .r15) r3).trans ((r2 .r15 (by decide)).trans ((r1 .r15 (by decide)).trans (base.cache)))
  have keep3_r13 := (congrArg (fun v => v.get .r13) r3).trans ((r2 .r13 (by decide)).trans ((r1 .r13 (by decide)).trans (base.out)))
  have keep3_rdi := (congrArg (fun v => v.get .rdi) r3).trans ((r2 .rdi (by decide)).trans ((r1 .rdi (by decide)).trans (src)))
  have keep3_rcx := (congrArg (fun v => v.get .rcx) r3).trans ((r2 .rcx (by decide)).trans ((r1 .rcx (by decide)).trans (dst)))
  obtain ⟨s4,h4,l4,v4,r4,m4⟩ := step294 ha h3
  have z4 : s4.regs.get .rdi = addr (a.cache+24) := by
    rw [v4,keep3_rdi]
    exact (BitVec.ofNat_add ..).symm
  have d5 : Filling e m a b₀ s4.mem.read 16 := by rw [m4];exact part3
  have loc5 : s4.regs.get .rcx + addr 136 = addr (area e+232) := by
    rw [(r4 .rcx (by decide)).trans (keep3_rcx),← BitVec.ofNat_add]
  obtain ⟨s5,h5,l5,w5,r5⟩ := storeReg (n := 7) ha h4 (by cases e.pr <;> decide)
    .rcx (addr 136) .rdi rfl loc5 (stackFit ha (by unfold area;omega) (by unfold area;omega))
    (frameSafe ha (by unfold area;omega) (by unfold area;omega)) hc.strideBound.2 (z4)
  obtain ⟨orig,sv,query,pointer⟩ := d5.seal ha w5 key
  have keep5_rax := (congrArg (fun v => v.get .rax) r5).trans ((r4 .rax (by decide)).trans ((congrArg (fun v => v.get .rax) r3).trans (z2)))
  obtain ⟨s6,h6,l6,v6,r6,m6⟩ := step305 ha h5
  have keep6_rsp := (r6 .rsp (by decide)).trans ((congrArg (fun v => v.get .rsp) r5).trans ((r4 .rsp (by decide)).trans (keep3_rsp)))
  have keep6_rbx := (r6 .rbx (by decide)).trans ((congrArg (fun v => v.get .rbx) r5).trans ((r4 .rbx (by decide)).trans (keep3_rbx)))
  have keep6_rbp := (r6 .rbp (by decide)).trans ((congrArg (fun v => v.get .rbp) r5).trans ((r4 .rbp (by decide)).trans (keep3_rbp)))
  have keep6_r15 := (r6 .r15 (by decide)).trans ((congrArg (fun v => v.get .r15) r5).trans ((r4 .r15 (by decide)).trans (keep3_r15)))
  have keep6_r13 := (r6 .r13 (by decide)).trans ((congrArg (fun v => v.get .r13) r5).trans ((r4 .r13 (by decide)).trans (keep3_r13)))
  have keep6_rcx := (r6 .rcx (by decide)).trans ((congrArg (fun v => v.get .rcx) r5).trans ((r4 .rcx (by decide)).trans (keep3_rcx)))
  have keep6_rsi := v6.trans ((congrArg (fun v => v.get .rcx) r5).trans ((r4 .rcx (by decide)).trans (keep3_rcx)))
  obtain ⟨s7,h7,l7,v7,r7,m7⟩ := step308 ha h6
  have z7 : s7.regs.get .rdx = addr (area e+224) := by
    rw [v7,keep6_rcx]
    exact (BitVec.ofNat_add ..).symm
  have next : Anchor e a s7 :=
    ⟨(r7 .rsp (by decide)).trans (keep6_rsp),
      (r7 .rbx (by decide)).trans (keep6_rbx),
      (r7 .rbp (by decide)).trans (keep6_rbp),
      (r7 .r15 (by decide)).trans (keep6_r15),
      (r7 .r13 (by decide)).trans (keep6_r13)⟩
  have rest : s7.mem = s5.mem := by rw [m7,m6]
  refine ⟨_,h7,((((((l1.join l2).join l3).join l4).join l5).join l6).join l7),next,
    ((r7 .rdi (by decide)).trans ((r6 .rdi (by decide)).trans ((congrArg (fun v => v.get .rdi) r5).trans (z4)))),
    ((r7 .rsi (by decide)).trans (keep6_rsi)),
    (z7),?_⟩
  rw [rest];exact ⟨orig,sv,query,pointer⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
