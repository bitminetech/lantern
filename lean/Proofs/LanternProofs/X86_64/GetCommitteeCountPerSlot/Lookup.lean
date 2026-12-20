import LanternProofs.GetCommitteeCountPerSlot.Selection
import LanternProofs.X86_64.GetCommitteeCountPerSlot.Result
import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.X86_64.GetCommitteeCountPerSlot.SelectOps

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


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
attribute [local irreducible] tally total cursor answer

attribute [local irreducible] baseOffset


attribute [local irreducible] selected stride Lantern.Reference.GetCommitteeCountPerSlot.row

theorem jump369 (ha : Admitted e m a) (h : Ready e 369 s) :
    ∃ t, Ready e (pos e 35) t ∧ Segment e s t [entry e 369 (i369 e.pr)] [] ∧
      t.mem = s.mem ∧ t.regs = s.regs := by
  let d : Val := if e.pr = .mainnet then 72 else 69
  have jump : s.rip + addr 2 + d = origin e + addr (pos e 35) := by
    rw [h.pc,BitVec.add_assoc,BitVec.add_assoc]
    unfold pos d;cases e.pr <;> rfl
  have can : canonical (s.rip + addr 2 + d) = true := by
    rw [jump]
    exact bytesLoaded_canonical_at (h.loaded ha) _ (by rw [bodySize];unfold pos;cases e.pr <;> decide)
  generalize ht : step (i369 e.pr) s = t
  have w := single ha h (i369 e.pr) (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    (by cases e.pr <;> decide) ht.symm (xs := []) (by cases e.pr <;> rfl)
  have eq : t = {s with rip := origin e + addr (pos e 35)} := by
    rw [← ht,show i369 e.pr = ⟨.jmp (.rel d),2⟩ by unfold d;cases e.pr <;> rfl,
      step_jmp_rel d h.live can,jump]
  exact ⟨t,eq.symm ▸ (show Ready e (pos e 35) {s with rip := origin e + addr (pos e 35)} from
    ⟨rfl,h.live,h.df,h.depth,h.stable⟩),w,by rw [eq],by rw [eq]⟩

def selectLog (e : Setup) :=
  [entry e 320 i320,entry e 328 i328,entry e 335 i335,entry e 338 i338,entry e 343 i343,
    entry e 350 i350,entry e 352 i352,entry e 356 i356,entry e 360 i360,entry e 363 i363]
def selectAccess (e : Setup) :=
  [rd (area e+224) 8,rd (area e+216) 8,rd (area e+232) 8]

theorem selectPath (ha : Admitted e m a) (h : Ready e 320 s) (sp : s.regs.get .rsp = addr (frame e))
    (pick : Selection m s.mem.read a (area e) i) :
    ∃ t, Ready e (if i = CommitteeFind.missing then 371 else 365) t ∧
      Segment e s t (selectLog e) (selectAccess e) ∧ Fixed e s t ∧
      t.regs.get .rbx = s.regs.get .rbx ∧ t.regs.get .rbp = s.regs.get .rbp ∧
      t.regs.get .rax = addr (selected a i) := by
  have ft := (space ha).fit
  unfold Fits at ft
  let s0 := s
  have h0 : Ready e 320 s0 := h
  generalize ht1 : step i320 s0 = s1
  obtain ⟨pc1,l1,df1,m1,x1,r1⟩ := exec320 h0.live ht1.symm
  have h1 : Ready e 328 s1 := h0.change (n := 8) pc1 l1 df1 m1 (r1 .rsp (by decide))
  have p1 := single ha h0 i320 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht1.symm (xs := []) rfl
  generalize ht2 : step i328 s1 = s2
  obtain ⟨pc2,l2,df2,m2,x2,r2⟩ := exec328 h1.live ht2.symm
  have h2 : Ready e 335 s2 := h1.change (n := 7) pc2 l2 df2 m2 (r2 .rsp (by decide))
  have loc2 : s1.regs.get .rcx + 128 = addr (area e+224) := by
    rw [x1,show s0.regs.get .rsp = addr (frame e) from sp]
    simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [loc2,m1,readWord (by unfold Fits;omega) pick.index] at x2
  have p2 := single ha h1 i328 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht2.symm (xs := [rd (area e+224) 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i328,
        Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc2 ⊢;exact loc2)
  generalize ht3 : step i335 s2 = s3
  obtain ⟨pc3,l3,df3,m3,x3,r3⟩ := exec335 h2.live ht3.symm
  have h3 : Ready e 338 s3 := h2.change (n := 3) pc3 l3 df3 m3 (r3 .rsp (by decide))
  have p3 := single ha h2 i335 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht3.symm (xs := []) rfl
  generalize ht4 : step i338 s3 = s4
  obtain ⟨pc4,l4,df4,m4,x4,r4⟩ := exec338 h3.live ht4.symm
  have h4 : Ready e 343 s4 := h3.change (n := 5) pc4 l4 df4 m4 (r4 .rsp (by decide))
  have loc4 : s3.regs.get .rcx + 120 = addr (area e+216) := by
    rw [r3 _ (by decide),r2 _ (by decide),x1,show s0.regs.get .rsp = addr (frame e) from sp]
    simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [loc4,m3,m2,m1,readWord (by unfold Fits;omega) pick.width] at x4
  have p4 := single ha h3 i338 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht4.symm (xs := [rd (area e+216) 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i338,
        Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc4 ⊢;exact loc4)
  generalize ht5 : step i343 s4 = s5
  obtain ⟨pc5,l5,df5,m5,x5,r5⟩ := exec343 h4.live ht5.symm
  have h5 : Ready e 350 s5 := h4.change (n := 7) pc5 l5 df5 m5 (r5 .rsp (by decide))
  have loc5 : s4.regs.get .rcx + 136 = addr (area e+232) := by
    rw [r4 _ (by decide),r3 _ (by decide),r2 _ (by decide),x1,show s0.regs.get .rsp = addr (frame e) from sp]
    simp only [area,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  rw [loc5,m4,m3,m2,m1,readWord (by unfold Fits;omega) pick.table] at x5
  have p5 := single ha h4 i343 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht5.symm (xs := [rd (area e+232) 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i343,
        Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc5 ⊢;exact loc5)
  generalize ht6 : step i350 s5 = s6
  obtain ⟨pc6,l6,df6,m6,x6,r6⟩ := exec350 h5.live ht6.symm
  have h6 : Ready e 352 s6 := h5.change (n := 2) pc6 l6 df6 m6 (r6 .rsp (by decide))
  have p6 := single ha h5 i350 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht6.symm (xs := []) rfl
  generalize ht7 : step i352 s6 = s7
  obtain ⟨pc7,l7,df7,m7,x7,r7⟩ := exec352 h6.live ht7.symm
  have h7 : Ready e 356 s7 := h6.change (n := 4) pc7 l7 df7 m7 (by rw [r7])
  have p7 := single ha h6 i352 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht7.symm (xs := []) rfl
  generalize ht8 : step i356 s7 = s8
  obtain ⟨pc8,l8,df8,m8,x8,r8⟩ := exec356 h7.live ht8.symm
  have h8 : Ready e 360 s8 := h7.change (n := 4) pc8 l8 df8 m8 (r8 .rsp (by decide))
  have p8 := single ha h7 i356 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht8.symm (xs := []) rfl
  generalize ht9 : step i360 s8 = s9
  obtain ⟨pc9,l9,df9,m9,x9,r9⟩ := exec360 h8.live ht9.symm
  have h9 : Ready e 363 s9 := h8.change (n := 3) pc9 l9 df9 m9 (by rw [r9])
  have p9 := single ha h8 i360 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht9.symm (xs := []) rfl

  have address : s9.regs.get .rax = addr (selected a i) := by
    rw [r9,x8]
    simp only [x7]
    rw [r6 .rdx (by decide),r5 .rdx (by decide),r4 .rdx (by decide),r3 .rdx (by decide),
      x2,r7,x6,r6 _ (by decide),x5,x4,x3,x2]
    exact pick.address
  rw [← r9,address,pick.zero] at x9
  obtain ⟨t,ht,br,mem,regs⟩ := jumpCond (j := 371) (n := 2) ha h9 .e 6 (by cases e.pr <;> rfl)
    (by cases e.pr <;> decide) (by cases e.pr <;> decide) rfl _ x9
  have keep (g : GPR) (a1 : g ≠ .rcx) (a2 : g ≠ .rdx) (a3 : g ≠ .rax) :
      t.regs.get g = s.regs.get g := by
    rw [regs,r9,r8 _ a3,r7,r6 _ a1,r5 _ a3,r4 _ a3,r3 _ a3,r2 _ a2,r1 _ a1]
  exact ⟨_,ht,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9.join br)))))))),
    ⟨by rw [mem,m9,m8,m7,m6,m5,m4,m3,m2,m1],(keep _ (by decide) (by decide) (by decide)).trans sp,
      keep _ (by decide) (by decide) (by decide)⟩,keep _ (by decide) (by decide) (by decide),
      keep _ (by decide) (by decide) (by decide),by rw [regs,address]⟩

def lookupLog (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  selectLog e ++ if i = CommitteeFind.missing then fallbackLog e m a else
    [entry e 365 i365,entry e 369 (i369 e.pr)] ++ resultLog e
def lookupAccess (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (i : Nat) :=
  selectAccess e ++ if i = CommitteeFind.missing then fallbackAccess m a else [rd (row a i+16) 8]

theorem lookupPath (ha : Admitted e m a) (he : Entry m a) (h : Ready e 320 s)
    (before : Before (stack e.env) m s.mem.read) (sp : s.regs.get .rsp = addr (frame e))
    (state : s.regs.get .rbx = addr a.state) (ep : s.regs.get .rbp = addr a.epoch)
    (pick : Selection m s.mem.read a (area e) i) :
    ∃ t, Ready e (pos e 63) t ∧ Segment e s t (lookupLog e m a i) (lookupAccess e m a i) ∧
      Fixed e s t ∧ t.regs.get .rax = addr (answer m a) := by
  obtain ⟨u,hu,start,init,st,epoch,val⟩ := selectPath ha h sp pick
  have orig : Before (stack e.env) m u.mem.read := by rw [init.mem];exact before
  unfold lookupLog lookupAccess
  by_cases miss : i = CommitteeFind.missing
  · rw [ite_eq_left miss] at hu
    rw [ite_eq_left miss,ite_eq_left miss]
    obtain ⟨t,ht,path,fixed,res⟩ := fallback ha he hu orig init.sp (st.trans state) (epoch.trans ep)
    exact ⟨_,ht,start.join path,⟨fixed.mem.trans init.mem,fixed.sp,fixed.kr13.trans init.kr13⟩,res⟩
  rw [ite_eq_right miss] at hu
  rw [ite_eq_right miss,ite_eq_right miss]
  have loc : u.regs.get .rax + 16 = addr (row a i+16) := by
    rw [val,selected,ite_eq_right miss,addr,addr,BitVec.ofNat_add];rfl
  generalize ht1 : step i365 u = s1
  obtain ⟨pc,l,df,mem,x,r⟩ := exec365 hu.live ht1.symm
  have input := pick.input miss
  rw [loc,readWord input.fit (input.agree (space ha) orig)] at x
  have p := single ha hu i365 (by cases e.pr <;> rfl) (by cases e.pr <;> decide)
    ⟨rfl,rfl⟩ ht1.symm (xs := [rd (row a i+16) 8]) (by
      simp [fnAccessOf,lantern_get_seed.fnDataAccesses,dataAccesses,operandAccess,i365,
        Ea.addr,Ea.offset,Scale.toVal,rd,Size.bytes] at loc ⊢;exact loc)
  have h1 := hu.change (n := 4) pc l df mem (r _ (by decide))
  obtain ⟨v,hv,path,mv,rv⟩ := jump369 ha h1
  obtain ⟨t,ht,fin,mem',res,other⟩ := finishCount ha (pick.hit miss).2 hv (by rw [rv,x])
  exact ⟨t,ht,start.join (p.join (path.join fin)),⟨by rw [mem',mv,mem,init.mem],
    by rw [other _ (by decide) (by decide),rv,r _ (by decide),init.sp],
    by rw [other _ (by decide) (by decide),rv,r _ (by decide),init.kr13]⟩,res⟩

end Lantern.Proofs.X86_64.GetCommitteeCountPerSlot
