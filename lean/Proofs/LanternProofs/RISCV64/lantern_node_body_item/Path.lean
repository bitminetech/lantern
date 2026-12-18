import LanternProofs.NodeBodyItemStores
import LanternProofs.RISCV64.lantern_node_body_item.Bytes

noncomputable section

namespace Lantern.Proofs.RISCV64.lantern_node_body_item

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBodyItem Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.StoreSlotDivision
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeBodyItem
variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

def trace18 (e : Env) (_ : Lantern.Reference.Memory) (_ : Args) :=
  [quietEvent e 106, quietEvent e 107]

def trace17 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 105] ++ trace18 e m a

def trace16 (e : Env) (_ : Lantern.Reference.Memory) (_ : Args) :=
  [quietEvent e 102, quietEvent e 103, quietEvent e 104]

def trace15 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 101] ++
  if hi m a ≤ extent m a then trace16 e m a else []

def trace14 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 100] ++
  if lo m a ≤ hi m a then trace15 e m a else []

def trace13 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 75, quietEvent e 76, smallRead e 77 (a.view+(listPos m a + index m a*4+0)) 1,
   smallRead e 78 (a.view+(listPos m a + index m a*4+1)) 1, quietEvent e 79, quietEvent e 80,
   smallRead e 81 (a.view+(listPos m a + index m a*4+2)) 1, quietEvent e 82, quietEvent e 83,
   smallRead e 84 (a.view+(listPos m a + index m a*4+3)) 1, quietEvent e 85, quietEvent e 86,
   quietEvent e 87, quietEvent e 88, quietEvent e 89] ++
  (if index m a + 1 < entries m a then [smallRead e 90 (a.view+(listPos m a + index m a*4+4+0)) 1,
      smallRead e 91 (a.view+(listPos m a + index m a*4+4+1)) 1, quietEvent e 92,
   quietEvent e 93, smallRead e 94 (a.view+(listPos m a + index m a*4+4+2)) 1, quietEvent e 95,
   quietEvent e 96, smallRead e 97 (a.view+(listPos m a + index m a*4+4+3)) 1, quietEvent e 98,
   quietEvent e 99] else []) ++ trace14 e m a

def trace12 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 73 (a.query+8), quietEvent e 74] ++
  if index m a < entries m a then trace13 e m a else trace18 e m a

def trace11 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 71, quietEvent e 72] ++
  if table m a ≤ entries m a * 4 then trace12 e m a else []

def trace10 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 69, quietEvent e 70] ++
  if entries m a ≠ 0 then trace11 e m a else []

def trace9 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 57, smallRead e 58 (a.view+(listPos m a+0)) 1, smallRead e 59 (a.view+(listPos m a+1)) 1,
   quietEvent e 60, quietEvent e 61, smallRead e 62 (a.view+(listPos m a+2)) 1,
   quietEvent e 63, quietEvent e 64, smallRead e 65 (a.view+(listPos m a+3)) 1,
   quietEvent e 66, quietEvent e 67, quietEvent e 68] ++
  if table m a ≤ extent m a then trace10 e m a else []

def trace8 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 55, quietEvent e 56] ++
  if 4 ≤ extent m a then trace9 e m a else []

def trace7 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 52, quietEvent e 53, quietEvent e 54] ++
  if extent m a ≠ 0 then trace8 e m a else trace17 e m a

def trace6 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 51] ++
  if limit m a ≤ bodyLen m a then trace7 e m a else []

def trace5 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 27 a.query, quietEvent e 28, quietEvent e 29,
   smallRead e 30 (a.view+(bodyPos m a+field m a+204+0)) 1, smallRead e 31 (a.view+(bodyPos m a+field m a+204+1)) 1, quietEvent e 32,
   quietEvent e 33, smallRead e 34 (a.view+(bodyPos m a+field m a+204+2)) 1, quietEvent e 35,
   quietEvent e 36, smallRead e 37 (a.view+(bodyPos m a+field m a+204+3)) 1, quietEvent e 38,
   quietEvent e 39, smallRead e 40 (a.view+(bodyPos m a+field m a+208+0)) 1, smallRead e 41 (a.view+(bodyPos m a+field m a+208+1)) 1,
   quietEvent e 42, quietEvent e 43, smallRead e 44 (a.view+(bodyPos m a+field m a+208+2)) 1,
   quietEvent e 45, quietEvent e 46, smallRead e 47 (a.view+(bodyPos m a+field m a+208+3)) 1,
   quietEvent e 48, quietEvent e 49, quietEvent e 50] ++
  if first m a ≤ limit m a then trace6 e m a else []

def trace4 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 23, quietEvent e 24, quietEvent e 25,
   quietEvent e 26] ++
  if 216 ≤ bodyLen m a then trace5 e m a else []

def trace3 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 10, quietEvent e 11, smallRead e 12 (a.view+(msgPos m a+80+0)) 1,
   smallRead e 13 (a.view+(msgPos m a+80+1)) 1, quietEvent e 14, quietEvent e 15,
   smallRead e 16 (a.view+(msgPos m a+80+2)) 1, quietEvent e 17, quietEvent e 18,
   smallRead e 19 (a.view+(msgPos m a+80+3)) 1, quietEvent e 20, quietEvent e 21,
   quietEvent e 22] ++
  if inner m a ≤ rest m a then trace4 e m a else []

def trace2 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 7, quietEvent e 8, quietEvent e 9] ++
  if 88 ≤ rest m a then trace3 e m a else []

def trace1 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [quietEvent e 4, smallRead e 5 (payload m a) 4, quietEvent e 6] ++
  if message m a ≤ count m a then trace2 e m a else []

def trace0 (e : Env) (m : Lantern.Reference.Memory) (a : Args) :=
  [readEvent e 0 (a.view+16), readEvent e 1 (a.view+8), quietEvent e 2,
   quietEvent e 3] ++
  if 184 ≤ count m a then trace1 e m a else []

def prefixTrace := trace0
def Outcome (e : Env) (m : Lantern.Reference.Memory) (a : Args) (b : SailMachine) (s : CPU) :=
  (Valid m a ∧ At a.preset e b s 108 ∧ get s 30 = addr (total m a) ∧ get s 6 = addr (position m a) ∧
    get s 5 = addr (length m a)) ∨ (¬Valid m a ∧ At a.preset e b s 113)

private theorem mulFour {x : Nat} (h : x < 2^64) :
    addr x <<< (2 : Nat) = addr (x*4) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.shiftLeft_eq]
  rfl

theorem run16 (_he : Entry m a) (_ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a) (h15 : hi m a ≤ extent m a)
    {s102 : CPU} (p102 : At a.preset e b s102 102)
    (r10 : get s102 6 = addr (listPos m a))
    (r11 : get s102 7 = addr (lo m a))
    (r14 : get s102 30 = addr (entries m a))
    (r15 : get s102 13 = addr (hi m a)) :
    ∃ b' t, Fragment e b s102 b' t (trace16 e m a) ∧ Outcome e m a b' t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s103 := aluCpu s102 6 (get s102 6 + get s102 7)
  obtain ⟨b103,p103,w102⟩ := liftALU (i := ⟨102,by decide⟩) p102
    (retireAdd _ _ p102.core.agrees p102.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s102 (atIns a.preset 102) = s103 from rfl)
  have p103 : At a.preset e b103 s103 103 := p103
  let s104 := aluCpu s103 5 (get s103 13 - get s103 7)
  obtain ⟨b104,p104,w103⟩ := liftALU (i := ⟨103,by decide⟩) p103
    (retireSub _ _ p103.core.agrees p103.core.board 5 13 7) rfl rfl 5 _ (by decide)
    (show cpuStep s103 (atIns a.preset 103) = s104 from rfl)
  have p104 : At a.preset e b104 s104 104 := p104
  let s108 := {s104 with pc := pcAt e 108}
  have take : (get s104 0 = get s104 0) := rfl
  have sem : cpuStep s104 (atIns a.preset 104) = s108 := by
    change branchCpu s104 (p := get s104 0 = get s104 0) 16 = _
    unfold branchCpu
    rw [ite_eq_left take,show (16 : BitVec 13).signExtend 64 = (16 : Addr) by decide,
      displace p104.pc 16 (by decide : addr (4*104)+16 = addr (4*108))]
  obtain ⟨b108,p108,w104⟩ := liftJump (i := ⟨104,by decide⟩) (j := 108) p104
    (retireBeq _ _ p104.core.agrees p104.core.board 0 0 16 (by decide) (Even (i := ⟨104,by decide⟩) p104)) rfl rfl sem
  refine ⟨_,s108,(fragmentAppend w102 (fragmentAppend w103 w104)),Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inr ⟨h14,h15⟩⟩⟩,p108,?_,?_,?_⟩⟩
  · simp (config := {decide := true}) only [s108,s104,s103,getAluOther,getAluSame,getBranch,wordZero,r10,r11,r14,r15];rw [total,ite_eq_right h7]
  · simp (config := {decide := true}) only [s108,s104,s103,getAluOther,getAluSame,getBranch,wordZero,r10,r11,r14,
      r15];rw [position,total,ite_eq_right h7,ite_eq_left h12,addrPlus]
  · simp (config := {decide := true}) only [s108,s104,s103,getAluOther,getAluSame,getBranch,wordZero,r10,r11,r14,
      r15];rw [length,total,ite_eq_right h7,ite_eq_left h12,diff (highLt ..) h14]

theorem run15 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a) (h14 : lo m a ≤ hi m a)
    {s101 : CPU} (p101 : At a.preset e b s101 101)
    (r9 : get s101 5 = addr (extent m a))
    (r10 : get s101 6 = addr (listPos m a))
    (r11 : get s101 7 = addr (lo m a))
    (r14 : get s101 30 = addr (entries m a))
    (r15 : get s101 13 = addr (hi m a)) :
    ∃ b' t, Fragment e b s101 b' t (trace15 e m a) ∧ Outcome e m a b' t := by
  have x101 : (get s101 5).toNat = (extent m a) := by
    have val : get s101 5 = addr (extent m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,r15] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (extentLt ..)
  have y101 : (get s101 13).toNat = (hi m a) := by
    have val : get s101 13 = addr (hi m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,r15] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (highLt ..)
  by_cases h15 : hi m a ≤ extent m a
  case neg =>
    let s113 := {s101 with pc := pcAt e 113}
    have take : ((get s101 5).toNat < (get s101 13).toNat) := by rw [x101,y101];omega
    have sem : cpuStep s101 (atIns a.preset 101) = s113 := by
      change branchCpu s101 (p := (get s101 5).toNat < (get s101 13).toNat) 48 = _
      unfold branchCpu
      rw [ite_eq_left take,show (48 : BitVec 13).signExtend 64 = (48 : Addr) by decide,
        displace p101.pc 48 (by decide : addr (4*101)+48 = addr (4*113))]
    obtain ⟨b113,p113,w101⟩ := liftJump (i := ⟨101,by decide⟩) (j := 113) p101
      (retireBltu _ _ p101.core.agrees p101.core.board 5 13 48 (evenTarget (i := ⟨101,by decide⟩) p101 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject15 h7 h12 h15,p113⟩⟩
    rw [trace15,ite_eq_right h15]
    have path := w101
    exact path
  let s102 := {s101 with pc := pcAt e 102}
  have take : ¬((get s101 5).toNat < (get s101 13).toNat) := by rw [x101,y101];omega
  have sem : cpuStep s101 (atIns a.preset 101) = s102 := by
    change branchCpu s101 (p := (get s101 5).toNat < (get s101 13).toNat) 48 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p101.pc]
  obtain ⟨b102,p102,w101⟩ := liftJump (i := ⟨101,by decide⟩) (j := 102) p101
    (retireBltu _ _ p101.core.agrees p101.core.board 5 13 48 (evenTarget (i := ⟨101,by decide⟩) p101 (by decide))) rfl rfl sem
  have next10 : get s102 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s102,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s102 7 = addr (lo m a) := by
    simp (config := {decide := true}) only [s102,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s102 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s102,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next15 : get s102 13 = addr (hi m a) := by
    simp (config := {decide := true}) only [s102,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run16 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 h15 p102 next10 next11 next14 next15
  refine ⟨b',t,?_,res⟩
  rw [trace15,ite_eq_left h15]
  have path := fragmentAppend w101 post
  exact path

theorem run14 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s100 : CPU} (p100 : At a.preset e b s100 100)
    (r9 : get s100 5 = addr (extent m a))
    (r10 : get s100 6 = addr (listPos m a))
    (r11 : get s100 7 = addr (lo m a))
    (r14 : get s100 30 = addr (entries m a))
    (r15 : get s100 13 = addr (hi m a)) :
    ∃ b' t, Fragment e b s100 b' t (trace14 e m a) ∧ Outcome e m a b' t := by
  have x100 : (get s100 13).toNat = (hi m a) := by
    have val : get s100 13 = addr (hi m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,r15] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (highLt ..)
  have y100 : (get s100 7).toNat = (lo m a) := by
    have val : get s100 7 = addr (lo m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,r15] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  by_cases h14 : lo m a ≤ hi m a
  case neg =>
    let s113 := {s100 with pc := pcAt e 113}
    have take : ((get s100 13).toNat < (get s100 7).toNat) := by rw [x100,y100];omega
    have sem : cpuStep s100 (atIns a.preset 100) = s113 := by
      change branchCpu s100 (p := (get s100 13).toNat < (get s100 7).toNat) 52 = _
      unfold branchCpu
      rw [ite_eq_left take,show (52 : BitVec 13).signExtend 64 = (52 : Addr) by decide,
        displace p100.pc 52 (by decide : addr (4*100)+52 = addr (4*113))]
    obtain ⟨b113,p113,w100⟩ := liftJump (i := ⟨100,by decide⟩) (j := 113) p100
      (retireBltu _ _ p100.core.agrees p100.core.board 13 7 52 (evenTarget (i := ⟨100,by decide⟩) p100 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject14 h7 h12 h14,p113⟩⟩
    rw [trace14,ite_eq_right h14]
    have path := w100
    exact path
  let s101 := {s100 with pc := pcAt e 101}
  have take : ¬((get s100 13).toNat < (get s100 7).toNat) := by rw [x100,y100];omega
  have sem : cpuStep s100 (atIns a.preset 100) = s101 := by
    change branchCpu s100 (p := (get s100 13).toNat < (get s100 7).toNat) 52 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p100.pc]
  obtain ⟨b101,p101,w100⟩ := liftJump (i := ⟨100,by decide⟩) (j := 101) p100
    (retireBltu _ _ p100.core.agrees p100.core.board 13 7 52 (evenTarget (i := ⟨100,by decide⟩) p100 (by decide))) rfl rfl sem
  have next9 : get s101 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s101,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s101 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s101,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s101 7 = addr (lo m a) := by
    simp (config := {decide := true}) only [s101,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s101 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s101,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next15 : get s101 13 = addr (hi m a) := by
    simp (config := {decide := true}) only [s101,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r11,r14,
        r15] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run15 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h14 p101 next9 next10 next11 next14 next15
  refine ⟨b',t,?_,res⟩
  rw [trace14,ite_eq_left h14]
  have path := fragmentAppend w100 post
  exact path

theorem run13 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
        (h12 : index m a < entries m a)
    {s75 : CPU} (p75 : At a.preset e b s75 75)
    (r9 : get s75 5 = addr (extent m a))
    (r10 : get s75 6 = addr (listPos m a))
    (r12 : get s75 28 = addr (base m a))
    (r13 : get s75 29 = addr (index m a))
    (r14 : get s75 30 = addr (entries m a)) :
    ∃ b' t, Fragment e b s75 b' t (trace13 e m a) ∧ Outcome e m a b' t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s76 := aluCpu s75 7 (get s75 29 <<< (2:Nat))
  obtain ⟨b76,p76,w75⟩ := liftALU (i := ⟨75,by decide⟩) p75
    (retireSll _ _ p75.core.agrees p75.core.board 7 29 2) rfl rfl 7 _ (by decide)
    (show cpuStep s75 (atIns a.preset 75) = s76 from rfl)
  have p76 : At a.preset e b76 s76 76 := p76
  let s77 := aluCpu s76 28 (get s76 28 + get s76 7)
  obtain ⟨b77,p77,w76⟩ := liftALU (i := ⟨76,by decide⟩) p76
    (retireAdd _ _ p76.core.agrees p76.core.board 28 28 7) rfl rfl 28 _ (by decide)
    (show cpuStep s76 (atIns a.preset 76) = s77 from rfl)
  have p77 : At a.preset e b77 s77 77 := p77
  have fit77 : listPos m a + index m a*4+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    have := listBound he hdr
    unfold Directory at dir
    simp only [base,width] at *
    omega
  have loc77 : get s77 28 + addr 0 = addr (a.view+(listPos m a + index m a*4)) := by
    simp (config := {decide := true}) only [s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero,mulFour (indexLt ..)]
  obtain ⟨b87,s87,p87,read77,keep77,w77⟩ :=
    collect77 he ha p77 (listPos m a + index m a*4) loc77 fit77
  let s88 := aluCpu s87 29 (get s87 29 + addr 1)
  obtain ⟨b88,p88,w87⟩ := liftALU (i := ⟨87,by decide⟩) p87
    (retireAddi _ _ p87.core.agrees p87.core.board 29 29 1) rfl rfl 29 _ (by decide)
    (show cpuStep s87 (atIns a.preset 87) = s88 from rfl)
  have p88 : At a.preset e b88 s88 88 := p88
  let s89 := aluCpu s88 13 (get s88 5 + addr 0)
  obtain ⟨b89,p89,w88⟩ := liftALU (i := ⟨88,by decide⟩) p88
    (retireAddi _ _ p88.core.agrees p88.core.board 13 5 0) rfl rfl 13 _ (by decide)
    (show cpuStep s88 (atIns a.preset 88) = s89 from rfl)
  have p89 : At a.preset e b89 s89 89 := p89
  have x89 : (get s89 29).toNat = (index m a + 1) := by
    have val : get s89 29 = addr (index m a + 1) := by
      simp (config := {decide := true}) only [s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,keep77,read77]
      exact addrPlus ..
    rw [val]
    exact Nat.mod_eq_of_lt (by have := entriesLt m a;omega)
  have y89 : (get s89 30).toNat = (entries m a) := by
    have val : get s89 30 = addr (entries m a) := by
      simp (config := {decide := true}) only [s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,keep77,read77] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (entriesLt ..) (by decide))
  by_cases h13 : index m a + 1 < entries m a
  case neg =>
    let s100 := {s89 with pc := pcAt e 100}
    have take : ((get s89 30).toNat ≤ (get s89 29).toNat) := by rw [x89,y89];omega
    have sem : cpuStep s89 (atIns a.preset 89) = s100 := by
      change branchCpu s89 (p := (get s89 30).toNat ≤ (get s89 29).toNat) 44 = _
      unfold branchCpu
      rw [ite_eq_left take,show (44 : BitVec 13).signExtend 64 = (44 : Addr) by decide,
        displace p89.pc 44 (by decide : addr (4*89)+44 = addr (4*100))]
    obtain ⟨b100,p100,w89⟩ := liftJump (i := ⟨89,by decide⟩) (j := 100) p89
      (retireBgeu _ _ p89.core.agrees p89.core.board 29 30 44 (by decide) (Even (i := ⟨89,by decide⟩) p89)) rfl rfl sem
    obtain ⟨b',t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p100
      (by simp (config := {decide := true}) only [s100,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,
          r13,r14,keep77,read77] <;> simp only [lo,item,base,width,Nat.add_assoc])
      (by simp (config := {decide := true}) only [s100,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,
          r13,r14,keep77,read77] <;> simp only [lo,item,base,width,Nat.add_assoc])
      (by simp (config := {decide := true}) only [s100,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,
          r13,r14,keep77,read77] <;> simp only [lo,item,base,width,Nat.add_assoc])
      (by simp (config := {decide := true}) only [s100,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,
          r13,r14,keep77,read77] <;> simp only [lo,item,base,width,Nat.add_assoc])
      (by simp (config := {decide := true}) only [s100,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,
          r13,r14,keep77,read77] <;> simp only [hi,ite_eq_right h13,addrPlus,Nat.add_zero])
    refine ⟨b',t,?_,res⟩
    rw [trace13,ite_eq_right h13]
    have path := fragmentAppend (fragmentAppend w75 (fragmentAppend w76 (fragmentAppend w77 (fragmentAppend w87 (fragmentAppend w88 w89))))) post
    exact path
  let s90 := {s89 with pc := pcAt e 90}
  have take : ¬((get s89 30).toNat ≤ (get s89 29).toNat) := by rw [x89,y89];omega
  have sem : cpuStep s89 (atIns a.preset 89) = s90 := by
    change branchCpu s89 (p := (get s89 30).toNat ≤ (get s89 29).toNat) 44 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p89.pc]
  obtain ⟨b90,p90,w89⟩ := liftJump (i := ⟨89,by decide⟩) (j := 90) p89
    (retireBgeu _ _ p89.core.agrees p89.core.board 29 30 44 (by decide) (Even (i := ⟨89,by decide⟩) p89)) rfl rfl sem
  have fit90 : listPos m a + index m a*4+4+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    have := listBound he hdr
    unfold Directory at dir
    simp only [base,width] at *
    omega
  have loc90 : get s90 28 + addr 4 = addr (a.view+(listPos m a + index m a*4+4)) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,keep77,read77]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero,mulFour (indexLt ..)]
  obtain ⟨b100,s100,p100,read90,keep90,w90⟩ :=
    collect90 he ha p90 (listPos m a + index m a*4+4) loc90 fit90
  have next9 : get s100 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,
        keep77,read77,keep90,read90] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,
        hi,item,width,Nat.add_assoc,ite_eq_left h13]
  have next10 : get s100 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,
        keep77,read77,keep90,read90] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,
        hi,item,width,Nat.add_assoc,ite_eq_left h13]
  have next11 : get s100 7 = addr (lo m a) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,
        keep77,read77,keep90,read90] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,
        hi,item,width,Nat.add_assoc,ite_eq_left h13]
  have next14 : get s100 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,
        keep77,read77,keep90,read90] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,
        hi,item,width,Nat.add_assoc,ite_eq_left h13]
  have next15 : get s100 13 = addr (hi m a) := by
    simp (config := {decide := true}) only [s90,s89,s88,s77,s76,getAluOther,getAluSame,getBranch,wordZero,r9,r10,r12,r13,r14,
        keep77,read77,keep90,read90] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,
        hi,item,width,Nat.add_assoc,ite_eq_left h13]
  obtain ⟨b',t,post,res⟩ := run14 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p100 next9 next10 next11 next14 next15
  refine ⟨b',t,?_,res⟩
  rw [trace13,ite_eq_left h13]
  have path := fragmentAppend (fragmentAppend w75 (fragmentAppend w76 (fragmentAppend w77 (fragmentAppend w87
      (fragmentAppend w88 (fragmentAppend w89 w90)))))) post
  exact path

theorem run12 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0) (h11 : table m a ≤ entries m a * 4)
    {s73 : CPU} (p73 : At a.preset e b s73 73)
    (r1 : get s73 11 = addr a.query)
    (r9 : get s73 5 = addr (extent m a))
    (r10 : get s73 6 = addr (listPos m a))
    (r12 : get s73 28 = addr (base m a))
    (r14 : get s73 30 = addr (entries m a)) :
    ∃ b' t, Fragment e b s73 b' t (trace12 e m a) ∧ Outcome e m a b' t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  have dir : Directory m a := directoryOK h8 h9 h10 h11
  let s74 := aluCpu s73 29 (addr (index m a))
  obtain ⟨b74,p74,w73⟩ := loadQuery he ha (i := ⟨73,by decide⟩) p73 r1
    29 8 8 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readQuery he (d := 8) (by decide) hj) (by decide)
  have p74 : At a.preset e b74 s74 74 := p74
  have x74 : (get s74 29).toNat = (index m a) := by
    have val : get s74 29 = addr (index m a) := by
      simp (config := {decide := true}) only [s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,r14] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (indexLt ..)
  have y74 : (get s74 30).toNat = (entries m a) := by
    have val : get s74 30 = addr (entries m a) := by
      simp (config := {decide := true}) only [s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,r14] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (entriesLt ..) (by decide))
  by_cases h12 : index m a < entries m a
  case neg =>
    let s106 := {s74 with pc := pcAt e 106}
    have take : ((get s74 30).toNat ≤ (get s74 29).toNat) := by rw [x74,y74];omega
    have sem : cpuStep s74 (atIns a.preset 74) = s106 := by
      change branchCpu s74 (p := (get s74 30).toNat ≤ (get s74 29).toNat) 128 = _
      unfold branchCpu
      rw [ite_eq_left take,show (128 : BitVec 13).signExtend 64 = (128 : Addr) by decide,
        displace p74.pc 128 (by decide : addr (4*74)+128 = addr (4*106))]
    obtain ⟨b106,p106,w74⟩ := liftJump (i := ⟨74,by decide⟩) (j := 106) p74
      (retireBgeu _ _ p74.core.agrees p74.core.board 29 30 128 (by decide) (Even (i := ⟨74,by decide⟩) p74)) rfl rfl sem
    let s107 := aluCpu s106 6 (addr 0)
    obtain ⟨b107,p107,w106⟩ := liftALU (i := ⟨106,by decide⟩) p106
      (retireAddi _ _ p106.core.agrees p106.core.board 6 0 0) rfl rfl 6 _ (by decide)
      (show cpuStep s106 (atIns a.preset 106) = s107 from rfl)
    have p107 : At a.preset e b107 s107 107 := p107
    let s108 := aluCpu s107 5 (addr 0)
    obtain ⟨b108,p108,w107⟩ := liftALU (i := ⟨107,by decide⟩) p107
      (retireAddi _ _ p107.core.agrees p107.core.board 5 0 0) rfl rfl 5 _ (by decide)
      (show cpuStep s107 (atIns a.preset 107) = s108 from rfl)
    have p108 : At a.preset e b108 s108 108 := p108
    refine ⟨_,s108,?_,Or.inl ⟨⟨hdr,Or.inr ⟨dir,Or.inl (Nat.le_of_not_lt h12)⟩⟩,p108,?_,?_,?_⟩⟩
    · rw [trace12,ite_eq_right h12]
      have path := (fragmentAppend w73 (fragmentAppend w74 (fragmentAppend w106 w107)))
      exact path
    · simp (config := {decide := true}) only [s108,s107,s106,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s108,s107,s106,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
    · simp (config := {decide := true}) only [s108,s107,s106,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp [position,length,total,h7,Nat.not_lt.mpr (Nat.le_of_not_lt h12),addr]
  let s75 := {s74 with pc := pcAt e 75}
  have take : ¬((get s74 30).toNat ≤ (get s74 29).toNat) := by rw [x74,y74];omega
  have sem : cpuStep s74 (atIns a.preset 74) = s75 := by
    change branchCpu s74 (p := (get s74 30).toNat ≤ (get s74 29).toNat) 128 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p74.pc]
  obtain ⟨b75,p75,w74⟩ := liftJump (i := ⟨74,by decide⟩) (j := 75) p74
    (retireBgeu _ _ p74.core.agrees p74.core.board 29 30 128 (by decide) (Even (i := ⟨74,by decide⟩) p74)) rfl rfl sem
  have next9 : get s75 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s75,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s75 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s75,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next12 : get s75 28 = addr (base m a) := by
    simp (config := {decide := true}) only [s75,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next13 : get s75 29 = addr (index m a) := by
    simp (config := {decide := true}) only [s75,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s75 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s75,s74,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run13 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 p75 next9 next10 next12 next13 next14
  refine ⟨b',t,?_,res⟩
  rw [trace12,ite_eq_left h12]
  have path := fragmentAppend (fragmentAppend w73 w74) post
  exact path

theorem run11 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a) (h10 : entries m a ≠ 0)
    {s71 : CPU} (p71 : At a.preset e b s71 71)
    (r1 : get s71 11 = addr a.query)
    (r9 : get s71 5 = addr (extent m a))
    (r10 : get s71 6 = addr (listPos m a))
    (r11 : get s71 7 = addr (table m a))
    (r12 : get s71 28 = addr (base m a))
    (r14 : get s71 30 = addr (entries m a)) :
    ∃ b' t, Fragment e b s71 b' t (trace11 e m a) ∧ Outcome e m a b' t := by
  let s72 := aluCpu s71 29 (get s71 30 <<< (2:Nat))
  obtain ⟨b72,p72,w71⟩ := liftALU (i := ⟨71,by decide⟩) p71
    (retireSll _ _ p71.core.agrees p71.core.board 29 30 2) rfl rfl 29 _ (by decide)
    (show cpuStep s71 (atIns a.preset 71) = s72 from rfl)
  have p72 : At a.preset e b72 s72 72 := p72
  have x72 : (get s72 29).toNat = (entries m a * 4) := by
    have val : get s72 29 = addr (entries m a * 4) := by
      simp (config := {decide := true}) only [s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,r14]
      exact mulFour (Nat.lt_trans (entriesLt ..) (by decide))
    rw [val]
    exact Nat.mod_eq_of_lt (byteCountLt ..)
  have y72 : (get s72 7).toNat = (table m a) := by
    have val : get s72 7 = addr (table m a) := by
      simp (config := {decide := true}) only [s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,r14] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (tableLt ..) (by decide))
  by_cases h11 : table m a ≤ entries m a * 4
  case neg =>
    let s113 := {s72 with pc := pcAt e 113}
    have take : ((get s72 29).toNat < (get s72 7).toNat) := by rw [x72,y72];omega
    have sem : cpuStep s72 (atIns a.preset 72) = s113 := by
      change branchCpu s72 (p := (get s72 29).toNat < (get s72 7).toNat) 164 = _
      unfold branchCpu
      rw [ite_eq_left take,show (164 : BitVec 13).signExtend 64 = (164 : Addr) by decide,
        displace p72.pc 164 (by decide : addr (4*72)+164 = addr (4*113))]
    obtain ⟨b113,p113,w72⟩ := liftJump (i := ⟨72,by decide⟩) (j := 113) p72
      (retireBltu _ _ p72.core.agrees p72.core.board 29 7 164 (evenTarget (i := ⟨72,by decide⟩) p72 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject11 h7 h11,p113⟩⟩
    rw [trace11,ite_eq_right h11]
    have path := (fragmentAppend w71 w72)
    exact path
  let s73 := {s72 with pc := pcAt e 73}
  have take : ¬((get s72 29).toNat < (get s72 7).toNat) := by rw [x72,y72];omega
  have sem : cpuStep s72 (atIns a.preset 72) = s73 := by
    change branchCpu s72 (p := (get s72 29).toNat < (get s72 7).toNat) 164 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p72.pc]
  obtain ⟨b73,p73,w72⟩ := liftJump (i := ⟨72,by decide⟩) (j := 73) p72
    (retireBltu _ _ p72.core.agrees p72.core.board 29 7 164 (evenTarget (i := ⟨72,by decide⟩) p72 (by decide))) rfl rfl sem
  have next1 : get s73 11 = addr a.query := by
    simp (config := {decide := true}) only [s73,s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s73 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s73,s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s73 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s73,s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next12 : get s73 28 = addr (base m a) := by
    simp (config := {decide := true}) only [s73,s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s73 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s73,s72,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run12 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 p73 next1 next9 next10 next12 next14
  refine ⟨b',t,?_,res⟩
  rw [trace11,ite_eq_left h11]
  have path := fragmentAppend (fragmentAppend w71 w72) post
  exact path

theorem run10 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
        (h8 : 4 ≤ extent m a) (h9 : table m a ≤ extent m a)
    {s69 : CPU} (p69 : At a.preset e b s69 69)
    (r1 : get s69 11 = addr a.query)
    (r9 : get s69 5 = addr (extent m a))
    (r10 : get s69 6 = addr (listPos m a))
    (r11 : get s69 7 = addr (table m a))
    (r12 : get s69 28 = addr (base m a)) :
    ∃ b' t, Fragment e b s69 b' t (trace10 e m a) ∧ Outcome e m a b' t := by
  let s70 := aluCpu s69 30 (get s69 7 >>> (2:Nat))
  obtain ⟨b70,p70,w69⟩ := liftALU (i := ⟨69,by decide⟩) p69
    (retireSrl _ _ p69.core.agrees p69.core.board 30 7 2) rfl rfl 30 _ (by decide)
    (show cpuStep s69 (atIns a.preset 69) = s70 from rfl)
  have p70 : At a.preset e b70 s70 70 := p70
  have x70 : (get s70 30).toNat = (entries m a) := by
    have val : get s70 30 = addr (entries m a) := by
      simp (config := {decide := true}) only [s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12]
      exact quarter ..
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (entriesLt ..) (by decide))
  by_cases h10 : entries m a ≠ 0
  case neg =>
    let s113 := {s70 with pc := pcAt e 113}
    have take : (get s70 30 = get s70 0) := by rw [wordZero,← BitVec.toNat_inj,x70];change _ = 0;omega
    have sem : cpuStep s70 (atIns a.preset 70) = s113 := by
      change branchCpu s70 (p := get s70 30 = get s70 0) 172 = _
      unfold branchCpu
      rw [ite_eq_left take,show (172 : BitVec 13).signExtend 64 = (172 : Addr) by decide,
        displace p70.pc 172 (by decide : addr (4*70)+172 = addr (4*113))]
    obtain ⟨b113,p113,w70⟩ := liftJump (i := ⟨70,by decide⟩) (j := 113) p70
      (retireBeq _ _ p70.core.agrees p70.core.board 30 0 172 (by decide) (Even (i := ⟨70,by decide⟩) p70)) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject10 h7 h10,p113⟩⟩
    rw [trace10,ite_eq_right h10]
    have path := (fragmentAppend w69 w70)
    exact path
  let s71 := {s70 with pc := pcAt e 71}
  have take : ¬(get s70 30 = get s70 0) := by rw [wordZero,← BitVec.toNat_inj,x70];change _ ≠ 0;omega
  have sem : cpuStep s70 (atIns a.preset 70) = s71 := by
    change branchCpu s70 (p := get s70 30 = get s70 0) 172 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p70.pc]
  obtain ⟨b71,p71,w70⟩ := liftJump (i := ⟨70,by decide⟩) (j := 71) p70
    (retireBeq _ _ p70.core.agrees p70.core.board 30 0 172 (by decide) (Even (i := ⟨70,by decide⟩) p70)) rfl rfl sem
  have next1 : get s71 11 = addr a.query := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,
        r12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s71 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,
        r12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s71 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,
        r12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s71 7 = addr (table m a) := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,
        r12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next12 : get s71 28 = addr (base m a) := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,
        r12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s71 30 = addr (entries m a) := by
    simp (config := {decide := true}) only [s71,s70,getAluOther,getAluSame,getBranch,wordZero,r1,r9,r10,r11,r12]
    exact quarter ..
  obtain ⟨b',t,post,res⟩ := run11 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 p71 next1 next9 next10 next11 next12 next14
  refine ⟨b',t,?_,res⟩
  rw [trace10,ite_eq_left h10]
  have path := fragmentAppend (fragmentAppend w69 w70) post
  exact path

theorem run9 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0) (h8 : 4 ≤ extent m a)
    {s57 : CPU} (p57 : At a.preset e b s57 57)
    (r0 : get s57 10 = addr a.view)
    (r1 : get s57 11 = addr a.query)
    (r9 : get s57 5 = addr (extent m a))
    (r10 : get s57 6 = addr (listPos m a)) :
    ∃ b' t, Fragment e b s57 b' t (trace9 e m a) ∧ Outcome e m a b' t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s58 := aluCpu s57 28 (get s57 10 + get s57 6)
  obtain ⟨b58,p58,w57⟩ := liftALU (i := ⟨57,by decide⟩) p57
    (retireAdd _ _ p57.core.agrees p57.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s57 (atIns a.preset 57) = s58 from rfl)
  have p58 : At a.preset e b58 s58 58 := p58
  have fit58 : listPos m a+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    have := listBound he hdr
    simp only [base,width] at *
    omega
  have loc58 : get s58 28 + addr 0 = addr (a.view+(listPos m a)) := by
    simp (config := {decide := true}) only [s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero]
  obtain ⟨b68,s68,p68,read58,keep58,w58⟩ :=
    collect58 he ha p58 (listPos m a) loc58 fit58
  have x68 : (get s68 5).toNat = (extent m a) := by
    have val : get s68 5 = addr (extent m a) := by
      simp (config := {decide := true}) only [s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
          read58] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (extentLt ..)
  have y68 : (get s68 7).toNat = (table m a) := by
    have val : get s68 7 = addr (table m a) := by
      simp (config := {decide := true}) only [s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
          read58] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (tableLt ..) (by decide))
  by_cases h9 : table m a ≤ extent m a
  case neg =>
    let s113 := {s68 with pc := pcAt e 113}
    have take : ((get s68 5).toNat < (get s68 7).toNat) := by rw [x68,y68];omega
    have sem : cpuStep s68 (atIns a.preset 68) = s113 := by
      change branchCpu s68 (p := (get s68 5).toNat < (get s68 7).toNat) 180 = _
      unfold branchCpu
      rw [ite_eq_left take,show (180 : BitVec 13).signExtend 64 = (180 : Addr) by decide,
        displace p68.pc 180 (by decide : addr (4*68)+180 = addr (4*113))]
    obtain ⟨b113,p113,w68⟩ := liftJump (i := ⟨68,by decide⟩) (j := 113) p68
      (retireBltu _ _ p68.core.agrees p68.core.board 5 7 180 (evenTarget (i := ⟨68,by decide⟩) p68 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject9 h7 h9,p113⟩⟩
    rw [trace9,ite_eq_right h9]
    have path := (fragmentAppend w57 (fragmentAppend w58 w68))
    exact path
  let s69 := {s68 with pc := pcAt e 69}
  have take : ¬((get s68 5).toNat < (get s68 7).toNat) := by rw [x68,y68];omega
  have sem : cpuStep s68 (atIns a.preset 68) = s69 := by
    change branchCpu s68 (p := (get s68 5).toNat < (get s68 7).toNat) 180 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p68.pc]
  obtain ⟨b69,p69,w68⟩ := liftJump (i := ⟨68,by decide⟩) (j := 69) p68
    (retireBltu _ _ p68.core.agrees p68.core.board 5 7 180 (evenTarget (i := ⟨68,by decide⟩) p68 (by decide))) rfl rfl sem
  have next1 : get s69 11 = addr a.query := by
    simp (config := {decide := true}) only [s69,s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
        read58] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s69 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s69,s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
        read58] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s69 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s69,s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
        read58] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s69 7 = addr (table m a) := by
    simp (config := {decide := true}) only [s69,s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
        read58] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next12 : get s69 28 = addr (base m a) := by
    simp (config := {decide := true}) only [s69,s58,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep58,
        read58] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run10 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 p69 next1 next9 next10 next11 next12
  refine ⟨b',t,?_,res⟩
  rw [trace9,ite_eq_left h9]
  have path := fragmentAppend (fragmentAppend w57 (fragmentAppend w58 w68)) post
  exact path

theorem run8 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a) (h7 : extent m a ≠ 0)
    {s55 : CPU} (p55 : At a.preset e b s55 55)
    (r0 : get s55 10 = addr a.view)
    (r1 : get s55 11 = addr a.query)
    (r9 : get s55 5 = addr (extent m a))
    (r10 : get s55 6 = addr (listPos m a)) :
    ∃ b' t, Fragment e b s55 b' t (trace8 e m a) ∧ Outcome e m a b' t := by
  let s56 := aluCpu s55 7 (addr 4)
  obtain ⟨b56,p56,w55⟩ := liftALU (i := ⟨55,by decide⟩) p55
    (retireAddi _ _ p55.core.agrees p55.core.board 7 0 4) rfl rfl 7 _ (by decide)
    (show cpuStep s55 (atIns a.preset 55) = s56 from rfl)
  have p56 : At a.preset e b56 s56 56 := p56
  have x56 : (get s56 5).toNat = (extent m a) := by
    have val : get s56 5 = addr (extent m a) := by
      simp (config := {decide := true}) only [s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (extentLt ..)
  have y56 : (get s56 7).toNat = 4 := by
    have val : get s56 7 = addr 4 := by
      simp (config := {decide := true}) only [s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (by decide)
  by_cases h8 : 4 ≤ extent m a
  case neg =>
    let s113 := {s56 with pc := pcAt e 113}
    have take : ((get s56 5).toNat < (get s56 7).toNat) := by rw [x56,y56];omega
    have sem : cpuStep s56 (atIns a.preset 56) = s113 := by
      change branchCpu s56 (p := (get s56 5).toNat < (get s56 7).toNat) 228 = _
      unfold branchCpu
      rw [ite_eq_left take,show (228 : BitVec 13).signExtend 64 = (228 : Addr) by decide,
        displace p56.pc 228 (by decide : addr (4*56)+228 = addr (4*113))]
    obtain ⟨b113,p113,w56⟩ := liftJump (i := ⟨56,by decide⟩) (j := 113) p56
      (retireBltu _ _ p56.core.agrees p56.core.board 5 7 228 (evenTarget (i := ⟨56,by decide⟩) p56 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject8 h7 h8,p113⟩⟩
    rw [trace8,ite_eq_right h8]
    have path := (fragmentAppend w55 w56)
    exact path
  let s57 := {s56 with pc := pcAt e 57}
  have take : ¬((get s56 5).toNat < (get s56 7).toNat) := by rw [x56,y56];omega
  have sem : cpuStep s56 (atIns a.preset 56) = s57 := by
    change branchCpu s56 (p := (get s56 5).toNat < (get s56 7).toNat) 228 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p56.pc]
  obtain ⟨b57,p57,w56⟩ := liftJump (i := ⟨56,by decide⟩) (j := 57) p56
    (retireBltu _ _ p56.core.agrees p56.core.board 5 7 228 (evenTarget (i := ⟨56,by decide⟩) p56 (by decide))) rfl rfl sem
  have next0 : get s57 10 = addr a.view := by
    simp (config := {decide := true}) only [s57,s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s57 11 = addr a.query := by
    simp (config := {decide := true}) only [s57,s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s57 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s57,s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s57 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s57,s56,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run9 he ha h0 h1 h2 h3 h4 h5 h6 h7 h8 p57 next0 next1 next9 next10
  refine ⟨b',t,?_,res⟩
  rw [trace8,ite_eq_left h8]
  have path := fragmentAppend (fragmentAppend w55 w56) post
  exact path

theorem run7 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a) (h6 : limit m a ≤ bodyLen m a)
    {s52 : CPU} (p52 : At a.preset e b s52 52)
    (r0 : get s52 10 = addr a.view)
    (r1 : get s52 11 = addr a.query)
    (r10 : get s52 6 = addr (bodyPos m a))
    (r11 : get s52 7 = addr (limit m a))
    (r14 : get s52 30 = addr (first m a)) :
    ∃ b' t, Fragment e b s52 b' t (trace7 e m a) ∧ Outcome e m a b' t := by
  have hdr : Header m a := ⟨h0,h1,h2,h3,h4,h5,h6⟩
  let s53 := aluCpu s52 5 (get s52 7 - get s52 30)
  obtain ⟨b53,p53,w52⟩ := liftALU (i := ⟨52,by decide⟩) p52
    (retireSub _ _ p52.core.agrees p52.core.board 5 7 30) rfl rfl 5 _ (by decide)
    (show cpuStep s52 (atIns a.preset 52) = s53 from rfl)
  have p53 : At a.preset e b53 s53 53 := p53
  let s54 := aluCpu s53 6 (get s53 6 + get s53 30)
  obtain ⟨b54,p54,w53⟩ := liftALU (i := ⟨53,by decide⟩) p53
    (retireAdd _ _ p53.core.agrees p53.core.board 6 6 30) rfl rfl 6 _ (by decide)
    (show cpuStep s53 (atIns a.preset 53) = s54 from rfl)
  have p54 : At a.preset e b54 s54 54 := p54
  have x54 : (get s54 5).toNat = (extent m a) := by
    have val : get s54 5 = addr (extent m a) := by
      simp (config := {decide := true}) only [s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,r11,r14]
      exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
    rw [val]
    exact Nat.mod_eq_of_lt (extentLt ..)
  by_cases h7 : extent m a ≠ 0
  case neg =>
    let s105 := {s54 with pc := pcAt e 105}
    have take : (get s54 5 = get s54 0) := by rw [wordZero,← BitVec.toNat_inj,x54];change _ = 0;omega
    have sem : cpuStep s54 (atIns a.preset 54) = s105 := by
      change branchCpu s54 (p := get s54 5 = get s54 0) 204 = _
      unfold branchCpu
      rw [ite_eq_left take,show (204 : BitVec 13).signExtend 64 = (204 : Addr) by decide,
        displace p54.pc 204 (by decide : addr (4*54)+204 = addr (4*105))]
    obtain ⟨b105,p105,w54⟩ := liftJump (i := ⟨54,by decide⟩) (j := 105) p54
      (retireBeq _ _ p54.core.agrees p54.core.board 5 0 204 (by decide) (Even (i := ⟨54,by decide⟩) p54)) rfl rfl sem
    let s106 := aluCpu s105 30 (addr 0)
    obtain ⟨b106,p106,w105⟩ := liftALU (i := ⟨105,by decide⟩) p105
      (retireAddi _ _ p105.core.agrees p105.core.board 30 0 0) rfl rfl 30 _ (by decide)
      (show cpuStep s105 (atIns a.preset 105) = s106 from rfl)
    have p106 : At a.preset e b106 s106 106 := p106
    let s107 := aluCpu s106 6 (addr 0)
    obtain ⟨b107,p107,w106⟩ := liftALU (i := ⟨106,by decide⟩) p106
      (retireAddi _ _ p106.core.agrees p106.core.board 6 0 0) rfl rfl 6 _ (by decide)
      (show cpuStep s106 (atIns a.preset 106) = s107 from rfl)
    have p107 : At a.preset e b107 s107 107 := p107
    let s108 := aluCpu s107 5 (addr 0)
    obtain ⟨b108,p108,w107⟩ := liftALU (i := ⟨107,by decide⟩) p107
      (retireAddi _ _ p107.core.agrees p107.core.board 5 0 0) rfl rfl 5 _ (by decide)
      (show cpuStep s107 (atIns a.preset 107) = s108 from rfl)
    have p108 : At a.preset e b108 s108 108 := p108
    refine ⟨_,s108,?_,Or.inl ⟨⟨hdr,Or.inl (Decidable.of_not_not h7)⟩,p108,?_,?_,?_⟩⟩
    · rw [trace7,ite_eq_right h7]
      have path := (fragmentAppend w52 (fragmentAppend w53 (fragmentAppend w54 (fragmentAppend w105 (fragmentAppend w106 w107)))))
      exact path
    · simp (config := {decide := true}) only [s108,s107,s106,s105,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s108,s107,s106,s105,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
    · simp (config := {decide := true}) only [s108,s107,s106,s105,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,
        r11,r14] <;> simp [position,length,total,show extent m a = 0 from Decidable.of_not_not h7,addr]
  let s55 := {s54 with pc := pcAt e 55}
  have take : ¬(get s54 5 = get s54 0) := by rw [wordZero,← BitVec.toNat_inj,x54];change _ ≠ 0;omega
  have sem : cpuStep s54 (atIns a.preset 54) = s55 := by
    change branchCpu s54 (p := get s54 5 = get s54 0) 204 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p54.pc]
  obtain ⟨b55,p55,w54⟩ := liftJump (i := ⟨54,by decide⟩) (j := 55) p54
    (retireBeq _ _ p54.core.agrees p54.core.board 5 0 204 (by decide) (Even (i := ⟨54,by decide⟩) p54)) rfl rfl sem
  have next0 : get s55 10 = addr a.view := by
    simp (config := {decide := true}) only [s55,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s55 11 = addr a.query := by
    simp (config := {decide := true}) only [s55,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s55 5 = addr (extent m a) := by
    simp (config := {decide := true}) only [s55,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,r11,r14]
    exact diff (Nat.lt_trans (offsetLt ..) (by decide)) h5
  have next10 : get s55 6 = addr (listPos m a) := by
    simp (config := {decide := true}) only [s55,s54,s53,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run8 he ha h0 h1 h2 h3 h4 h5 h6 h7 p55 next0 next1 next9 next10
  refine ⟨b',t,?_,res⟩
  rw [trace7,ite_eq_left h7]
  have path := fragmentAppend (fragmentAppend w52 (fragmentAppend w53 w54)) post
  exact path

theorem run6 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
        (h4 : 216 ≤ bodyLen m a) (h5 : first m a ≤ limit m a)
    {s51 : CPU} (p51 : At a.preset e b s51 51)
    (r0 : get s51 10 = addr a.view)
    (r1 : get s51 11 = addr a.query)
    (r9 : get s51 5 = addr (bodyLen m a))
    (r10 : get s51 6 = addr (bodyPos m a))
    (r11 : get s51 7 = addr (limit m a))
    (r14 : get s51 30 = addr (first m a)) :
    ∃ b' t, Fragment e b s51 b' t (trace6 e m a) ∧ Outcome e m a b' t := by
  have x51 : (get s51 5).toNat = (bodyLen m a) := by
    have val : get s51 5 = addr (bodyLen m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,r14] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (bodyLt ..)
  have y51 : (get s51 7).toNat = (limit m a) := by
    have val : get s51 7 = addr (limit m a) := by
      simp (config := {decide := true}) only [getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,r14] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  by_cases h6 : limit m a ≤ bodyLen m a
  case neg =>
    let s113 := {s51 with pc := pcAt e 113}
    have take : ((get s51 5).toNat < (get s51 7).toNat) := by rw [x51,y51];omega
    have sem : cpuStep s51 (atIns a.preset 51) = s113 := by
      change branchCpu s51 (p := (get s51 5).toNat < (get s51 7).toNat) 248 = _
      unfold branchCpu
      rw [ite_eq_left take,show (248 : BitVec 13).signExtend 64 = (248 : Addr) by decide,
        displace p51.pc 248 (by decide : addr (4*51)+248 = addr (4*113))]
    obtain ⟨b113,p113,w51⟩ := liftJump (i := ⟨51,by decide⟩) (j := 113) p51
      (retireBltu _ _ p51.core.agrees p51.core.board 5 7 248 (evenTarget (i := ⟨51,by decide⟩) p51 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject6 h6,p113⟩⟩
    rw [trace6,ite_eq_right h6]
    have path := w51
    exact path
  let s52 := {s51 with pc := pcAt e 52}
  have take : ¬((get s51 5).toNat < (get s51 7).toNat) := by rw [x51,y51];omega
  have sem : cpuStep s51 (atIns a.preset 51) = s52 := by
    change branchCpu s51 (p := (get s51 5).toNat < (get s51 7).toNat) 248 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p51.pc]
  obtain ⟨b52,p52,w51⟩ := liftJump (i := ⟨51,by decide⟩) (j := 52) p51
    (retireBltu _ _ p51.core.agrees p51.core.board 5 7 248 (evenTarget (i := ⟨51,by decide⟩) p51 (by decide))) rfl rfl sem
  have next0 : get s52 10 = addr a.view := by
    simp (config := {decide := true}) only [s52,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s52 11 = addr a.query := by
    simp (config := {decide := true}) only [s52,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s52 6 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s52,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s52 7 = addr (limit m a) := by
    simp (config := {decide := true}) only [s52,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next14 : get s52 30 = addr (first m a) := by
    simp (config := {decide := true}) only [s52,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,
        r14] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run7 he ha h0 h1 h2 h3 h4 h5 h6 p52 next0 next1 next10 next11 next14
  refine ⟨b',t,?_,res⟩
  rw [trace6,ite_eq_left h6]
  have path := fragmentAppend w51 post
  exact path

theorem run5 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a) (h4 : 216 ≤ bodyLen m a)
    {s27 : CPU} (p27 : At a.preset e b s27 27)
    (r0 : get s27 10 = addr a.view)
    (r1 : get s27 11 = addr a.query)
    (r9 : get s27 5 = addr (bodyLen m a))
    (r10 : get s27 6 = addr (bodyPos m a)) :
    ∃ b' t, Fragment e b s27 b' t (trace5 e m a) ∧ Outcome e m a b' t := by
  let s28 := aluCpu s27 29 (addr (field m a))
  obtain ⟨b28,p28,w27⟩ := loadQuery he ha (i := ⟨27,by decide⟩) p27 r1
    29 0 0 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readQuery he (d := 0) (by decide) hj) (by decide)
  have p28 : At a.preset e b28 s28 28 := p28
  let s29 := aluCpu s28 28 (get s28 10 + get s28 6)
  obtain ⟨b29,p29,w28⟩ := liftALU (i := ⟨28,by decide⟩) p28
    (retireAdd _ _ p28.core.agrees p28.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s28 (atIns a.preset 28) = s29 from rfl)
  have p29 : At a.preset e b29 s29 29 := p29
  let s30 := aluCpu s29 28 (get s29 28 + get s29 29)
  obtain ⟨b30,p30,w29⟩ := liftALU (i := ⟨29,by decide⟩) p29
    (retireAdd _ _ p29.core.agrees p29.core.board 28 28 29) rfl rfl 28 _ (by decide)
    (show cpuStep s29 (atIns a.preset 29) = s30 from rfl)
  have p30 : At a.preset e b30 s30 30 := p30
  have fit30 : bodyPos m a+field m a+204+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    simp only [bodyPos,msgPos,rest,bodyLen] at *
    omega
  have loc30 : get s30 28 + addr 204 = addr (a.view+(bodyPos m a+field m a+204)) := by
    simp (config := {decide := true}) only [s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero]
  obtain ⟨b40,s40,p40,read30,keep30,w30⟩ :=
    collect30 he ha p30 (bodyPos m a+field m a+204) loc30 fit30
  have fit40 : bodyPos m a+field m a+208+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    simp only [bodyPos,msgPos,rest,bodyLen] at *
    omega
  have loc40 : get s40 28 + addr 208 = addr (a.view+(bodyPos m a+field m a+208)) := by
    simp (config := {decide := true}) only [s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,read30]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero]
  obtain ⟨b50,s50,p50,read40,keep40,w40⟩ :=
    collect40 he ha p40 (bodyPos m a+field m a+208) loc40 fit40
  have x50 : (get s50 7).toNat = (limit m a) := by
    have val : get s50 7 = addr (limit m a) := by
      simp (config := {decide := true}) only [s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,read30,
          keep40,read40] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  have y50 : (get s50 30).toNat = (first m a) := by
    have val : get s50 30 = addr (first m a) := by
      simp (config := {decide := true}) only [s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,read30,
          keep40,read40] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  by_cases h5 : first m a ≤ limit m a
  case neg =>
    let s113 := {s50 with pc := pcAt e 113}
    have take : ((get s50 7).toNat < (get s50 30).toNat) := by rw [x50,y50];omega
    have sem : cpuStep s50 (atIns a.preset 50) = s113 := by
      change branchCpu s50 (p := (get s50 7).toNat < (get s50 30).toNat) 252 = _
      unfold branchCpu
      rw [ite_eq_left take,show (252 : BitVec 13).signExtend 64 = (252 : Addr) by decide,
        displace p50.pc 252 (by decide : addr (4*50)+252 = addr (4*113))]
    obtain ⟨b113,p113,w50⟩ := liftJump (i := ⟨50,by decide⟩) (j := 113) p50
      (retireBltu _ _ p50.core.agrees p50.core.board 7 30 252 (evenTarget (i := ⟨50,by decide⟩) p50 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject5 h5,p113⟩⟩
    rw [trace5,ite_eq_right h5]
    have path := (fragmentAppend w27 (fragmentAppend w28 (fragmentAppend w29 (fragmentAppend w30 (fragmentAppend w40 w50)))))
    exact path
  let s51 := {s50 with pc := pcAt e 51}
  have take : ¬((get s50 7).toNat < (get s50 30).toNat) := by rw [x50,y50];omega
  have sem : cpuStep s50 (atIns a.preset 50) = s51 := by
    change branchCpu s50 (p := (get s50 7).toNat < (get s50 30).toNat) 252 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p50.pc]
  obtain ⟨b51,p51,w50⟩ := liftJump (i := ⟨50,by decide⟩) (j := 51) p50
    (retireBltu _ _ p50.core.agrees p50.core.board 7 30 252 (evenTarget (i := ⟨50,by decide⟩) p50 (by decide))) rfl rfl sem
  have next0 : get s51 10 = addr a.view := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  have next1 : get s51 11 = addr a.query := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  have next9 : get s51 5 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  have next10 : get s51 6 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  have next11 : get s51 7 = addr (limit m a) := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  have next14 : get s51 30 = addr (first m a) := by
    simp (config := {decide := true}) only [s51,s30,s29,s28,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,keep30,
        read30,keep40,read40] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,
        width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run6 he ha h0 h1 h2 h3 h4 h5 p51 next0 next1 next9 next10 next11 next14
  refine ⟨b',t,?_,res⟩
  rw [trace5,ite_eq_left h5]
  have path := fragmentAppend (fragmentAppend w27 (fragmentAppend w28 (fragmentAppend w29 (fragmentAppend w30 (fragmentAppend w40 w50))))) post
  exact path

theorem run4 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a) (h3 : inner m a ≤ rest m a)
    {s23 : CPU} (p23 : At a.preset e b s23 23)
    (r0 : get s23 10 = addr a.view)
    (r1 : get s23 11 = addr a.query)
    (r9 : get s23 5 = addr (rest m a))
    (r10 : get s23 6 = addr (msgPos m a))
    (r11 : get s23 7 = addr (inner m a)) :
    ∃ b' t, Fragment e b s23 b' t (trace4 e m a) ∧ Outcome e m a b' t := by
  let s24 := aluCpu s23 6 (get s23 6 + get s23 7)
  obtain ⟨b24,p24,w23⟩ := liftALU (i := ⟨23,by decide⟩) p23
    (retireAdd _ _ p23.core.agrees p23.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s23 (atIns a.preset 23) = s24 from rfl)
  have p24 : At a.preset e b24 s24 24 := p24
  let s25 := aluCpu s24 5 (get s24 5 - get s24 7)
  obtain ⟨b25,p25,w24⟩ := liftALU (i := ⟨24,by decide⟩) p24
    (retireSub _ _ p24.core.agrees p24.core.board 5 5 7) rfl rfl 5 _ (by decide)
    (show cpuStep s24 (atIns a.preset 24) = s25 from rfl)
  have p25 : At a.preset e b25 s25 25 := p25
  let s26 := aluCpu s25 28 (addr 216)
  obtain ⟨b26,p26,w25⟩ := liftALU (i := ⟨25,by decide⟩) p25
    (retireAddi _ _ p25.core.agrees p25.core.board 28 0 216) rfl rfl 28 _ (by decide)
    (show cpuStep s25 (atIns a.preset 25) = s26 from rfl)
  have p26 : At a.preset e b26 s26 26 := p26
  have x26 : (get s26 5).toNat = (bodyLen m a) := by
    have val : get s26 5 = addr (bodyLen m a) := by
      simp (config := {decide := true}) only [s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11]
      exact diff (restLt ..) h3
    rw [val]
    exact Nat.mod_eq_of_lt (bodyLt ..)
  have y26 : (get s26 28).toNat = 216 := by
    have val : get s26 28 = addr 216 := by
      simp (config := {decide := true}) only [s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (by decide)
  by_cases h4 : 216 ≤ bodyLen m a
  case neg =>
    let s113 := {s26 with pc := pcAt e 113}
    have take : ((get s26 5).toNat < (get s26 28).toNat) := by rw [x26,y26];omega
    have sem : cpuStep s26 (atIns a.preset 26) = s113 := by
      change branchCpu s26 (p := (get s26 5).toNat < (get s26 28).toNat) 348 = _
      unfold branchCpu
      rw [ite_eq_left take,show (348 : BitVec 13).signExtend 64 = (348 : Addr) by decide,
        displace p26.pc 348 (by decide : addr (4*26)+348 = addr (4*113))]
    obtain ⟨b113,p113,w26⟩ := liftJump (i := ⟨26,by decide⟩) (j := 113) p26
      (retireBltu _ _ p26.core.agrees p26.core.board 5 28 348 (evenTarget (i := ⟨26,by decide⟩) p26 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject4 h4,p113⟩⟩
    rw [trace4,ite_eq_right h4]
    have path := (fragmentAppend w23 (fragmentAppend w24 (fragmentAppend w25 w26)))
    exact path
  let s27 := {s26 with pc := pcAt e 27}
  have take : ¬((get s26 5).toNat < (get s26 28).toNat) := by rw [x26,y26];omega
  have sem : cpuStep s26 (atIns a.preset 26) = s27 := by
    change branchCpu s26 (p := (get s26 5).toNat < (get s26 28).toNat) 348 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p26.pc]
  obtain ⟨b27,p27,w26⟩ := liftJump (i := ⟨26,by decide⟩) (j := 27) p26
    (retireBltu _ _ p26.core.agrees p26.core.board 5 28 348 (evenTarget (i := ⟨26,by decide⟩) p26 (by decide))) rfl rfl sem
  have next0 : get s27 10 = addr a.view := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s27 11 = addr a.query := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s27 5 = addr (bodyLen m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11]
    exact diff (restLt ..) h3
  have next10 : get s27 6 = addr (bodyPos m a) := by
    simp (config := {decide := true}) only [s27,s26,s25,s24,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run5 he ha h0 h1 h2 h3 h4 p27 next0 next1 next9 next10
  refine ⟨b',t,?_,res⟩
  rw [trace4,ite_eq_left h4]
  have path := fragmentAppend (fragmentAppend w23 (fragmentAppend w24 (fragmentAppend w25 w26))) post
  exact path

theorem run3 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a) (h2 : 88 ≤ rest m a)
    {s10 : CPU} (p10 : At a.preset e b s10 10)
    (r0 : get s10 10 = addr a.view)
    (r1 : get s10 11 = addr a.query)
    (r9 : get s10 5 = addr (rest m a))
    (r10 : get s10 6 = addr (start m a))
    (r11 : get s10 7 = addr (message m a)) :
    ∃ b' t, Fragment e b s10 b' t (trace3 e m a) ∧ Outcome e m a b' t := by
  let s11 := aluCpu s10 6 (get s10 6 + get s10 7)
  obtain ⟨b11,p11,w10⟩ := liftALU (i := ⟨10,by decide⟩) p10
    (retireAdd _ _ p10.core.agrees p10.core.board 6 6 7) rfl rfl 6 _ (by decide)
    (show cpuStep s10 (atIns a.preset 10) = s11 from rfl)
  have p11 : At a.preset e b11 s11 11 := p11
  let s12 := aluCpu s11 28 (get s11 10 + get s11 6)
  obtain ⟨b12,p12,w11⟩ := liftALU (i := ⟨11,by decide⟩) p11
    (retireAdd _ _ p11.core.agrees p11.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s11 (atIns a.preset 11) = s12 from rfl)
  have p12 : At a.preset e b12 s12 12 := p12
  have fit12 : msgPos m a+80+4 ≤ size m a := by
    have := he.capacity
    have := he.selector
    simp only [bodyPos,msgPos,rest,bodyLen] at *
    omega
  have loc12 : get s12 28 + addr 80 = addr (a.view+(msgPos m a+80)) := by
    simp (config := {decide := true}) only [s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11]
    simp only [addrPlus,base,msgPos,Nat.add_assoc,Nat.add_zero]
  obtain ⟨b22,s22,p22,read12,keep12,w12⟩ :=
    collect12 he ha p12 (msgPos m a+80) loc12 fit12
  have x22 : (get s22 5).toNat = (rest m a) := by
    have val : get s22 5 = addr (rest m a) := by
      simp (config := {decide := true}) only [s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
          read12] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (restLt ..)
  have y22 : (get s22 7).toNat = (inner m a) := by
    have val : get s22 7 = addr (inner m a) := by
      simp (config := {decide := true}) only [s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
          read12] <;> simp only [inner,directory,first,limit,table,base,Nat.add_assoc]
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  by_cases h3 : inner m a ≤ rest m a
  case neg =>
    let s113 := {s22 with pc := pcAt e 113}
    have take : ((get s22 5).toNat < (get s22 7).toNat) := by rw [x22,y22];omega
    have sem : cpuStep s22 (atIns a.preset 22) = s113 := by
      change branchCpu s22 (p := (get s22 5).toNat < (get s22 7).toNat) 364 = _
      unfold branchCpu
      rw [ite_eq_left take,show (364 : BitVec 13).signExtend 64 = (364 : Addr) by decide,
        displace p22.pc 364 (by decide : addr (4*22)+364 = addr (4*113))]
    obtain ⟨b113,p113,w22⟩ := liftJump (i := ⟨22,by decide⟩) (j := 113) p22
      (retireBltu _ _ p22.core.agrees p22.core.board 5 7 364 (evenTarget (i := ⟨22,by decide⟩) p22 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject3 h3,p113⟩⟩
    rw [trace3,ite_eq_right h3]
    have path := (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 w22)))
    exact path
  let s23 := {s22 with pc := pcAt e 23}
  have take : ¬((get s22 5).toNat < (get s22 7).toNat) := by rw [x22,y22];omega
  have sem : cpuStep s22 (atIns a.preset 22) = s23 := by
    change branchCpu s22 (p := (get s22 5).toNat < (get s22 7).toNat) 364 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p22.pc]
  obtain ⟨b23,p23,w22⟩ := liftJump (i := ⟨22,by decide⟩) (j := 23) p22
    (retireBltu _ _ p22.core.agrees p22.core.board 5 7 364 (evenTarget (i := ⟨22,by decide⟩) p22 (by decide))) rfl rfl sem
  have next0 : get s23 10 = addr a.view := by
    simp (config := {decide := true}) only [s23,s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
        read12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s23 11 = addr a.query := by
    simp (config := {decide := true}) only [s23,s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
        read12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s23 5 = addr (rest m a) := by
    simp (config := {decide := true}) only [s23,s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
        read12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s23 6 = addr (msgPos m a) := by
    simp (config := {decide := true}) only [s23,s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
        read12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s23 7 = addr (inner m a) := by
    simp (config := {decide := true}) only [s23,s12,s11,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11,keep12,
        read12] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run4 he ha h0 h1 h2 h3 p23 next0 next1 next9 next10 next11
  refine ⟨b',t,?_,res⟩
  rw [trace3,ite_eq_left h3]
  have path := fragmentAppend (fragmentAppend w10 (fragmentAppend w11 (fragmentAppend w12 w22))) post
  exact path

theorem run2 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a) (h1 : message m a ≤ count m a)
    {s7 : CPU} (p7 : At a.preset e b s7 7)
    (r0 : get s7 10 = addr a.view)
    (r1 : get s7 11 = addr a.query)
    (r9 : get s7 5 = addr (count m a))
    (r10 : get s7 6 = addr (start m a))
    (r11 : get s7 7 = addr (message m a)) :
    ∃ b' t, Fragment e b s7 b' t (trace2 e m a) ∧ Outcome e m a b' t := by
  let s8 := aluCpu s7 5 (get s7 5 - get s7 7)
  obtain ⟨b8,p8,w7⟩ := liftALU (i := ⟨7,by decide⟩) p7
    (retireSub _ _ p7.core.agrees p7.core.board 5 5 7) rfl rfl 5 _ (by decide)
    (show cpuStep s7 (atIns a.preset 7) = s8 from rfl)
  have p8 : At a.preset e b8 s8 8 := p8
  let s9 := aluCpu s8 28 (addr 88)
  obtain ⟨b9,p9,w8⟩ := liftALU (i := ⟨8,by decide⟩) p8
    (retireAddi _ _ p8.core.agrees p8.core.board 28 0 88) rfl rfl 28 _ (by decide)
    (show cpuStep s8 (atIns a.preset 8) = s9 from rfl)
  have p9 : At a.preset e b9 s9 9 := p9
  have x9 : (get s9 5).toNat = (rest m a) := by
    have val : get s9 5 = addr (rest m a) := by
      simp (config := {decide := true}) only [s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11]
      exact diff (countLt ..) h1
    rw [val]
    exact Nat.mod_eq_of_lt (restLt ..)
  have y9 : (get s9 28).toNat = 88 := by
    have val : get s9 28 = addr 88 := by
      simp (config := {decide := true}) only [s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (by decide)
  by_cases h2 : 88 ≤ rest m a
  case neg =>
    let s113 := {s9 with pc := pcAt e 113}
    have take : ((get s9 5).toNat < (get s9 28).toNat) := by rw [x9,y9];omega
    have sem : cpuStep s9 (atIns a.preset 9) = s113 := by
      change branchCpu s9 (p := (get s9 5).toNat < (get s9 28).toNat) 416 = _
      unfold branchCpu
      rw [ite_eq_left take,show (416 : BitVec 13).signExtend 64 = (416 : Addr) by decide,
        displace p9.pc 416 (by decide : addr (4*9)+416 = addr (4*113))]
    obtain ⟨b113,p113,w9⟩ := liftJump (i := ⟨9,by decide⟩) (j := 113) p9
      (retireBltu _ _ p9.core.agrees p9.core.board 5 28 416 (evenTarget (i := ⟨9,by decide⟩) p9 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject2 h2,p113⟩⟩
    rw [trace2,ite_eq_right h2]
    have path := (fragmentAppend w7 (fragmentAppend w8 w9))
    exact path
  let s10 := {s9 with pc := pcAt e 10}
  have take : ¬((get s9 5).toNat < (get s9 28).toNat) := by rw [x9,y9];omega
  have sem : cpuStep s9 (atIns a.preset 9) = s10 := by
    change branchCpu s9 (p := (get s9 5).toNat < (get s9 28).toNat) 416 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p9.pc]
  obtain ⟨b10,p10,w9⟩ := liftJump (i := ⟨9,by decide⟩) (j := 10) p9
    (retireBltu _ _ p9.core.agrees p9.core.board 5 28 416 (evenTarget (i := ⟨9,by decide⟩) p9 (by decide))) rfl rfl sem
  have next0 : get s10 10 = addr a.view := by
    simp (config := {decide := true}) only [s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s10 11 = addr a.query := by
    simp (config := {decide := true}) only [s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s10 5 = addr (rest m a) := by
    simp (config := {decide := true}) only [s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,r11]
    exact diff (countLt ..) h1
  have next10 : get s10 6 = addr (start m a) := by
    simp (config := {decide := true}) only [s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s10 7 = addr (message m a) := by
    simp (config := {decide := true}) only [s10,s9,s8,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10,
        r11] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run3 he ha h0 h1 h2 p10 next0 next1 next9 next10 next11
  refine ⟨b',t,?_,res⟩
  rw [trace2,ite_eq_left h2]
  have path := fragmentAppend (fragmentAppend w7 (fragmentAppend w8 w9)) post
  exact path

theorem run1 (he : Entry m a) (ha : admitted e m a)
    (h0 : 184 ≤ count m a)
    {s4 : CPU} (p4 : At a.preset e b s4 4)
    (r0 : get s4 10 = addr a.view)
    (r1 : get s4 11 = addr a.query)
    (r9 : get s4 5 = addr (count m a))
    (r10 : get s4 6 = addr (start m a)) :
    ∃ b' t, Fragment e b s4 b' t (trace1 e m a) ∧ Outcome e m a b' t := by
  let s5 := aluCpu s4 28 (get s4 10 + get s4 6)
  obtain ⟨b5,p5,w4⟩ := liftALU (i := ⟨4,by decide⟩) p4
    (retireAdd _ _ p4.core.agrees p4.core.board 28 10 6) rfl rfl 28 _ (by decide)
    (show cpuStep s4 (atIns a.preset 4) = s5 from rfl)
  have p5 : At a.preset e b5 s5 5 := p5
  let s6 := aluCpu s5 7 (addr (message m a))
  have loc : s5.reg 28 + (0 : BitVec 12).signExtend 64 = addr (payload m a) := by
    change get s5 28 + 0#64 = _
    rw [BitVec.add_zero]
    simp (config := {decide := true}) only [s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10]
    exact addrPlus ..
  obtain ⟨b6,p6,w5⟩ := read4Step he ha (i := ⟨5,by decide⟩) p5 7 (start m a) 0 rfl loc
    (by have := he.capacity;omega) (by have := he.aligned;omega)
    (fun _ hj => readMessage he (by omega) hj) (by decide)
  have p6 : At a.preset e b6 s6 6 := p6
  have x6 : (get s6 5).toNat = (count m a) := by
    have val : get s6 5 = addr (count m a) := by
      simp (config := {decide := true}) only [s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (countLt ..)
  have y6 : (get s6 7).toNat = (message m a) := by
    have val : get s6 7 = addr (message m a) := by
      simp (config := {decide := true}) only [s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,r10] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (offsetLt ..) (by decide))
  by_cases h1 : message m a ≤ count m a
  case neg =>
    let s113 := {s6 with pc := pcAt e 113}
    have take : ((get s6 5).toNat < (get s6 7).toNat) := by rw [x6,y6];omega
    have sem : cpuStep s6 (atIns a.preset 6) = s113 := by
      change branchCpu s6 (p := (get s6 5).toNat < (get s6 7).toNat) 428 = _
      unfold branchCpu
      rw [ite_eq_left take,show (428 : BitVec 13).signExtend 64 = (428 : Addr) by decide,
        displace p6.pc 428 (by decide : addr (4*6)+428 = addr (4*113))]
    obtain ⟨b113,p113,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 113) p6
      (retireBltu _ _ p6.core.agrees p6.core.board 5 7 428 (evenTarget (i := ⟨6,by decide⟩) p6 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject1 h1,p113⟩⟩
    rw [trace1,ite_eq_right h1]
    have path := (fragmentAppend w4 (fragmentAppend w5 w6))
    exact path
  let s7 := {s6 with pc := pcAt e 7}
  have take : ¬((get s6 5).toNat < (get s6 7).toNat) := by rw [x6,y6];omega
  have sem : cpuStep s6 (atIns a.preset 6) = s7 := by
    change branchCpu s6 (p := (get s6 5).toNat < (get s6 7).toNat) 428 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p6.pc]
  obtain ⟨b7,p7,w6⟩ := liftJump (i := ⟨6,by decide⟩) (j := 7) p6
    (retireBltu _ _ p6.core.agrees p6.core.board 5 7 428 (evenTarget (i := ⟨6,by decide⟩) p6 (by decide))) rfl rfl sem
  have next0 : get s7 10 = addr a.view := by
    simp (config := {decide := true}) only [s7,s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s7 11 = addr a.query := by
    simp (config := {decide := true}) only [s7,s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s7 5 = addr (count m a) := by
    simp (config := {decide := true}) only [s7,s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s7 6 = addr (start m a) := by
    simp (config := {decide := true}) only [s7,s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next11 : get s7 7 = addr (message m a) := by
    simp (config := {decide := true}) only [s7,s6,s5,getAluOther,getAluSame,getBranch,wordZero,r0,r1,r9,
        r10] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run2 he ha h0 h1 p7 next0 next1 next9 next10 next11
  refine ⟨b',t,?_,res⟩
  rw [trace1,ite_eq_left h1]
  have path := fragmentAppend (fragmentAppend w4 (fragmentAppend w5 w6)) post
  exact path

theorem run0 (he : Entry m a) (ha : admitted e m a)

    {s0 : CPU} (p0 : At a.preset e b s0 0)
    (r0 : get s0 10 = addr a.view)
    (r1 : get s0 11 = addr a.query) :
    ∃ b' t, Fragment e b s0 b' t (trace0 e m a) ∧ Outcome e m a b' t := by
  let s1 := aluCpu s0 5 (addr (count m a))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 r0
    5 16 16 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 16) (by decide) hj) (by decide)
  have p1 : At a.preset e b1 s1 1 := p1
  let s2 := aluCpu s1 6 (addr (start m a))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 (by simp (config := {decide := true}) only [s1,getAluOther,
      getAluSame,getBranch,wordZero,r0,r1])
    6 8 8 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p2 : At a.preset e b2 s2 2 := p2
  let s3 := aluCpu s2 7 (addr 184)
  obtain ⟨b3,p3,w2⟩ := liftALU (i := ⟨2,by decide⟩) p2
    (retireAddi _ _ p2.core.agrees p2.core.board 7 0 184) rfl rfl 7 _ (by decide)
    (show cpuStep s2 (atIns a.preset 2) = s3 from rfl)
  have p3 : At a.preset e b3 s3 3 := p3
  have x3 : (get s3 5).toNat = (count m a) := by
    have val : get s3 5 = addr (count m a) := by
      simp (config := {decide := true}) only [s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,r1] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (countLt ..)
  have y3 : (get s3 7).toNat = 184 := by
    have val : get s3 7 = addr 184 := by
      simp (config := {decide := true}) only [s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,r1] <;> rfl
    rw [val]
    exact Nat.mod_eq_of_lt (by decide)
  by_cases h0 : 184 ≤ count m a
  case neg =>
    let s113 := {s3 with pc := pcAt e 113}
    have take : ((get s3 5).toNat < (get s3 7).toNat) := by rw [x3,y3];omega
    have sem : cpuStep s3 (atIns a.preset 3) = s113 := by
      change branchCpu s3 (p := (get s3 5).toNat < (get s3 7).toNat) 440 = _
      unfold branchCpu
      rw [ite_eq_left take,show (440 : BitVec 13).signExtend 64 = (440 : Addr) by decide,
        displace p3.pc 440 (by decide : addr (4*3)+440 = addr (4*113))]
    obtain ⟨b113,p113,w3⟩ := liftJump (i := ⟨3,by decide⟩) (j := 113) p3
      (retireBltu _ _ p3.core.agrees p3.core.board 5 7 440 (evenTarget (i := ⟨3,by decide⟩) p3 (by decide))) rfl rfl sem
    refine ⟨_,s113,?_,Or.inr ⟨reject0 h0,p113⟩⟩
    rw [trace0,ite_eq_right h0]
    have path := (fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 w3)))
    exact path
  let s4 := {s3 with pc := pcAt e 4}
  have take : ¬((get s3 5).toNat < (get s3 7).toNat) := by rw [x3,y3];omega
  have sem : cpuStep s3 (atIns a.preset 3) = s4 := by
    change branchCpu s3 (p := (get s3 5).toNat < (get s3 7).toNat) 440 = _
    unfold branchCpu
    rw [ite_eq_right take,increment p3.pc]
  obtain ⟨b4,p4,w3⟩ := liftJump (i := ⟨3,by decide⟩) (j := 4) p3
    (retireBltu _ _ p3.core.agrees p3.core.board 5 7 440 (evenTarget (i := ⟨3,by decide⟩) p3 (by decide))) rfl rfl sem
  have next0 : get s4 10 = addr a.view := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,
        r1] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next1 : get s4 11 = addr a.query := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,
        r1] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next9 : get s4 5 = addr (count m a) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,
        r1] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  have next10 : get s4 6 = addr (start m a) := by
    simp (config := {decide := true}) only [s4,s3,s2,s1,getAluOther,getAluSame,getBranch,wordZero,r0,
        r1] <;> simp only [addrPlus,msgPos,bodyPos,listPos,base,inner,directory,limit,first,table,lo,hi,item,width,Nat.add_assoc]
  obtain ⟨b',t,post,res⟩ := run1 he ha h0 p4 next0 next1 next9 next10
  refine ⟨b',t,?_,res⟩
  rw [trace0,ite_eq_left h0]
  have path := fragmentAppend (fragmentAppend w0 (fragmentAppend w1 (fragmentAppend w2 w3))) post
  exact path

theorem prepare (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, Fragment e e.sail e.cpu n t (prefixTrace e ref a) ∧
      ((Valid ref a ∧ At a.preset e n t 108 ∧ get t 30 = addr (total ref a) ∧ get t 6 = addr (position ref a) ∧ get t 5 = addr (length ref a)) ∨
       (¬ Valid ref a ∧ At a.preset e n t 113)) := by
  let s0 := e.cpu
  have p0 : At a.preset e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList])
  exact run0 he ha p0 ptr (ha.2.1.argRegs 1 (by simp [argsList]))

end Lantern.Proofs.RISCV64.lantern_node_body_item
