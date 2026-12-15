import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.RlpUint256Stores
import LanternProofs.X86_64.lantern_rlp_uint256.Read

namespace Lantern.Proofs.X86_64.lantern_rlp_uint256

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint256
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def roundRows : List Nat := [79,83,85,89,93,97,101,105]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 79) {j k b0 : Nat} (hj : j+k < 32)
    (input : get s .r9 = addr (a.view+j)) (len : get s .r10 = addr (k+1))
    (tag0 : get s .rdx = addr b0) (count : get s .r8 = addr (cursor j))
    (ptr : get s .rcx = addr (port a j)) (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if k = 0 then 107 else 79) ∧
      get t .r9 = addr (a.view+(j+1)) ∧ get t .r10 = addr k ∧
      get t .rdx = addr (b0+1) ∧ get t .r8 = addr (cursor (j+1)) ∧
      get t .rcx = addr (port a (j+1)) ∧
      ByteStore s.mem.read t.mem.read (port a j) (UInt8.ofNat (value m a / 256^j)) ∧
      Fragment e s t roundRows [readAt a j,byteAccess (port a j)] := by
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  have eq : UInt8.ofNat (digit (value m a) j) = UInt8.ofNat (value m a / 256^j) := by
    apply UInt8.toNat_inj.mp
    simp [digit]
  rw [← eq]
  obtain ⟨p1,w0⟩ := takeByte he ha pos rfl (by decide) (by omega) input fr
  let s1 := next (put s .rax (addr (digit (value m a) j))) 4
  obtain ⟨s2,p2,regs,st,w1⟩ := saveByte (j := j) (v := digit (value m a) j) he ha p1 .rax rfl (by decide) (by omega) ptr rfl fr
  have ptr2 : get s2 .rcx = addr (port a j) := (regs .rcx).trans ptr
  have count2 : get s2 .r8 = addr (cursor j) := (regs .r8).trans count
  have tag02 : get s2 .rdx = addr b0 := (regs .rdx).trans tag0
  have input2 : get s2 .r9 = addr (a.view+j) := (regs .r9).trans input
  have len2 : get s2 .r10 = addr (k+1) := (regs .r10).trans len
  let s3 := subResult s2 .rcx 1 4
  have p3 : At e s3 89 := p2.sub (d := .rcx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w2 := single (acs := []) (i := binImm .sub .rcx 1) ha p2 rfl (by decide)
    (show step (binImm .sub .rcx 1) s2 = s3 from subImmStep _ _ _ p2.frame.live) rfl ⟨rfl,rfl⟩
  have v3 : get s3 .rcx = addr (port a (j+1)) := by
    rw [show get s3 .rcx = get s2 .rcx - 1 from rfl,ptr2,portNext a (by omega : j < 32)]
  let s4 := addResult s3 .r8 1 4
  have p4 : At e s4 93 := p3.add (d := .r8) (by simp [kept,sysvCalleeSaved]) 1 4
  have w3 := single (acs := []) (i := binImm .add .r8 1) ha p3 rfl (by decide)
    (show step (binImm .add .r8 1) s3 = s4 from addImmStep _ _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  have v4 : get s4 .r8 = addr (cursor (j+1)) := by
    rw [show get s4 .r8 = get s3 .r8 + 1 from rfl,show get s3 .r8 = get s2 .r8 from rfl,count2,cursorNext j]
  let s5 := addResult s4 .rdx 1 4
  have p5 : At e s5 97 := p4.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) 1 4
  have w4 := single (acs := []) (i := binImm .add .rdx 1) ha p4 rfl (by decide)
    (show step (binImm .add .rdx 1) s4 = s5 from addImmStep _ _ _ p4.frame.live) rfl ⟨rfl,rfl⟩
  have v5 : get s5 .rdx = addr (b0+1) := by
    rw [show get s5 .rdx = get s4 .rdx + 1 from rfl,show get s4 .rdx = get s2 .rdx from rfl,tag02,plus]
  let s6 := addResult s5 .r9 1 4
  have p6 : At e s6 101 := p5.add (d := .r9) (by simp [kept,sysvCalleeSaved]) 1 4
  have w5 := single (acs := []) (i := binImm .add .r9 1) ha p5 rfl (by decide)
    (show step (binImm .add .r9 1) s5 = s6 from addImmStep _ _ _ p5.frame.live) rfl ⟨rfl,rfl⟩
  have v6 : get s6 .r9 = addr (a.view+(j+1)) := by
    rw [show get s6 .r9 = get s5 .r9 + 1 from rfl,show get s5 .r9 = get s2 .r9 from rfl,input2,inc]
  let s7 := subResult s6 .r10 1 4
  have p7 : At e s7 105 := p6.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) 1 4
  have w6 := single (acs := []) (i := binImm .sub .r10 1) ha p6 rfl (by decide)
    (show step (binImm .sub .r10 1) s6 = s7 from subImmStep _ _ _ p6.frame.live) rfl ⟨rfl,rfl⟩
  have v7 : get s7 .r10 = addr k := by
    rw [show get s7 .r10 = get s6 .r10 - 1 from rfl,show get s6 .r10 = get s2 .r10 from rfl,len2,dec]
  have test : Cc.ne.eval s7.flags = true ↔ k ≠ 0 := by
    change Cc.ne.eval (Flags.sub .q (get s6 .r10) 1 s6.flags) = true ↔ _
    rw [notZeroFlag,show get s6 .r10 - 1 = addr k from v7]
    simp
    exact not_congr hz
  have jump := branchTo (c := .ne) (target := 79) ha p7 (-28) (by decide) (by decide)
  let t := {s7 with rip := e.base + addr (if k = 0 then 107 else 79)}
  have sem : step (branch .ne (-28)) s7 = t := by
    rw [jump]
    have pc : s7.rip + 2#64 = e.base + addr 107 := nextRip p7.pc 2
    by_cases h : k = 0 <;> simp [test,pc,h,t]
  have w7 := single (acs := []) (i := branch .ne (-28)) ha p7 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := (((((((w0).append w1).append w2).append w3).append w4).append w5).append w6).append w7
  exact ⟨t,p7.jump _,v6,v7,v5,v4,v3,st,all⟩

end Lantern.Proofs.X86_64.lantern_rlp_uint256
