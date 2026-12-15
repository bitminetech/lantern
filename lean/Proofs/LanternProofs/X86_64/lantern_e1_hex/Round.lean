import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.E1HexStores
import LanternProofs.X86_64.lantern_e1_hex.Digit

namespace Lantern.Proofs.X86_64.lantern_e1_hex

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.E1Hex
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def masked (s : Cpu) : Cpu :=
  let v := get s .rdx &&& 15
  next {put s .rdx v with
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor+1}} 4

theorem maskStep (s : Cpu) (h : Live s) : step (binImm .and .rdx 15) s = masked s := by
  rw [binImm,step_and_reg_op .q .rdx false (.imm 15) h rfl]
  simp [masked,Cpu.readOperand,getReg_q,Value.writeView,trunc_q,get]

def roundRows (m : Memory) (a : Args) (j : Nat) :=
  [15,19,22] ++ digitHigh (high (octet m a j)) ++ [46,49] ++ digitLow (low (octet m a j)) ++ [73,77,81]

def roundAccess (a : Args) (j : Nat) :=
  [readAt a j,byteAccess (a.out+2*j),byteAccess (a.out+(2*j+1))]

theorem oneRound (he : Entry m a) (ha : admitted e m a)
    (pos : At e s 15) {j k : Nat} (hj : j+k < a.count)
    (input : get s .r9 = addr (a.view+j)) (len : get s .r10 = addr (k+1))
    (ptr : get s .rcx = addr (a.out+2*j))
    (old : Done m a s.mem.read j) (fr : Framed m a s.mem.read) :
    ∃ t, At e t (if k = 0 then 83 else 15) ∧
      get t .r9 = addr (a.view+(j+1)) ∧ get t .r10 = addr k ∧
      get t .rcx = addr (a.out+2*(j+1)) ∧
      Done m a t.mem.read (j+1) ∧ Framed m a t.mem.read ∧
      Fragment e s t (roundRows m a j) (roundAccess a j) := by
  have bound := countLt he
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  obtain ⟨p1,w0⟩ := takeByte  he ha pos rfl (by decide) (by omega) input fr
  let s1 := next (put s .rax (octet m a j)) 4
  let copy := next (put s1 .rdx (get s1 .rax)) 3
  have pcopy : At e copy 22 := (p1.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have ca := single (acs := []) (i := copyReg .rdx .rax) ha p1 rfl (by decide)
    (show step (copyReg .rdx .rax) s1 = copy from movStep _ _ _ p1.frame.live) rfl ⟨rfl,rfl⟩
  let s2 := shifted copy
  have p2 : At e s2 26 := pcopy.scale
  have w1 := single (acs := []) (i := shrink) ha pcopy rfl (by decide) (scaleStep copy pcopy.frame.live) rfl ⟨rfl,rfl⟩
  obtain ⟨s3,p3,o3,byte3,src3,len3,st1,fr3,w2⟩ :=
    emitHigh (k := 2*j) (v := high (octet m a j)) he ha p2 (by omega) rfl ptr fr
  have byteEq : get s3 .rax = octet m a j := byte3
  let tmp := next (put s3 .rdx (get s3 .rax)) 3
  have ptmp : At e tmp 49 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have cb := single (acs := []) (i := copyReg .rdx .rax) ha p3 rfl (by decide)
    (show step (copyReg .rdx .rax) s3 = tmp from movStep _ _ _ p3.frame.live) rfl ⟨rfl,rfl⟩
  let s4 := masked tmp
  have p4 : At e s4 53 :=
    (((ptmp.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) (get tmp .rdx &&& 15)).flags
      (f := Flags.logic .q (get tmp .rdx &&& 15) (tmp.oracle.bits tmp.oracle.cursor) tmp.flags) rfl).oracle
        {tmp.oracle with cursor := tmp.oracle.cursor+1}).next 4
  have w3 := single (acs := []) (i := binImm .and .rdx 15) ha ptmp rfl (by decide)
    (maskStep _ ptmp.frame.live) rfl ⟨rfl,rfl⟩
  have val4 : get s4 .rdx = low (octet m a j) := congrArg low byteEq
  obtain ⟨s5,p5,o5,_,src5,len5,st2,fr5,w4⟩ :=
    emitLow (k := 2*j+1) he ha p4 (by omega) val4 o3 fr3
  have v5 : get s5 .rcx = addr (a.out+2*(j+1)) := by rw [o5,show 2*j+1+1 = 2*(j+1) by omega]
  have src : get s5 .r9 = addr (a.view+j) := src5.trans (src3.trans input)
  have len' : get s5 .r10 = addr (k+1) := len5.trans (len3.trans len)
  have done := pair he (by omega : j < a.count) old st1 st2
  let s6 := addResult s5 .r9 1 4
  have p6 : At e s6 77 := p5.add (d := .r9) (by simp [kept,sysvCalleeSaved]) 1 4
  have w5 := single (acs := []) (i := binImm .add .r9 1) ha p5 rfl (by decide)
    (show step (binImm .add .r9 1) s5 = s6 from addImmStep _ _ _ p5.frame.live) rfl ⟨rfl,rfl⟩
  have v6 : get s6 .r9 = addr (a.view+(j+1)) := by
    rw [show get s6 .r9 = get s5 .r9 + 1 from rfl,src,inc]
  let s7 := subResult s6 .r10 1 4
  have p7 : At e s7 81 := p6.sub (d := .r10) (by simp [kept,sysvCalleeSaved]) 1 4
  have w6 := single (acs := []) (i := binImm .sub .r10 1) ha p6 rfl (by decide)
    (show step (binImm .sub .r10 1) s6 = s7 from subImmStep _ _ _ p6.frame.live) rfl ⟨rfl,rfl⟩
  have v7 : get s7 .r10 = addr k := by
    rw [show get s7 .r10 = get s6 .r10 - 1 from rfl,show get s6 .r10 = get s5 .r10 from rfl,len',dec]
  have test : Cc.ne.eval s7.flags = true ↔ k ≠ 0 := by
    change Cc.ne.eval (Flags.sub .q (get s6 .r10) 1 s6.flags) = true ↔ _
    rw [notZeroFlag,show get s6 .r10 - 1 = addr k from v7]
    simp
    exact not_congr hz
  have jump := branchTo (c := .ne) (target := 15) ha p7 (-68) (by decide) (by decide)
  let t := {s7 with rip := e.base + addr (if k = 0 then 83 else 15)}
  have sem : step (branch .ne (-68)) s7 = t := by
    rw [jump]
    have pc : s7.rip + 2#64 = e.base + addr 83 := nextRip p7.pc 2
    by_cases h : k = 0 <;> simp [test,pc,h,t]
  have w7 := single (acs := []) (i := branch .ne (-68)) ha p7 rfl (by decide) sem rfl ⟨rfl,rfl⟩
  have all := (((((((((w0).append ca).append w1).append w2).append cb).append w3).append w4).append w5).append w6).append w7
  exact ⟨t,p7.jump _,v6,v7,v5,done,fr5,by simpa only [roundRows,roundAccess,List.append_assoc,List.cons_append,List.nil_append] using all⟩

end Lantern.Proofs.X86_64.lantern_e1_hex
