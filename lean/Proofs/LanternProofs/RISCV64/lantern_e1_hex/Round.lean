import LanternProofs.E1HexStores
import LanternProofs.RISCV64.lantern_e1_hex.Digit

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Hex


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (ref : Lantern.Reference.Memory) (a : Args) (j : Nat) :=
  [readEvent e 5 (a.view+j),quietEvent e 6] ++ digitHigh e a (2*j) (high (octet ref a j)) ++
    [quietEvent e 12] ++ digitLow e a (2*j+1) (low (octet ref a j)) ++
    [quietEvent e 18,quietEvent e 19,quietEvent e 20]

theorem oneRound (he : Entry ref a) (ha : admitted e ref a)
    (pos : At e b s 5) {j k : Nat} (hj : j+k < a.count)
    (input : get s 29 = addr (a.view+j)) (len : get s 30 = addr (k+1))
    (ptr : get s 28 = addr (a.out+2*j)) (ten : get s 7 = 10)
    (old : Done ref a s.mem j) (fr : Framed ref a s.mem) :
    ∃ n t, At e n t (if k = 0 then 21 else 5) ∧
      get t 29 = addr (a.view+(j+1)) ∧ get t 30 = addr k ∧
      get t 28 = addr (a.out+2*(j+1)) ∧ get t 7 = 10 ∧
      Done ref a t.mem (j+1) ∧ Framed ref a t.mem ∧
      Fragment e b s n t (roundEvents e ref a j) := by
  have bound := countLt he
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  obtain ⟨b1,p1,w0⟩ := takeByte (i := ⟨5,by decide⟩) he ha pos rfl  (by omega) input fr
  let s1 := aluCpu s 5 (octet ref a j)
  let s2 := aluCpu s1 6 (high (octet ref a j))
  obtain ⟨b2,p2,w1⟩ := liftALU (i := ⟨6,by decide⟩) p1
    (retireSrl _ _ p1.core.agrees p1.core.board 6 5 4) rfl rfl 6 (high (octet ref a j)) (by decide) rfl
  obtain ⟨b3,s3,p3,o3,byte3,src3,len3,ten3,st1,fr3,w2⟩ :=
    emitHigh (k := 2*j) (v := high (octet ref a j)) he ha p2 (by omega) rfl ptr fr ten
  have byteEq : get s3 5 = octet ref a j := byte3
  let s4 := aluCpu s3 6 (low (get s3 5))
  obtain ⟨b4,p4,w3⟩ := liftALU (i := ⟨12,by decide⟩) p3
    (retireAndi _ _ p3.core.agrees p3.core.board 6 5 15) rfl rfl 6 (low (get s3 5)) (by decide) rfl
  have val4 : get s4 6 = low (octet ref a j) := congrArg low byteEq
  obtain ⟨b5,s5,p5,o5,_,src5,len5,ten5,st2,fr5,w4⟩ :=
    emitLow (k := 2*j+1) he ha p4 (by omega) val4 o3 fr3 (ten3.trans ten)
  have v5 : get s5 28 = addr (a.out+2*(j+1)) := by rw [o5,show 2*j+1+1 = 2*(j+1) by omega]
  have src : get s5 29 = addr (a.view+j) := src5.trans (src3.trans input)
  have len' : get s5 30 = addr (k+1) := len5.trans (len3.trans len)
  have done := pair he (by omega : j < a.count) old st1 st2
  let s6 := aluCpu s5 29 (addr (a.view+(j+1)))
  obtain ⟨b6,p6,w5⟩ := addImm (i := ⟨18,by decide⟩) p5 29 29 1 rfl (by decide)
    (addr (a.view+(j+1))) (by rw [src,← inc];rfl)
  let s7 := aluCpu s6 30 (addr k)
  obtain ⟨b7,p7,w6⟩ := addImm (i := ⟨19,by decide⟩) p6 30 30 4095 rfl (by decide)
    (addr k) (by rw [show get s6 30 = get s5 30 from rfl,len',← dec,BitVec.sub_eq_add_neg];rfl)
  have branchOk := retireBne _ _ p7.core.agrees p7.core.board 30 0 8132 (by decide)
    (Even (i := ⟨20,by decide⟩) p7)
  have sem : cpuStep s7 (atIns 20) =
      {s7 with pc := pcAt e (if k = 0 then 21 else 5)} := by
    change {s7 with pc := if addr k ≠ 0 then s7.pc + (8132#13).signExtend 64
      else (cpuAdvance s7 4).pc} = _
    have back : s7.pc + (8132#13).signExtend 64 = pcAt e 5 := displace p7.pc _ (by decide)
    have ahead : (cpuAdvance s7 4).pc = pcAt e 21 := increment p7.pc
    by_cases h : k = 0 <;> simp only [back,ahead,ne_eq,hz,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,show addr 0 = 0 from rfl,not_true]
  obtain ⟨n,p8,w7⟩ := liftJump (i := ⟨20,by decide⟩) p7 branchOk rfl rfl sem
  have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7
  exact ⟨n,_,p8,rfl,rfl,v5,ten5.trans (ten3.trans ten),done,fr5,by simpa only [roundEvents,List.append_assoc,List.cons_append,List.nil_append] using all⟩

end Lantern.Proofs.RISCV64.lantern_e1_hex
