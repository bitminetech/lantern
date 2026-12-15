import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Read

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint256

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint256 Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint256


open EthLib.Base.ByteOrder

def roundEvents (e : Env) (a : Args) (j : Nat) :=
  [readEvent e 16 (a.view+j),byteEvent e 17 (port a j),
    quietEvent e 18,quietEvent e 19,quietEvent e 20,quietEvent e 21,quietEvent e 22,quietEvent e 23]

theorem oneRound (he : Entry ref a) (ha : admitted e ref a)
    (pos : At e b s 16) {j k b0 : Nat} (hj : j+k < 32)
    (input : get s 29 = addr (a.view+j)) (len : get s 30 = addr (k+1))
    (tag0 : get s 6 = addr b0) (count : get s 7 = addr (cursor j))
    (ptr : get s 28 = addr (port a j)) (fr : Framed ref a s.mem) :
    ∃ n t, At e n t (if k = 0 then 24 else 16) ∧
      get t 29 = addr (a.view+(j+1)) ∧ get t 30 = addr k ∧
      get t 6 = addr (b0+1) ∧ get t 7 = addr (cursor (j+1)) ∧
      get t 28 = addr (port a (j+1)) ∧
      ByteStore s.mem t.mem (port a j) (UInt8.ofNat (value ref a / 256^j)) ∧
      Fragment e b s n t (roundEvents e a j) := by
  have hz : addr k = 0 ↔ k = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have plus : addr b0 + 1 = addr (b0+1) := (BitVec.ofNat_add ..).symm
  have inc : addr (a.view+j)+1 = addr (a.view+(j+1)) := by
    rw [← Nat.add_assoc];exact (BitVec.ofNat_add ..).symm
  have dec : addr (k+1)-1 = addr k := by
    rw [show addr (k+1) = addr k+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
  have eq : UInt8.ofNat (digit (value ref a) j) = UInt8.ofNat (value ref a / 256^j) := by
    apply UInt8.toNat_inj.mp
    simp [digit]
  rw [← eq]
  obtain ⟨b1,p1,w0⟩ := takeByte (i := ⟨16,by decide⟩) he ha pos rfl (by omega) input fr
  let s1 := aluCpu s 5 (addr (digit (value ref a) j))
  obtain ⟨b2,s2,p2,regs,st,w1⟩ := saveByte (i := ⟨17,by decide⟩) (j := j) (v := digit (value ref a) j) he ha p1 5 rfl (by omega) ptr rfl
  have ptr2 : get s2 28 = addr (port a j) := (regs 28).trans ptr
  have count2 : get s2 7 = addr (cursor j) := (regs 7).trans count
  have tag02 : get s2 6 = addr b0 := (regs 6).trans tag0
  have input2 : get s2 29 = addr (a.view+j) := (regs 29).trans input
  have len2 : get s2 30 = addr (k+1) := (regs 30).trans len
  let s3 := aluCpu s2 28 (addr (port a (j+1)))
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨18,by decide⟩) p2 28 28 4095 rfl (by decide)
    (addr (port a (j+1))) (by rw [ptr2,← portNext a (by omega : j < 32),BitVec.sub_eq_add_neg];rfl)
  let s4 := aluCpu s3 7 (addr (cursor (j+1)))
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨19,by decide⟩) p3 7 7 1 rfl (by decide)
    (addr (cursor (j+1))) (by rw [show get s3 7 = get s2 7 from rfl,count2,← cursorNext j];rfl)
  let s5 := aluCpu s4 6 (addr (b0+1))
  obtain ⟨b5,p5,w4⟩ := addImm (i := ⟨20,by decide⟩) p4 6 6 1 rfl (by decide)
    (addr (b0+1)) (by rw [show get s4 6 = get s2 6 from rfl,tag02,← plus];rfl)
  let s6 := aluCpu s5 29 (addr (a.view+(j+1)))
  obtain ⟨b6,p6,w5⟩ := addImm (i := ⟨21,by decide⟩) p5 29 29 1 rfl (by decide)
    (addr (a.view+(j+1))) (by rw [show get s5 29 = get s2 29 from rfl,input2,← inc];rfl)
  let s7 := aluCpu s6 30 (addr k)
  obtain ⟨b7,p7,w6⟩ := addImm (i := ⟨22,by decide⟩) p6 30 30 4095 rfl (by decide)
    (addr k) (by rw [show get s6 30 = get s2 30 from rfl,len2,← dec,BitVec.sub_eq_add_neg];rfl)
  have branchOk := retireBne _ _ p7.core.agrees p7.core.board 30 0 8164 (by decide)
    (Even (i := ⟨23,by decide⟩) p7)
  have sem : cpuStep s7 (atIns 23) =
      {s7 with pc := pcAt e (if k = 0 then 24 else 16)} := by
    change {s7 with pc := if addr k ≠ 0 then s7.pc + (8164#13).signExtend 64
      else (cpuAdvance s7 4).pc} = _
    have back : s7.pc + (8164#13).signExtend 64 = pcAt e 16 := displace p7.pc _ (by decide)
    have ahead : (cpuAdvance s7 4).pc = pcAt e 24 := increment p7.pc
    by_cases h : k = 0 <;> simp only [back,ahead,ne_eq,hz,h,ite_true,ite_false,not_true_eq_false,not_false_eq_true,show addr 0 = 0 from rfl,not_true]
  obtain ⟨n,p8,w7⟩ := liftJump (i := ⟨23,by decide⟩) p7 branchOk rfl rfl sem
  exact ⟨n,_,p8,rfl,rfl,rfl,rfl,rfl,st,
    fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint256
