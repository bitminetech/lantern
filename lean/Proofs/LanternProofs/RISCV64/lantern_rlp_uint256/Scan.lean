import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Spread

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

def scanPC (v : Nat) := if v < 256 then 11 else 15
def width (v : Nat) := if v < 256 then 1 else byteLength v

def scanEvents (e : Env) (a : Args) (v : Nat) : Nat → List Event
  | 0 => [readEvent e 5 a.view,quietEvent e 6]
  | j+1 => [readEvent e 5 (a.view+(j+1)),quietEvent e 6,quietEvent e 7] ++
    if v < 256^(j+1) then [quietEvent e 8,quietEvent e 9,quietEvent e 10] ++ scanEvents e a v j else []

theorem scan (he : Entry ref a) (ha : admitted e ref a) (v : Nat) (hv : value ref a = v)
    (j : Nat) (hj : j < 32) (bound : v < 256^(j+1))
    (pos : At e b s 5) (input : get s 29 = addr (a.view+j)) (len : get s 30 = addr (j+1))
    (base : get s 10 = addr a.view) (tag0 : get s 6 = 128)
    (count : get s 7 = 1) (out : get s 28 = addr (port a 0))
    (fr : Framed ref a s.mem) :
    ∃ n t, At e n t (scanPC v) ∧
      (v < 256 → get t 5 = addr v) ∧ get t 30 = addr (width v) ∧
      get t 10 = addr a.view ∧ get t 6 = 128 ∧ get t 7 = 1 ∧ get t 28 = addr (port a 0) ∧
      Framed ref a t.mem ∧ Fragment e b s n t (scanEvents e a v j) := by
  induction j generalizing b s with
  | zero =>
    obtain ⟨n1,p1,w0⟩ := takeByte (i := ⟨5,by decide⟩) he ha pos rfl hj input fr
    let s1 := aluCpu s 5 (addr (digit (value ref a) (0)))
    have small : v < 256 := bound
    have d : digit (value ref a) 0 = v := by rw [hv,top bound];simp
    have eq : addr (0+1) = 1 := rfl
    have r1 := retireBeq _ _ p1.core.agrees p1.core.board 30 7 20 (by decide) (Even (i := ⟨6,by decide⟩) p1)
    have ev : cpuStep s1 (atIns 6) = {s1 with pc := pcAt e 11} := by
      change branchCpu s1 (p := get s 30 = get s 7) 20 = _
      unfold branchCpu
      rw [len,count,ite_eq_left eq,displace (s := s1) (i := 6) (j := 11) p1.pc ((20:BitVec 13).signExtend 64) (by decide)]
    obtain ⟨n2,p2,w1⟩ := liftJump (i := ⟨6,by decide⟩) p1 r1 rfl rfl ev
    rw [scanPC,width,ite_eq_left small,ite_eq_left small,scanEvents]
    exact ⟨n2,_,p2,fun _ => congrArg addr d,len,base,tag0,count,out,fr,fragmentAppend w0 w1⟩
  | succ j ih =>
    obtain ⟨n1,p1,w0⟩ := takeByte (i := ⟨5,by decide⟩) he ha pos rfl hj input fr
    let s1 := aluCpu s 5 (addr (digit (value ref a) (j+1)))
    have eq : addr (j+1+1) ≠ 1 := by
      intro h
      have hb := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hb
      change _ = 1 at hb
      omega
    have r1 := retireBeq _ _ p1.core.agrees p1.core.board 30 7 20 (by decide) (Even (i := ⟨6,by decide⟩) p1)
    have ev : cpuStep s1 (atIns 6) = {s1 with pc := pcAt e 7} := by
      change branchCpu s1 (p := get s 30 = get s 7) 20 = _
      unfold branchCpu
      rw [len,count,ite_eq_right eq,increment (s := s1) (i := 6) p1.pc]
    obtain ⟨n2,p2,w1⟩ := liftJump (i := ⟨6,by decide⟩) p1 r1 rfl rfl ev
    let s2 := {s1 with pc := pcAt e 7}
    have hz : get s2 5 = get s2 0 ↔ v < 256^(j+1) := by
      change addr (digit (value ref a) (j+1)) = 0 ↔ _
      rw [hv,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := digitLt v (j+1);omega)]
      exact digitZero bound
    have r2 := retireBne _ _ p2.core.agrees p2.core.board 5 0 32 (by decide) (Even (i := ⟨7,by decide⟩) p2)
    have ev2 : cpuStep s2 (atIns 7) = {s2 with pc := if v < 256^(j+1) then pcAt e 8 else pcAt e 15} := by
      change branchCpu s2 (p := get s2 5 ≠ get s2 0) 32 = _
      unfold branchCpu
      have back : s2.pc + (32:BitVec 13).signExtend 64 = pcAt e 15 := displace p2.pc _ (by decide)
      have ahead : (cpuAdvance s2 4).pc = pcAt e 8 := increment p2.pc
      by_cases z : v < 256^(j+1) <;> simp only [ne_eq,hz,z,back,ahead,ite_true,ite_false,not_true_eq_false,not_false_eq_true]
    rw [scanEvents]
    by_cases z : v < 256^(j+1)
    · have dec1 : addr (a.view+(j+1))-1 = addr (a.view+j) := by
        rw [← Nat.add_assoc,show addr (a.view+j+1) = addr (a.view+j)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      have dec2 : addr (j+1+1)-1 = addr (j+1) := by
        rw [show addr (j+1+1) = addr (j+1)+1 from BitVec.ofNat_add ..,BitVec.add_sub_cancel]
      rw [ite_eq_left z] at ev2 ⊢
      obtain ⟨n3,p3,w2⟩ := liftJump (i := ⟨7,by decide⟩) p2 r2 rfl rfl ev2
      let s3 := {s2 with pc := pcAt e 8}
      let s4 := aluCpu s3 29 (addr (a.view+j))
      obtain ⟨n4,p4,w3⟩ := addImm (i := ⟨8,by decide⟩) p3 29 29 4095 rfl (by decide)
        (addr (a.view+j)) (by change get s 29 + _ = _;rw [input,← dec1,BitVec.sub_eq_add_neg];rfl)
      let s5 := aluCpu s4 30 (addr (j+1))
      obtain ⟨n5,p5,w4⟩ := addImm (i := ⟨9,by decide⟩) p4 30 30 4095 rfl (by decide)
        (addr (j+1)) (by change get s 30 + _ = _;rw [len,← dec2,BitVec.sub_eq_add_neg];rfl)
      have ev5 : cpuStep s5 (atIns 10) = {s5 with pc := pcAt e 5} := by
        change branchCpu s5 (p := get s5 0 = get s5 0) 8172 = _
        unfold branchCpu
        rw [ite_eq_left rfl,displace (s := s5) (i := 10) (j := 5) p5.pc ((8172:BitVec 13).signExtend 64) (by decide)]
      obtain ⟨n6,p6,w5⟩ := liftJump (i := ⟨10,by decide⟩) p5
        (retireBeq _ _ p5.core.agrees p5.core.board 0 0 8172 (by decide) (Even (i := ⟨10,by decide⟩) p5)) rfl rfl ev5
      obtain ⟨n,t,P,D,L,A,T,C,O,F,W⟩ := ih (by omega) z p6 rfl rfl base tag0 count out fr
      have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) W
      exact ⟨n,t,P,D,L,A,T,C,O,F,all⟩
    · have high : ¬v < 256 := by
        have h : 256^1 ≤ 256^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp only [Nat.pow_one] at h
        omega
      have w := byteLength_eq_of_bounds (Nat.le_of_not_gt z) bound
      rw [scanPC,width,ite_eq_right high,ite_eq_right high,w]
      rw [ite_eq_right z] at ev2 ⊢
      obtain ⟨n3,p3,w2⟩ := liftJump (i := ⟨7,by decide⟩) p2 r2 rfl rfl ev2
      have all := fragmentAppend (fragmentAppend w0 w1) w2
      exact ⟨n3,_,p3,fun h => (high h).elim,len,base,tag0,count,out,fr,all⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint256
