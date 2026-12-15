import LanternProofs.RlpUint256Stores
import LanternProofs.RISCV64.lantern_rlp_uint256.Scan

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

def routeEvents (e : Env) (v : Nat) :=
  if v < 256 then [quietEvent e 11] ++
    (if v < 128 then (if v = 0 then [quietEvent e 12] else [quietEvent e 12,quietEvent e 13,quietEvent e 14]) else []) else []

theorem route (_ha : admitted e ref a) (v : Nat) (pos : At e b s (scanPC v))
    (smallVal : v < 256 → get s 5 = addr v) (len : get s 30 = addr (width v))
    (base : get s 10 = addr a.view) (tag0 : get s 6 = 128)
    (count : get s 7 = 1) (out : get s 28 = addr (port a 0))
    (fr : Framed ref a s.mem) :
    ∃ n t, At e n t (if v < 128 then 24 else 15) ∧
      get t 30 = addr (width v) ∧ get t 10 = addr a.view ∧
      get t 6 = addr (if v < 128 then lowTag v else 128) ∧ get t 7 = 1 ∧
      get t 28 = addr (port a 0) ∧ Framed ref a t.mem ∧
      Fragment e b s n t (routeEvents e v) := by
  unfold scanPC at pos
  unfold routeEvents
  by_cases small : v < 256
  case neg =>
    have h : ¬v < 128 := by omega
    rw [ite_eq_right small] at pos ⊢
    rw [ite_eq_right h,ite_eq_right h]
    exact ⟨b,s,pos,len,base,tag0,count,out,fr,fun _ _ _ h => h⟩
  rw [ite_eq_left small] at pos ⊢
  have val := smallVal small
  have hz : get s 5 = 0 ↔ v = 0 := by
    rw [val,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have r0 := retireBgeu _ _ pos.core.agrees pos.core.board 5 6 16 (by decide) (Even (i := ⟨11,by decide⟩) pos)
  have ev : cpuStep s (atIns 11) = {s with pc := if 128 ≤ v then pcAt e 15 else pcAt e 12} := by
    change branchCpu s (p := (get s 6).toNat ≤ (get s 5).toNat) 16 = _
    unfold branchCpu
    have back : s.pc + (16:BitVec 13).signExtend 64 = pcAt e 15 := displace pos.pc _ (by decide)
    have ahead : (cpuAdvance s 4).pc = pcAt e 12 := increment pos.pc
    rw [back,ahead,tag0,val,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  by_cases h : v < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s1 := {s with pc := pcAt e 12}
    obtain ⟨n1,p1,w0⟩ := liftJump (i := ⟨11,by decide⟩) pos r0 rfl rfl ev
    have r1 := retireBeq _ _ p1.core.agrees p1.core.board 5 0 48 (by decide) (Even (i := ⟨12,by decide⟩) p1)
    have ev1 : cpuStep s1 (atIns 12) = {s1 with pc := if v = 0 then pcAt e 24 else pcAt e 13} := by
      change branchCpu s1 (p := get s 5 = 0) 48 = _
      unfold branchCpu
      have back : s1.pc + (48:BitVec 13).signExtend 64 = pcAt e 24 := displace p1.pc _ (by decide)
      have ahead : (cpuAdvance s1 4).pc = pcAt e 13 := increment p1.pc
      simp only [hz,back,ahead]
    unfold lowTag
    by_cases z : v = 0
    · rw [ite_eq_left z] at ev1
      rw [ite_eq_left z,ite_eq_left z]
      obtain ⟨n,p2,w1⟩ := liftJump (i := ⟨12,by decide⟩) p1 r1 rfl rfl ev1
      exact ⟨n,_,p2,len,base,tag0,count,out,fr,fragmentAppend w0 w1⟩
    · rw [ite_eq_right z] at ev1
      rw [ite_eq_right z,ite_eq_right z]
      let s2 := {s1 with pc := pcAt e 13}
      obtain ⟨n2,p2,w1⟩ := liftJump (i := ⟨12,by decide⟩) p1 r1 rfl rfl ev1
      let s3 := aluCpu s2 6 (addr v)
      obtain ⟨n3,p3,w2⟩ := addImm (i := ⟨13,by decide⟩) p2 6 5 0 rfl (by decide)
        (addr v) (by change get s 5 + 0#64 = _;rw [val,BitVec.add_zero])
      have ev3 : cpuStep s3 (atIns 14) = {s3 with pc := pcAt e 24} := by
        change branchCpu s3 (p := get s3 0 = get s3 0) 40 = _
        unfold branchCpu
        rw [ite_eq_left rfl,displace (s := s3) (i := 14) (j := 24) p3.pc ((40:BitVec 13).signExtend 64) (by decide)]
      obtain ⟨n,p4,w3⟩ := liftJump (i := ⟨14,by decide⟩) p3
        (retireBeq _ _ p3.core.agrees p3.core.board 0 0 40 (by decide) (Even (i := ⟨14,by decide⟩) p3)) rfl rfl ev3
      have all := fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3
      exact ⟨n,_,p4,len,base,rfl,count,out,fr,all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    obtain ⟨n,p1,w0⟩ := liftJump (i := ⟨11,by decide⟩) pos r0 rfl rfl ev
    exact ⟨n,_,p1,len,base,tag0,count,out,fr,w0⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint256
