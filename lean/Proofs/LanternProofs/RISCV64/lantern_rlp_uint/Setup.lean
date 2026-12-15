import LanternProofs.RlpUintStores
import LanternProofs.RISCV64.lantern_rlp_uint.Spread

namespace Lantern.Proofs.RISCV64.lantern_rlp_uint

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpUint Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpUint


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [readEvent e 0 a.view,quietEvent e 1,quietEvent e 2,quietEvent e 3,quietEvent e 4,
    quietEvent e 5] ++ if v < 128 then (if v = 0 then [quietEvent e 6] else [quietEvent e 6,quietEvent e 7,quietEvent e 8]) else []

theorem setup (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At e n t (if value ref a < 128 then 15 else 9) ∧
      get t 5 = addr (value ref a) ∧
      get t 6 = addr (if value ref a < 128 then lowTag (value ref a) else 128) ∧
      get t 7 = addr (cursor 0) ∧ get t 28 = addr (port a 0) ∧
      Framed ref a t.mem ∧
      Fragment e e.sail e.cpu n t (initialEvents e a (value ref a)) := by
  let s0 := e.cpu
  have p0 : At e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList,RlpHeader.argsList])
  let s1 := aluCpu s0 5 (addr (value ref a))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 rfl (ptr)
    5 0 0 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p1 : At e b1 s1 1 := p1
  let s2 := aluCpu s1 6 (addr 128)
  obtain ⟨b2,p2,w1⟩ := addImm (i := ⟨1,by decide⟩) p1 6 0 128 rfl (by decide) (addr 128) rfl
  let s3 := aluCpu s2 7 (addr (cursor 0))
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 7 0 1 rfl
    (by decide) (addr (cursor 0)) rfl
  let s4 := aluCpu s3 28 (addr (port a 0))
  have out : get s3 11 = addr a.out := ha.2.1.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 28 11 23 rfl (by decide)
    (addr (port a 0)) (by rw [out];exact (BitVec.ofNat_add ..).symm)
  let s5 := aluCpu s4 29 (addr 128)
  obtain ⟨b5,p5,w4⟩ := addImm (i := ⟨4,by decide⟩) p4 29 0 128 rfl (by decide) (addr 128) rfl
  have r5 := retireBgeu _ _ p5.core.agrees p5.core.board 5 29 16 (by decide)
    (Even (i := ⟨5,by decide⟩) p5)
  have h5 : (get s5 29).toNat ≤ (get s5 5).toNat ↔ 128 ≤ value ref a := by
    change 128 ≤ (addr (value ref a)).toNat ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt ref a)]
  have ev : cpuStep s5 (atIns 5) =
      {s5 with pc := if 128 ≤ value ref a then pcAt e 9 else pcAt e 6} := by
    change branchCpu s5 (p := (get s5 29).toNat ≤ (get s5 5).toNat) 16 = _
    unfold branchCpu
    have back : s5.pc + (16:BitVec 13).signExtend 64 = pcAt e 9 := displace p5.pc _ (by decide)
    have ahead : (cpuAdvance s5 4).pc = pcAt e 6 := increment p5.pc
    simp only [h5,back,ahead]
  unfold initialEvents
  by_cases h : value ref a < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s6 := {s5 with pc := pcAt e 6}
    obtain ⟨b6,p6,w5⟩ := liftJump (i := ⟨5,by decide⟩) p5 r5 rfl rfl ev
    have r6 := retireBeq _ _ p6.core.agrees p6.core.board 5 0 36 (by decide) (Even (i := ⟨6,by decide⟩) p6)
    have ev6 : cpuStep s6 (atIns 6) =
        {s6 with pc := if value ref a = 0 then pcAt e 15 else pcAt e 7} := by
      change branchCpu s6 (p := get s6 5 = get s6 0) 36 = _
      have hz : get s6 5 = get s6 0 ↔ value ref a = 0 := by
        change addr (value ref a) = 0 ↔ _
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt ref a)]
        rfl
      unfold branchCpu
      have back : s6.pc + (36:BitVec 13).signExtend 64 = pcAt e 15 := displace p6.pc _ (by decide)
      have ahead : (cpuAdvance s6 4).pc = pcAt e 7 := increment p6.pc
      simp only [hz,back,ahead]
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5
    unfold lowTag
    by_cases z : value ref a = 0
    · rw [ite_eq_left z] at ev6
      rw [ite_eq_left z,ite_eq_left z]
      obtain ⟨n,p15,w6⟩ := liftJump (i := ⟨6,by decide⟩) p6 r6 rfl rfl ev6
      exact ⟨n,_,p15,rfl,rfl,rfl,rfl,fun q _ => ha.2.1.memory q,fragmentAppend walked w6⟩
    · rw [ite_eq_right z] at ev6
      rw [ite_eq_right z,ite_eq_right z]
      let s7 := {s6 with pc := pcAt e 7}
      obtain ⟨b7,p7,w6⟩ := liftJump (i := ⟨6,by decide⟩) p6 r6 rfl rfl ev6
      let s8 := aluCpu s7 6 (addr (value ref a))
      obtain ⟨b8,p8,w7⟩ := addImm (i := ⟨7,by decide⟩) p7 6 5 0 rfl (by decide)
        (addr (value ref a)) (by change addr (value ref a) + 0#64 = _;rw [BitVec.add_zero])
      have ev8 : cpuStep s8 (atIns 8) = {s8 with pc := pcAt e 15} := by
        change branchCpu s8 (p := get s8 0 = get s8 0) 28 = _
        unfold branchCpu
        rw [ite_eq_left rfl,displace (s := s8) (i := 8) (j := 15) p8.pc ((28:BitVec 13).signExtend 64) (by decide)]
      obtain ⟨n,p15,w8⟩ := liftJump (i := ⟨8,by decide⟩) p8
        (retireBeq _ _ p8.core.agrees p8.core.board 0 0 28 (by decide) (Even (i := ⟨8,by decide⟩) p8)) rfl rfl ev8
      exact ⟨n,_,p15,rfl,rfl,rfl,rfl,fun q _ => ha.2.1.memory q,
        by have all := fragmentAppend (fragmentAppend (fragmentAppend walked w6) w7) w8;exact all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    obtain ⟨n,p9,w5⟩ := liftJump (i := ⟨5,by decide⟩) p5 r5 rfl rfl ev
    exact ⟨n,_,p9,rfl,rfl,rfl,rfl,fun q _ => ha.2.1.memory q,
      by have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4) w5;exact all⟩

end Lantern.Proofs.RISCV64.lantern_rlp_uint
