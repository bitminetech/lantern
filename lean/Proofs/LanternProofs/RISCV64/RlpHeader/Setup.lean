import LanternProofs.RlpHeaderStores
import LanternProofs.RISCV64.RlpHeader.Spread

namespace Lantern.Proofs.RISCV64.RlpHeader

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.RlpHeader


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) (v : Nat) :=
  [readEvent e 0 a.view,readEvent e 1 (a.view+8),quietEvent e 2,quietEvent e 3,quietEvent e 4,
    quietEvent e 5] ++ if v < 56 then [quietEvent e 6,quietEvent e 7] else [quietEvent e 8]

theorem setup (he : Entry ref a) (ha : admitted forward e ref a) :
    ∃ n t, At forward e n t (if len ref a < 56 then 15 else 9) ∧
      get t 5 = addr (len ref a) ∧
      get t 6 = addr (base ref a + (if len ref a < 56 then len ref a else 55)) ∧
      get t 7 = addr (cursor forward 0) ∧ get t 28 = addr (port a 0) ∧
      Framed ref a t.mem ∧
      Fragment e e.sail e.cpu n t (initialEvents e a (len ref a)) := by
  let s0 := e.cpu
  have p0 : At forward e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := aluCpu s0 5 (addr (len ref a))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 rfl (ptr)
    5 0 0 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p1 : At forward e b1 s1 1 := p1
  let s2 := aluCpu s1 6 (addr (base ref a))
  obtain ⟨b2,p2,w1⟩ := loadWord he ha (i := ⟨1,by decide⟩) p1 rfl (by simp (config := {decide := true}) only [s1,getAluOther,getAluSame,getBranch,wordZero,ptr])
    6 8 8 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p2 : At forward e b2 s2 2 := p2
  let s3 := aluCpu s2 7 (addr (cursor forward 0))
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 7 0 (if forward then 1 else 23) rfl
    (by decide) (addr (cursor forward 0)) (by cases forward <;> rfl)
  let s4 := aluCpu s3 28 (addr (port a 0))
  have out : get s3 11 = addr a.out := ha.2.1.argRegs 1 (by simp [argsList])
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 28 11 23 rfl (by decide)
    (addr (port a 0)) (by rw [out];exact (BitVec.ofNat_add ..).symm)
  let s5 := aluCpu s4 29 (addr 56)
  obtain ⟨b5,p5,w4⟩ := addImm (i := ⟨4,by decide⟩) p4 29 0 56 rfl (by decide) (addr 56) rfl
  have r5 := retireBgeu _ _ p5.core.agrees p5.core.board 5 29 12 (by decide)
    (Even (i := ⟨5,by decide⟩) p5)
  have h5 : (get s5 29).toNat ≤ (get s5 5).toNat ↔ 56 ≤ len ref a := by
    change 56 ≤ (addr (len ref a)).toNat ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lenLt ref a)]
  have ev : cpuStep s5 (atIns forward 5) =
      {s5 with pc := if 56 ≤ len ref a then pcAt e 8 else pcAt e 6} := by
    change branchCpu s5 (p := (get s5 29).toNat ≤ (get s5 5).toNat) 12 = _
    unfold branchCpu
    have back : s5.pc + (12:BitVec 13).signExtend 64 = pcAt e 8 := displace p5.pc _ (by decide)
    have ahead : (cpuAdvance s5 4).pc = pcAt e 6 := increment p5.pc
    simp only [h5,back,ahead]
  unfold initialEvents
  by_cases h : len ref a < 56
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    rw [ite_eq_right (Nat.not_le.mpr h)] at ev
    let s6 := {s5 with pc := pcAt e 6}
    obtain ⟨b6,p6,w5⟩ := liftJump (i := ⟨5,by decide⟩) p5 r5 rfl rfl ev
    let s7 := aluCpu s6 6 (addr (base ref a) + addr (len ref a))
    obtain ⟨b7,p7,w6⟩ := liftALU (i := ⟨6,by decide⟩) p6
      (retireAdd _ _ p6.core.agrees p6.core.board 6 6 5) rfl rfl 6 _ (by decide)
      (show cpuStep s6 (atIns forward 6) = s7 from rfl)
    have ev7 : cpuStep s7 (atIns forward 7) = {s7 with pc := pcAt e 15} := by
      change branchCpu s7 (p := get s7 0 = get s7 0) 32 = _
      unfold branchCpu
      rw [ite_eq_left rfl,displace (s := s7) (i := 7) (j := 15) p7.pc ((32:BitVec 13).signExtend 64) (by decide)]
    obtain ⟨n,p15,w7⟩ := liftJump (i := ⟨7,by decide⟩) p7
      (retireBeq _ _ p7.core.agrees p7.core.board 0 0 32 (by decide) (Even (i := ⟨7,by decide⟩) p7)) rfl rfl ev7
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w6) w7
    exact ⟨n,_,p15,rfl,(BitVec.ofNat_add ..).symm,rfl,rfl,
      fun q _ => ha.2.1.memory q,walked⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    rw [ite_eq_left (Nat.le_of_not_gt h)] at ev
    obtain ⟨b8,p8,w5⟩ := liftJump (i := ⟨5,by decide⟩) p5 r5 rfl rfl ev
    obtain ⟨n,p9,w8⟩ := addImm (i := ⟨8,by decide⟩) p8 6 6 55 rfl (by decide)
      (addr (base ref a) + addr 55) rfl
    have walked := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend (w0) w1) w2) w3) w4) w5) w8
    exact ⟨n,_,p9,rfl,(BitVec.ofNat_add ..).symm,rfl,rfl,
      fun q _ => ha.2.1.memory q,walked⟩

end Lantern.Proofs.RISCV64.RlpHeader
