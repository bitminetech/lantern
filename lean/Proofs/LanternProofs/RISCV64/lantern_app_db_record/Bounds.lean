import LanternProofs.AppDbRecordStores
import LanternProofs.RISCV64.lantern_app_db_record.Steps

namespace Lantern.Proofs.RISCV64.lantern_app_db_record

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppDbRecord Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.AppDbRecord


def boundsEvents (e : Env) (a : Args) :=
  [readEvent e 0 (a.view+0),readEvent e 1 (a.view+8),quietEvent e 2,quietEvent e 3,quietEvent e 4]

theorem inspect (he : Entry ref a) (ha : admitted e ref a) :
    ∃ bt t, At e bt t (if a.bytes < a.stop then 17 else 5) ∧ t.mem = e.cpu.mem ∧
      get t 30 = 0 ∧ get t 5 = addr a.offset ∧ get t 6 = addr a.bytes ∧
      get t 7 = addr a.stop ∧ get t 11 = addr a.segment ∧
      Fragment e e.sail e.cpu bt t (boundsEvents e a) := by
  let s0 := e.cpu
  have p0 : At e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have view : get s0 10 = addr a.view := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := aluCpu s0 5 (addr (u64At ref (a.view+0)))
  obtain ⟨b1,p1,w0⟩ := loadWord ha (i := ⟨0,by decide⟩) p0 rfl ha.2.2.1 he.viewAligned view
    5 0 0 rfl (by decide) (by decide) (by decide) (headerFit he (by decide))
    (fun _ hj => readHeader he (d := 0) (by decide) hj) (by decide)
  have p1 : At e b1 s1 1 := p1
  let s2 := aluCpu s1 6 (addr (u64At ref (a.view+8)))
  obtain ⟨b2,p2,w1⟩ := loadWord ha (i := ⟨1,by decide⟩) p1 rfl ha.2.2.1 he.viewAligned view
    6 8 8 rfl (by decide) (by decide) (by decide) (headerFit he (by decide))
    (fun _ hj => readHeader he (d := 8) (by decide) hj) (by decide)
  have p2 : At e b2 s2 2 := p2
  let s3 := aluCpu s2 30 (0)
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 30 0 0 rfl (by decide) (0) rfl
  have p3 : At e b3 s3 3 := p3
  let s4 := aluCpu s3 7 (get s3 5 + 80)
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 7 5 80 rfl (by decide) (get s3 5 + 80) rfl
  have p4 : At e b4 s4 4 := p4
  have off : get s4 5 = addr a.offset := congrArg addr he.off
  have left : get s4 6 = addr a.bytes := congrArg addr he.size
  have right : get s4 7 = addr a.stop := by
    change get s4 5 + 80 = _
    rw [off];exact (BitVec.ofNat_add ..).symm
  have segment : get s4 11 = addr a.segment := ha.2.1.argRegs 1 (by simp [argsList])
  have castL : (addr (a.bytes)).toNat = a.bytes := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (sizeLt he)]
  have castR : (addr (a.stop)).toNat = a.stop := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (stopLt he)]
  have br := retireBltu _ _ p4.core.agrees p4.core.board 6 7 52
    (evenTarget (i := ⟨4,by decide⟩) p4 (by decide))
  let t := {s4 with pc := pcAt e (if a.bytes < a.stop then 17 else 5)}
  have sem : cpuStep s4 (atIns 4) = t := by
    change branchCpu s4 (p := (get s4 6).toNat < (get s4 7).toNat) 52 = _
    unfold branchCpu
    have skip : s4.pc + (52 : BitVec 13).signExtend 64 = pcAt e 17 := displace p4.pc _ (by decide)
    have inc : (cpuAdvance s4 4).pc = pcAt e 5 := increment p4.pc
    rw [left,right,castL,castR,skip,inc]
    unfold t;split <;> rfl
  obtain ⟨bt,pt,w4⟩ := liftJump (i := ⟨4,by decide⟩) p4 br rfl rfl sem
  have all := (fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4)
  exact ⟨bt,t,pt,rfl,rfl,off,left,right,segment,all⟩

end Lantern.Proofs.RISCV64.lantern_app_db_record
