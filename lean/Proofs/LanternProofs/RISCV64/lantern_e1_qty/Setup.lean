import LanternProofs.E1QtyStores
import LanternProofs.RISCV64.lantern_e1_qty.Steps

namespace Lantern.Proofs.RISCV64.lantern_e1_qty

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Qty Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Qty


open EthLib.Base.ByteOrder

def initialEvents (e : Env) (a : Args) :=
  [readEvent e 0 a.view,quietEvent e 1,quietEvent e 2,quietEvent e 3]

theorem setup (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At e n t 4 ∧ get t 5 = addr (value ref a) ∧
      get t 7 = addr (cursor 0) ∧ get t 28 = addr (port a 0) ∧
      get t 29 = 10 ∧ Framed ref a t.mem ∧
      Fragment e e.sail e.cpu n t (initialEvents e a) := by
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
  let s2 := aluCpu s1 7 (addr (cursor 0))
  obtain ⟨b2,p2,w1⟩ := addImm (i := ⟨1,by decide⟩) p1 7 0 2 rfl
    (by decide) (addr (cursor 0)) rfl
  let s3 := aluCpu s2 28 (addr (port a 0))
  have out : get s2 11 = addr a.out := ha.2.1.argRegs 1 (by simp [argsList,RlpHeader.argsList])
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 28 11 31 rfl (by decide)
    (addr (port a 0)) (by rw [out];exact (BitVec.ofNat_add ..).symm)
  let s4 := aluCpu s3 29 (addr 10)
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 29 0 10 rfl (by decide) (addr 10) rfl
  have all := fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3
  exact ⟨b4,s4,p4,rfl,rfl,rfl,rfl,fun q _ => ha.2.1.memory q,all⟩

end Lantern.Proofs.RISCV64.lantern_e1_qty
