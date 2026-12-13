import LanternProofs.RISCV64.lantern_node_builders.Facts

namespace Lantern.Proofs.RISCV64.lantern_node_builders

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodeBuilders
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

variable {e : Env} {a : Args} {i : Nat} {m : Lantern.Reference.Memory}

def Stepped (c : Cursor e a i) (ins : instruction) : Prop :=
  ∃ m', stepScalar.run c.sail = .ok (some ins) m' ∧ ScalarBoard m' ∧
    StateAgrees e.canRead m' (cpuStep c.cpu ins) ∧ SystemRegistersAgree c.sail m'

theorem regNext (c : Cursor e a i) (ins : instruction) (n : Nat) (rd : Reg) (v : Addr)
    (hw : Stepped c ins) (hn : isRetIns ins = false)
    (rdSet : rd = 5 ∨ rd = 6 ∨ rd = 10 ∨ rd = 17)
    (eq : cpuStep c.cpu ins = cpuPut (cpuAdvance c.cpu n) rd v) (ac : List DataAccess)
    (he : accesses c.cpu ins = ac) :
    ∃ t : Cursor e a (i+n), Segment c [row e i ac] t ∧ t.cpu = cpuPut (cpuAdvance c.cpu n) rd v := by
  obtain ⟨next, hret, board, agrees, sys⟩ := hw
  let s := cpuPut (cpuAdvance c.cpu n) rd v
  have hpc : s.pc = e.base + addr (i+n) := by rw [cpuPut_pc]; exact addrAdvance c.pc n
  have hstate : StateAgrees e.canRead next (cpuPut (cpuAdvance c.cpu n) rd v) := eq ▸ agrees
  have hcode : CodePlaced a.preset a.fork e.base s.mem := by
    dsimp only [s]
    rw [cpuPut_mem, cpuAdvance_mem]
    exact c.code
  let t : Cursor e a (i+n) := ⟨next, s, board, hstate, hcode, hpc, c.preserved.put n rd v rdSet⟩
  exact ⟨t, segmentStep ins hn hret eq.symm sys ac he, rfl⟩

theorem storeNext (c : Cursor e a i) (he : Entry m a) (ha : admitted e m a)
    (src : Reg) (word : BitVec 32) (j : Nat) (hj : j ≤ 16) (hal : j % 8 = 0)
    (imm : BitVec 12) (immEq : imm.signExtend 64 = addr j)
    (hi : i + 4 ≤ textBytes a.preset a.fork) (heven : i % 2 = 0)
    (hw : lWord a.preset a.fork i = word) (hwide : isRVC (lHalf a.preset a.fork i) = false)
    (dec : (ext_decode word).run c.sail = .ok (st src imm) c.sail) :
    ∃ t : Cursor e a (i+4), Segment c [row e i [⟨true, addr (a.out+j), 8⟩]] t ∧
      t.cpu = {cpuAdvance c.cpu 4 with mem := store64Mem c.cpu.mem (addr (a.out+j)) (c.cpu.reg src)} := by
  have ptr : c.cpu.reg 11#5 + imm.signExtend 64 = addr (a.out+j) := by
    rw [c.preserved.out ha, immEq, ← BitVec.ofNat_add]
  have ⟨win, align⟩ := writeWord he ha hj hal
  obtain ⟨next, hret, board, agrees, sys⟩ := step_store a.preset a.fork c.sail c.cpu e.base i hi heven
    word hw hwide src imm dec c.board c.agrees c.code (readImage ha) c.pc (ptr.symm ▸ win) (ptr.symm ▸ align)
  let s := {cpuAdvance c.cpu 4 with mem := store64Mem c.cpu.mem (addr (a.out+j)) (c.cpu.reg src)}
  have hpc : s.pc = e.base + addr (i+4) := addrAdvance c.pc 4
  have eq : cpuStep c.cpu (st src imm) = s := by
    change {cpuAdvance c.cpu 4 with mem := store64Mem c.cpu.mem (c.cpu.reg 11#5 + imm.signExtend 64) (c.cpu.reg src)} = s
    rw [ptr]
  let t : Cursor e a (i+4) := ⟨next, s, board, (show StateAgrees e.canRead next s by rw [show s = _ from rfl, ← eq]; exact agrees), codePreserved he ha.1 ha c.code j hj _,
    hpc, c.preserved⟩
  refine ⟨t, segmentStep (st src imm) rfl hret eq.symm sys _ ?_, rfl⟩
  change ([⟨true, c.cpu.reg 11#5 + imm.signExtend 64, 8⟩] : List DataAccess) = _
  rw [ptr]

theorem loadNext (c : Cursor e a i) (he : Entry m a) (ha : admitted e m a)
    (active : hasBuilders a.fork = true) (base : c.cpu.reg 17#5 = addr (a.state + buildersRef a.preset))
    (dst : Reg) (rd : dst = 5 ∨ dst = 6) (word : BitVec 32)
    (j : Nat) (hj : j ≤ 8) (hal : j % 8 = 0)
    (imm : BitVec 12) (immEq : imm.signExtend 64 = addr j)
    (hi : i + 4 ≤ textBytes a.preset a.fork) (heven : i % 2 = 0)
    (hw : lWord a.preset a.fork i = word) (hwide : isRVC (lHalf a.preset a.fork i) = false)
    (dec : (ext_decode word).run c.sail = .ok (ldu dst imm) c.sail) :
    ∃ t : Cursor e a (i+4), Segment c [row e i [⟨false, addr (a.state+buildersRef a.preset+j), 8⟩]] t ∧
      t.cpu = cpuPut (cpuAdvance c.cpu 4) dst
        (read64Mem c.cpu.mem (addr (a.state+buildersRef a.preset+j))) := by
  have ptr : c.cpu.reg 17#5 + imm.signExtend 64 = addr (a.state+buildersRef a.preset+j) := by
    rw [base, immEq, ← BitVec.ofNat_add]
  have ⟨win, align, allow⟩ := readWord he ha active hj hal
  refine regNext c (ldu dst imm) 4 dst _ ?_ rfl ?_ ?_ _ ?_
  · exact step_i_ld_off a.preset a.fork c.sail c.cpu e.base i hi heven word hw hwide imm 17 dst
      dec c.board c.agrees c.code (readImage ha) c.pc (ptr.symm ▸ win) (ptr.symm ▸ align) (ptr.symm ▸ allow)
  · exact Or.imp_right (fun h => Or.inl h) rd
  · change cpuPut (cpuAdvance c.cpu 4) dst (read64Mem c.cpu.mem (c.cpu.reg 17#5 + imm.signExtend 64)) = _
    rw [ptr]
  · change ([⟨false, c.cpu.reg 17#5 + imm.signExtend 64, 8⟩] : List DataAccess) = _
    rw [ptr]

theorem retNext (c : Cursor e a i) (ha : admitted e m a)
    (hi : i + 2 ≤ textBytes a.preset a.fork) (heven : i % 2 = 0)
    (hw : lHalf a.preset a.fork i = 0x8082) :
    ∃ f : Final, SailWalk e.canRead c.sail c.cpu f.sail f.cpu [row e i] ∧
      Returned e f ∧ SystemRegistersAgree c.sail f.sail ∧
      f.cpu.mem = c.cpu.mem ∧ f.cpu.reg 10#5 = c.cpu.reg 10#5 := by
  have even : (c.cpu.reg 1#5).toNat % 2 = 0 := c.preserved.ra.symm ▸ ha.2.raEven
  obtain ⟨next, hret, _, hview, hsys⟩ := step_ret a.preset a.fork c.sail c.cpu e.base i hi heven hw
      c.board c.agrees c.code (readImage ha) c.pc even
  let f : Final := ⟨next, cpuStep c.cpu cret⟩
  have hwalk := GenericSailWalk.last (dataAccessesAt := accesses) (show isRetIns cret = true from rfl) hret rfl hview
  rw [c.pc, c.preserved.sp] at hwalk
  refine ⟨f, hwalk, ⟨?_, c.preserved.lp64d⟩, hsys, rfl, rfl⟩
  change c.cpu.reg 1#5 &&& ~~~(1#64) = e.cpu.reg 1#5
  exact (mask1_eq_of_even _ even).trans c.preserved.ra

end Lantern.Proofs.RISCV64.lantern_node_builders
