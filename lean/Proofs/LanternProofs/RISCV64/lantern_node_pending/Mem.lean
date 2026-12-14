import LanternProofs.RISCV64.lantern_node_pending.Values

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem loadAt (he : Entry m a) (ha : admitted e m a) (p : Point e a i tr)
    (hk : available a.fork k = true) (hne : k ≠ .builderPayments)
    (base : p.atPC.cpu.reg 17 = addr (a.state + field a.preset a.fork k))
    (dst : Reg) (rd : clobbered dst) (j : Nat) (hj : j ≤ 8) (hal : j % 8 = 0)
    (imm : BitVec 12) (immEq : imm.signExtend 64 = addr j)
    (code : WordAt a.preset a.fork i (ldu dst imm)) :
    ∃ q : Point e a (i + 4) (tr ++ [row e i (descAccess a k j)]),
      q.atPC.cpu = cpuPut (cpuAdvance p.atPC.cpu 4) dst
        (read64Mem p.atPC.cpu.mem (addr (a.state + field a.preset a.fork k + j))) := by
  have ptr : p.atPC.cpu.reg 17 + imm.signExtend 64 = addr (a.state + field a.preset a.fork k + j) := by
    rw [base, immEq, ← BitVec.ofNat_add]
  obtain ⟨win, align, allow⟩ := readWord he ha hk hne hj hal
  have retire := step_i_ld_off a.preset a.fork p.atPC.sail p.atPC.cpu e.base i
    code.size code.aligned _ rfl code.full imm 17 dst (code.decode _ p.atPC.board)
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
    (ptr.symm ▸ win) (ptr.symm ▸ align) (ptr.symm ▸ allow)
  refine p.put (ldu dst imm) rfl retire ?_ rd ?_
  · change cpuPut (cpuAdvance p.atPC.cpu 4) dst
        (read64Mem p.atPC.cpu.mem (p.atPC.cpu.reg 17 + imm.signExtend 64)) = _
    rw [ptr]
  · change ([⟨false, p.atPC.cpu.reg 17 + imm.signExtend 64, 8⟩] : List DataAccess) = _
    rw [ptr]
    rfl

theorem descriptorValues (he : Entry m a) (ha : admitted e m a)
    (hk : available a.fork k = true) (hne : k ≠ .builderPayments)
    (s : Template e m a k tr) : Nonempty (Values e m a k (tr ++ descEvents e a k)) := by
  let p : Point e a (descOffset a.preset a.fork) tr := s.pt.reindex (by simp only [jumpTarget, hne, ite_false]) rfl
  let n := a.state + field a.preset a.fork k
  obtain ⟨baseAt, offsetAt, countAt⟩ := descAt a.preset a.fork (activeOfAvailable _ _ hk)
  have inc : p.atPC.cpu.reg 10 + p.atPC.cpu.reg 6 = addr n := by
    rw [Point.reindexCPU, s.stateArg, s.fieldReg, ← BitVec.ofNat_add]
  have retire := step_descriptor a.preset a.fork p.atPC.sail p.atPC.cpu e.base _ baseAt.size baseAt.aligned
    _ rfl baseAt.full (baseAt.decode _ p.atPC.board) p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
  have shape : cpuStep p.atPC.cpu descriptor = cpuPut (cpuAdvance p.atPC.cpu 4) 17 (addr n) := by
    change cpuPut (cpuAdvance p.atPC.cpu 4) 17 (p.atPC.cpu.reg 10 + p.atPC.cpu.reg 6) = _
    rw [inc]
  obtain ⟨q, hq⟩ := p.put (ac := []) descriptor rfl retire shape (by decide) (rfl : accesses p.atPC.cpu descriptor = [])
  have qbase : q.atPC.cpu.reg 17 = addr n := by rw [hq, putSelf _ _ _ _ (by decide)]
  obtain ⟨r, hr⟩ := loadAt he ha q hk hne qbase 6 (by decide) 0 (by decide) (by decide) 0 rfl offsetAt
  have rbase : r.atPC.cpu.reg 17 = addr n := by rw [hr, putOther _ _ _ _ _ (by decide), qbase]
  obtain ⟨t, ht⟩ := loadAt he ha r hk hne rbase 7 (by decide) 8 (by decide) (by decide) 8 rfl countAt
  let v : Point e a (storeOffset a.preset a.fork) (tr ++ descEvents e a k) :=
    t.reindex rfl (by simp only [descEvents, List.append_assoc, List.singleton_append,
      List.cons_append, List.nil_append, Nat.add_assoc])
  have ve : v.atPC.cpu = t.atPC.cpu := Point.reindexCPU _ _ _
  have qmem : q.atPC.cpu.mem = e.cpu.mem := by
    rw [hq, cpuPut_mem, cpuAdvance_mem, Point.reindexCPU, s.mem]
  have rmem : r.atPC.cpu.mem = e.cpu.mem := by rw [hr, cpuPut_mem, cpuAdvance_mem, qmem]
  have vmem : v.atPC.cpu.mem = e.cpu.mem := by rw [ve, ht, cpuPut_mem, cpuAdvance_mem, rmem]
  have fit (j : Nat) (hj : j ≤ 8) : Fits (n + j) 8 := by
    change Fits (a.state + field a.preset a.fork k + j) 8
    rw [Nat.add_assoc]
    apply subFits he.stateFits
    have := descriptorFits he hk hne
    omega
  have vo : v.atPC.cpu.reg 6 = addr (viewOffset m a k) := by
    rw [ve, ht, putOther _ _ _ _ _ (by decide), hr, putSelf _ _ _ _ (by decide),
      qmem, viewOffset, ite_eq_right hne]
    simpa only [n, Nat.add_zero] using readValue ha (fit 0 (by decide))
  have vc : v.atPC.cpu.reg 7 = addr (viewCount m a k) := by
    rw [ve, ht, putSelf _ _ _ _ (by decide), rmem, viewCount, ite_eq_right hne]
    exact readValue ha (fit 8 (by decide))
  have vs : v.atPC.cpu.reg 28 = addr (stride k) := by
    rw [ve, ht, putOther _ _ _ _ _ (by decide), hr, putOther _ _ _ _ _ (by decide),
      hq, putOther _ _ _ _ _ (by decide), Point.reindexCPU, s.strideReg]
  exact ⟨⟨v, vmem, vo, vc, vs⟩⟩

theorem paymentValues (s : Template e m a .builderPayments tr) :
    Nonempty (Values e m a .builderPayments tr) := by
  let p : Point e a (storeOffset a.preset a.fork) tr := s.pt.reindex (by simp only [jumpTarget, ↓reduceIte]) rfl
  have hmem : p.atPC.cpu.mem = e.cpu.mem := (congrArg CPU.mem (Point.reindexCPU _ _ _)).trans s.mem
  have hoff : p.atPC.cpu.reg 6 = addr (viewOffset m a .builderPayments) := by
    rw [Point.reindexCPU, s.fieldReg]
    rfl
  have hc : p.atPC.cpu.reg 7 = addr (viewCount m a .builderPayments) := by
    rw [Point.reindexCPU, s.countReg rfl]
    rfl
  exact ⟨⟨p, hmem, hoff, hc, (congrArg (·.reg 28) (Point.reindexCPU _ _ _)).trans s.strideReg⟩⟩

def writeAccess (a : Args) (j : Nat) : List DataAccess := [⟨true, addr (a.out + j), 8⟩]

theorem storeAt (he : Entry m a) (ha : admitted e m a) (p : Point e a i tr)
    (src : Reg) (j : Nat) (hj : j ≤ 16) (hal : j % 8 = 0)
    (imm : BitVec 12) (immEq : imm.signExtend 64 = addr j) (code : WordAt a.preset a.fork i (st src imm)) :
    ∃ q : Point e a (i + 4) (tr ++ [row e i (writeAccess a j)]),
      q.atPC.cpu = {cpuAdvance p.atPC.cpu 4 with
        mem := store64Mem p.atPC.cpu.mem (addr (a.out + j)) (p.atPC.cpu.reg src)} := by
  have ptr : p.atPC.cpu.reg 12#5 + imm.signExtend 64 = addr (a.out + j) := by
    rw [p.atPC.preserved.out ha, immEq, ← BitVec.ofNat_add]
  obtain ⟨win, align⟩ := writeWord he ha hj hal
  have retired := step_store a.preset a.fork p.atPC.sail p.atPC.cpu e.base i
    code.size code.aligned _ rfl code.full src imm (code.decode _ p.atPC.board)
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc (ptr.symm ▸ win) (ptr.symm ▸ align)
  let next := {cpuAdvance p.atPC.cpu 4 with mem := store64Mem p.atPC.cpu.mem (addr (a.out + j)) (p.atPC.cpu.reg src)}
  have shape : cpuStep p.atPC.cpu (st src imm) = next := by
    change ({cpuAdvance p.atPC.cpu 4 with mem :=
      (store64Mem p.atPC.cpu.mem (p.atPC.cpu.reg 12#5 + imm.signExtend 64) (p.atPC.cpu.reg src))} : CPU) = next
    rw [ptr]
  have data : accesses p.atPC.cpu (st src imm) = writeAccess a j := by
    change ([⟨true, p.atPC.cpu.reg 12#5 + imm.signExtend 64, 8⟩] : List DataAccess) = _
    rw [ptr]
    rfl
  obtain ⟨q, hq⟩ := p.next (st src imm) rfl retired
    (by rw [shape]; exact codePreserved he ha.1 ha p.atPC.code j hj _)
    (by rw [shape]; exact addrAdvance p.atPC.pc 4)
    (by rw [shape]; exact p.atPC.preserved) data
  exact ⟨q, hq.trans shape⟩

theorem returnAt (ha : admitted e m a) (p : Point e a i tr) (code : HalfAt a.preset a.fork i cret) :
    ∃ f : Final, SailWalk e.canRead e.sail e.cpu f.sail f.cpu (tr ++ [row e i]) ∧
      machine.returned e f ∧ f.cpu.mem = p.atPC.cpu.mem ∧ f.cpu.reg 10 = p.atPC.cpu.reg 10 := by
  have even : (p.atPC.cpu.reg 1).toNat % 2 = 0 := p.atPC.preserved.ra.symm ▸ ha.2.raEven
  obtain ⟨next, hret, _, hview, hsys⟩ := step_ret a.preset a.fork p.atPC.sail p.atPC.cpu e.base i
    code.size code.aligned _ rfl code.short (code.decode _ p.atPC.board)
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc even
  let f : Final := ⟨next, cpuStep p.atPC.cpu cret⟩
  have hwalk := GenericSailWalk.last (dataAccessesAt := accesses)
    (show isRetIns cret = true from rfl) hret rfl hview
  rw [p.atPC.pc, p.atPC.preserved.sp] at hwalk
  refine ⟨f, p.walked _ _ _ hwalk, ⟨⟨?_, p.atPC.preserved.lp64d⟩, p.sys.trans hsys⟩, rfl, rfl⟩
  change p.atPC.cpu.reg 1 &&& ~~~(1#64) = e.cpu.reg 1
  exact (mask1_eq_of_even _ even).trans p.atPC.preserved.ra

end Lantern.Proofs.RISCV64.lantern_node_pending
