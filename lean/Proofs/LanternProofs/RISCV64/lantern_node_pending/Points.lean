import LanternProofs.RISCV64.lantern_node_pending.Facts

namespace Lantern.Proofs.RISCV64.lantern_node_pending

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.NodePending
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

structure Point (e : Env) (a : Args) (i : Nat) (trail : List Event) where
  atPC : Cursor e a i
  walked : ∀ m s tail, SailWalk e.canRead atPC.sail atPC.cpu m s tail →
    SailWalk e.canRead e.sail e.cpu m s (trail ++ tail)
  sys : SystemRegistersAgree e.sail atPC.sail

def Point.reindex (p : Point e a i tr) (hi : i = j) (ht : tr = tr') : Point e a j tr' :=
  hi ▸ ht ▸ p

theorem Point.reindexCPU (p : Point e a i tr) (hi : i = j) (ht : tr = tr') :
    (p.reindex hi ht).atPC.cpu = p.atPC.cpu := by cases hi; cases ht; rfl

theorem start (h : admitted e m a) :
    ∃ p : Point e a 0 [], p.atPC.cpu = e.cpu := by
  obtain ⟨c, hs, hc⟩ := initialCursor h
  refine ⟨⟨c, ?_, ?_⟩, hc⟩
  · intro _ _ _ step
    rw [hs, hc] at step
    exact step
  · rw [hs]
    exact SystemRegistersAgree.refl _

theorem Point.next (p : Point e a i tr) (ins : instruction)
    (hn : isRetIns ins = false) (retired : ∃ m', stepScalar.run p.atPC.sail = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep p.atPC.cpu ins) ∧
      SystemRegistersAgree p.atPC.sail m')
    (placed : CodePlaced a.preset a.fork e.base (cpuStep p.atPC.cpu ins).mem)
    (pc : (cpuStep p.atPC.cpu ins).pc = e.base + addr j)
    (keep : Preserved e (cpuStep p.atPC.cpu ins))
    (data : accesses p.atPC.cpu ins = ac) :
    ∃ q : Point e a j (tr ++ [row e i ac]), q.atPC.cpu = cpuStep p.atPC.cpu ins := by
  obtain ⟨m', hstep, hboard, hagree, hsys⟩ := retired
  let q : Cursor e a j := ⟨m', cpuStep p.atPC.cpu ins, hboard, hagree, placed, pc, keep⟩
  have segment := segmentStep (s := p.atPC) (t := q) ins hn hstep rfl hsys ac data
  refine ⟨⟨q, ?_, p.sys.trans hsys⟩, rfl⟩
  intro m f tail walk
  rw [List.append_assoc]
  exact p.walked _ _ _ (segment.walk _ _ _ walk)

theorem Point.put (p : Point e a i tr) (ins : instruction)
    (hn : isRetIns ins = false) (retired : ∃ m', stepScalar.run p.atPC.sail = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep p.atPC.cpu ins) ∧
      SystemRegistersAgree p.atPC.sail m')
    (shape : cpuStep p.atPC.cpu ins = cpuPut (cpuAdvance p.atPC.cpu n) rd v)
    (clobber : clobbered rd) (data : accesses p.atPC.cpu ins = ac) :
    ∃ q : Point e a (i + n) (tr ++ [row e i ac]),
      q.atPC.cpu = cpuPut (cpuAdvance p.atPC.cpu n) rd v := by
  obtain ⟨q, hq⟩ := p.next ins hn retired
    (by rw [shape, cpuPut_mem, cpuAdvance_mem]; exact p.atPC.code)
    (by rw [shape, cpuPut_pc]; exact addrAdvance p.atPC.pc n)
    (by rw [shape]; exact p.atPC.preserved.put n rd v clobber) data
  exact ⟨q, hq.trans shape⟩

theorem Point.jumpTo (p : Point e a i tr) (ins : instruction)
    (hn : isRetIns ins = false) (retired : ∃ m', stepScalar.run p.atPC.sail = .ok (some ins) m' ∧
      ScalarBoard m' ∧ StateAgrees e.canRead m' (cpuStep p.atPC.cpu ins) ∧
      SystemRegistersAgree p.atPC.sail m')
    (shape : cpuStep p.atPC.cpu ins = {p.atPC.cpu with pc := e.base + addr j})
    (data : accesses p.atPC.cpu ins = []) :
    ∃ q : Point e a j (tr ++ [row e i []]), q.atPC.cpu = {p.atPC.cpu with pc := e.base + addr j} := by
  obtain ⟨q, hq⟩ := p.next ins hn retired
    (by rw [shape]; exact p.atPC.code) (by rw [shape]) (by rw [shape]; exact p.atPC.preserved) data
  exact ⟨q, hq.trans shape⟩

abbrev Decodes (e : Encoding) (ins : instruction) : Prop :=
  ∀ m, ScalarBoard m → (decodeEncoding e).run m = .ok ins m

structure WordAt (p : Preset) (f : Fork) (i : Nat) (ins : instruction) : Prop where
  size : i + 4 ≤ textBytes p f
  aligned : i % 2 = 0
  full : isRVC (lHalf p f i) = false
  decode : Decodes (.base (lWord p f i)) ins

structure HalfAt (p : Preset) (f : Fork) (i : Nat) (ins : instruction) : Prop where
  size : i + 2 ≤ textBytes p f
  aligned : i % 2 = 0
  short : isRVC (lHalf p f i) = true
  decode : Decodes (.short (lHalf p f i)) ins

theorem addiAt (ha : admitted e m a) (p : Point e a i tr)
    (atPC : WordAt a.preset a.fork i (addi rd rs v)) (hc : clobbered rd) :
    ∃ q : Point e a (i + 4) (tr ++ [row e i []]),
      q.atPC.cpu = cpuPut (cpuAdvance p.atPC.cpu 4) rd (p.atPC.cpu.reg rs + v.signExtend 64) := by
  have retired := step_i_addi a.preset a.fork p.atPC.sail p.atPC.cpu e.base i atPC.size
    atPC.aligned _ rfl atPC.full v rs rd (atPC.decode _ p.atPC.board)
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
  exact p.put _ rfl retired rfl hc rfl

theorem liAt (ha : admitted e m a) (p : Point e a i tr)
    (atPC : HalfAt a.preset a.fork i (cli rd v)) (hc : clobbered rd) :
    ∃ q : Point e a (i + 2) (tr ++ [row e i []]),
      q.atPC.cpu = cpuPut (cpuAdvance p.atPC.cpu 2) rd (v.signExtend 64) := by
  have retired := step_c_li a.preset a.fork p.atPC.sail p.atPC.cpu e.base i atPC.size
    atPC.aligned _ rfl atPC.short v rd (atPC.decode _ p.atPC.board)
    p.atPC.board p.atPC.agrees p.atPC.code (readImage ha) p.atPC.pc
  exact p.put _ rfl retired rfl hc rfl

theorem pcForward (p : Point e a i tr) (h : i ≤ j) :
    p.atPC.cpu.pc + addr (j - i) = e.base + addr j := by
  rw [p.atPC.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le h]

end Lantern.Proofs.RISCV64.lantern_node_pending
