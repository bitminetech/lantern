import LanternProofs.E1HexStores
import LanternProofs.RISCV64.lantern_e1_hex.Round

namespace Lantern.Proofs.RISCV64.lantern_e1_hex

open LeanRV64D LeanRV64D.Functions
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.E1Hex Lantern.Models
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem
open Lantern.Proofs.RISCV64.lantern_node_pending (addi)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

variable {e : Env} {ref : Lantern.Reference.Memory} {a : Args} {b : SailMachine} {s : CPU}

open Lantern.Proofs.E1Hex


open EthLib.Base.ByteOrder

theorem headerFit {m : Lantern.Reference.Memory} {a : Args} (he : Entry m a) {d : Nat}
    (hd : d+8 ≤ 8) : Fits (a.size+d) 8 := by
  have := he.sizeFits
  unfold Fits at *
  omega

def sizeEvent (e : Env) (i p : Nat) : Event := ⟨pcAt e i, get e.cpu 2, [⟨false, addr p, 8⟩], none⟩
theorem loadWord {e : Env} {ref : Lantern.Reference.Memory} {a : Args}
    (he : Entry ref a) (ha : admitted e ref a) {m : SailMachine} {s : CPU} {i : Fin 23}
    (pos : At e m s i.val) (same : s.mem = e.cpu.mem) (view : get s 10 = addr a.size) (dst off : Nat) (imm : BitVec 12)
    (shown : atIns i.val = load (BitVec.ofNat 5 dst) imm)
    (encoded : imm.signExtend 64 = addr off)
    (fits : off+8 ≤ 8) (hal : off % 8 = 0)
    (allowed : ∀ j < 8, readable ref a (addr (a.size+off) + addr j)) (dead : ¬kept (BitVec.ofNat 5 dst)) :
    ∃ n, At e n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.size+off)))) (i.val+1) ∧
      Fragment e m s n (aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.size+off))))
        [sizeEvent e i.val (a.size+off)] := by
  have location : s.reg 10 + imm.signExtend 64 = addr (a.size+off) := by
    rw [encoded, show s.reg 10 = get s 10 from rfl, view]
    exact (BitVec.ofNat_add ..).symm
  have win : RAMWindow (s.reg 10 + imm.signExtend 64) 8 := by
    rw [location, show addr (a.size+off) = addr a.size + addr off from BitVec.ofNat_add ..]
    exact ha.2.2.2.2.offset fits
  have fit := headerFit he fits
  have perm : canReadSpan e.canRead (s.reg 10 + imm.signExtend 64) 8 = true := by
    rw [location]
    exact bytePermissions (fun j hj => ha.2.1.readPerm _ (allowed j hj))
  obtain ⟨n, retired, board, agrees, sys⟩ :=
    retireLoad m s pos.core.agrees pos.core.board _ imm win
      (location.symm ▸ alignedWord _ _ fit he.sizeAligned hal) perm
  let t := aluCpu s (BitVec.ofNat 5 dst) (addr (u64At ref (a.size+off)))
  have sem : cpuStep s (atIns i.val) = t := by
    rw [shown]
    change aluCpu s _ (read64Mem s.mem (s.reg 10 + imm.signExtend 64)) = t
    rw [location]
    have memory : s.mem = ref := by
      funext q
      exact (congrFun same q).trans (ha.2.1.memory q)
    rw [memory, read64Mem_eq_ofNat_u64At ref _ fit]
  have heval : (retireScalar 4 (atIns i.val)).run m = .ok true n := by rwa [shown]
  have hagrees : StateAgrees e.canRead n t := by rw [← sem, shown]; exact agrees
  have memorySame : t.mem = s.mem := by simp [t, aluCpu]
  have hkept : ∀ r, kept r → t.reg r = s.reg r := by
    intro r hr
    have ne : r ≠ BitVec.ofNat 5 dst := fun eq => dead (eq ▸ hr)
    exact getAluOther s r (BitVec.ofNat 5 dst) _ ne
  refine ⟨n, ⟨⟨board, hagrees, pos.core.sys.trans sys, memorySame.symm ▸ pos.core.placed,
    fun r hr => (hkept r hr).trans (pos.core.keptReg r hr)⟩, ?_⟩, ?_⟩
  · rw [aluCpu, cpuPut_pc]
    exact increment pos.pc
  · refine fragmentStep pos heval (by rw [shown]; rfl) sem.symm hagrees ?_
    refine Event.mk.injEq .. |>.mpr ⟨pos.pc, pos.core.keptReg 2 (by decide), ?_, rfl⟩
    rw [shown]
    change [DataAccess.mk false (s.reg 10 + imm.signExtend 64) 8] = _
    rw [location]

def initialEvents (e : Env) (a : Args) :=
  [sizeEvent e 0 a.size,quietEvent e 1,quietEvent e 2,quietEvent e 3,quietEvent e 4]

theorem setup (he : Entry ref a) (ha : admitted e ref a) :
    ∃ n t, At e n t (if a.count = 0 then 21 else 5) ∧
      get t 29 = addr a.view ∧ get t 30 = addr a.count ∧ get t 28 = addr a.out ∧
      get t 7 = 10 ∧ Framed ref a t.mem ∧
      Fragment e e.sail e.cpu n t (initialEvents e a) := by
  have hz : addr a.count = 0 ↔ a.count = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (countLt he)];rfl
  let s0 := e.cpu
  have p0 : At e e.sail s0 0 := ⟨initialCore ha, by
    change e.cpu.pc = e.base + addr 0
    simpa only [ha.1.entryOffset] using ha.2.1.pc⟩
  have ptr : get s0 10 = addr a.size := ha.2.1.argRegs 0 (by simp [argsList])
  let s1 := aluCpu s0 30 (addr (u64At ref a.size))
  obtain ⟨b1,p1,w0⟩ := loadWord he ha (i := ⟨0,by decide⟩) p0 rfl (ptr)
    30 0 0 rfl (by decide) (by decide) (by decide)
    (fun _ hj => readCount he hj) (by decide)
  have p1 : At e b1 s1 1 := p1
  let s2 := aluCpu s1 29 (get s1 11)
  obtain ⟨b2,p2,w1⟩ := addImm (i := ⟨1,by decide⟩) p1 29 11 0 rfl (by decide) (get s1 11)
    (by change get s1 11 + 0#64 = _;rw [BitVec.add_zero])
  let s3 := aluCpu s2 28 (get s2 12)
  obtain ⟨b3,p3,w2⟩ := addImm (i := ⟨2,by decide⟩) p2 28 12 0 rfl (by decide) (get s2 12)
    (by change get s2 12 + 0#64 = _;rw [BitVec.add_zero])
  let s4 := aluCpu s3 7 10
  obtain ⟨b4,p4,w3⟩ := addImm (i := ⟨3,by decide⟩) p3 7 0 10 rfl (by decide) 10 rfl
  have r4 := retireBeq _ _ p4.core.agrees p4.core.board 30 0 68 (by decide)
    (Even (i := ⟨4,by decide⟩) p4)
  have sem : cpuStep s4 (atIns 4) = {s4 with pc := pcAt e (if a.count = 0 then 21 else 5)} := by
    change {s4 with pc := if addr (u64At ref a.size) = 0 then s4.pc + (68#13).signExtend 64
      else (cpuAdvance s4 4).pc} = _
    have far : s4.pc + (68#13).signExtend 64 = pcAt e 21 := displace p4.pc _ (by decide)
    have ahead : (cpuAdvance s4 4).pc = pcAt e 5 := increment p4.pc
    by_cases h : a.count = 0 <;> simp only [he.sizeEq,far,ahead,hz,h,ite_true,ite_false,show addr 0 = 0 from rfl]
  obtain ⟨n,p5,w4⟩ := liftJump (i := ⟨4,by decide⟩) p4 r4 rfl rfl sem
  have all := fragmentAppend (fragmentAppend (fragmentAppend (fragmentAppend w0 w1) w2) w3) w4
  exact ⟨n,_,p5,ha.2.1.argRegs 1 (by simp [argsList]),congrArg addr he.sizeEq,
    ha.2.1.argRegs 2 (by simp [argsList]),rfl,fun q _ => ha.2.1.memory q,all⟩

end Lantern.Proofs.RISCV64.lantern_e1_hex
