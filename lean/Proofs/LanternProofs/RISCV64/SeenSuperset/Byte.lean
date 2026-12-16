import LanternProofs.RISCV64.SeenSuperset.Bounds

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenSuperset

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenSuperset
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br mulOp mulhuOp)
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {canRead : Addr → Nat → Bool} {p : Preset}

open lantern_store_size (retireReturn evenMask retireSll retireSrl retireAddi)
open lantern_initialize_beacon_state_from_eth1_size (mulLowExact)
variable {e : Env} {u v : SailMachine} {s t : CPU} {i j k n : Nat}
  {m : Lantern.Reference.Memory} {a : Args} {h : Addr}

set_option maxHeartbeats 1600000

def rb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨false,addr p,1⟩],none⟩
theorem retire142 (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m) :
    Retired canRead m s 4 i142 := by
  exact retireGpr h b 4 _ 31 _ (exec_ITYPE _ s (h.regs.next _) (-1) 29 31 .XORI)

theorem clearByte (x y : BitVec 8) :
    (((y.setWidth 64) ^^^ (-1#64)) &&& x.setWidth 64) = (x &&& ~~~y).zeroExtend 64 := by
  rw [show (-1#64) = BitVec.allOnes 64 by decide,BitVec.xor_allOnes]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  by_cases h : k < 8
  · simp [h,hk,Bool.and_comm]
  · simp [h,BitVec.getLsbD_of_ge x k (by omega : 8 ≤ k)]

theorem load130 (ha : admitted e m a) (h : Ready e a.preset 130 u s)
    (p : Nat) (eq : s.reg 29 + (64#12).signExtend 64 = addr p) (ok : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) 29 ((s.mem (addr p)).zeroExtend 64)
    ∃ v, Fragment e u s v t (rb e 130 p) ∧ Ready e a.preset 134 v t := by
  let imm := 64#12
  have perm := ha.2.1.readPerm _ ok
  have win : RAMWindow (s.reg 29 + imm.signExtend 64) 1 := eq.symm ▸ ha.1.readableRAM _ perm
  have permit : canReadSpan e.canRead (s.reg 29 + imm.signExtend 64) 1 = true := by
    rw [eq];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 29 29 imm true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win permit
  obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 i130 29 _ run
  have rd : Retired e.canRead u s 4 i130 := ⟨w,rt,bd,ag,sys⟩
  apply setReg h (by decide) (by cases a.preset <;> decide) _ (by cases a.preset <;> decide)
    (decode130 _ _ h.board) rd rfl 29 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 29 ((s.mem (s.reg 29 + imm.signExtend 64)).zeroExtend 64) = _
    rw [eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 1]) eq,rfl⟩

theorem load138 (ha : admitted e m a) (h : Ready e a.preset 138 u s)
    (p : Nat) (eq : s.reg 30 + (0#12).signExtend 64 = addr p) (ok : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) 30 ((s.mem (addr p)).zeroExtend 64)
    ∃ v, Fragment e u s v t (rb e 138 p) ∧ Ready e a.preset 142 v t := by
  let imm := 0#12
  have perm := ha.2.1.readPerm _ ok
  have win : RAMWindow (s.reg 30 + imm.signExtend 64) 1 := eq.symm ▸ ha.1.readableRAM _ perm
  have permit : canReadSpan e.canRead (s.reg 30 + imm.signExtend 64) 1 = true := by
    rw [eq];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 30 30 imm true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win permit
  obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 i138 30 _ run
  have rd : Retired e.canRead u s 4 i138 := ⟨w,rt,bd,ag,sys⟩
  apply setReg h (by decide) (by cases a.preset <;> decide) _ (by cases a.preset <;> decide)
    (decode138 _ _ h.board) rd rfl 30 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 30 ((s.mem (s.reg 30 + imm.signExtend 64)).zeroExtend 64) = _
    rw [eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 1]) eq,rfl⟩

end Lantern.Proofs.RISCV64.SeenSuperset
