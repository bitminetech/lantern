import LanternProofs.RISCV64.SeenAddBits.Bounds

noncomputable section
namespace Lantern.Proofs.RISCV64.SeenAddBits

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.SeenAddBits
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
def wb (e : Env) (i p : Nat) : Event := ⟨pcAt e i,e.cpu.reg 2,[⟨true,addr p,1⟩],none⟩

theorem retireByte {canRead : Addr → Nat → Bool}
    (m : SailMachine) (s : CPU) (agree : StateAgrees canRead m s) (board : ScalarBoard m)
    (base src : Reg) (imm : BitVec 12)
    (win : RAMWindow (s.reg base + imm.signExtend 64) 1) :
    let a := s.reg base + imm.signExtend 64
    let v := (s.reg src).setWidth 8
    ∃ m', (retireScalar 4 (.Make_instruction_S (.STORE (imm, .Regidx src, .Regidx base, 1)))).run m =
        .ok true m' ∧
      ScalarBoard m' ∧
      StateAgrees canRead m' { s with pc := (cpuAdvance s 4).pc, mem := writeMem1 s.mem a v } ∧ SystemRegistersAgree m m' := by
  intro a v
  let pc := (cpuAdvance s 4).pc
  let next := setNextPC m pc
  have boardNext := board.of_system (SystemRegistersAgree.setNextPC m pc)
  have regsNext := agree.regs.next pc
  have ramNext := agree.ram.of_mem_eq (after := next) rfl
  obtain ⟨hexec, hboard', hram'⟩ :=
    execute_STORE1_RAM next s base src imm boardNext regsNext ramNext win
  let written := putByte next a.toNat v
  refine ⟨setPC written pc, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [next, pc] at hexec
    simp only [retireScalar, run_bind, run_get_arch_pc m s agree.regs, run_set_next_pc, ← cpuAdvance_pc]
    simp only [hexec, run_bind, run_pure]
    dsimp only [written, next, pc]
    rw [run_tick_pc _ (cpuAdvance s 4).pc (by rw [putByte_regs]; exact lookup_setNextPC m _)]
  · exact hboard'.of_system (SystemRegistersAgree.setPC written pc)
  · exact ⟨(regsNext.setPC pc).pc, (regsNext.setPC pc).gprs⟩
  · exact hram'.of_mem_eq rfl

  · apply (SystemRegistersAgree.setNextPC m pc).trans
    intro r hr
    apply (SystemRegistersAgree.setPC written pc r hr).trans
    exact congrArg (fun regs => regs.get? r) (putByte_regs next a.toNat v)

theorem load112 (ha : admitted e m a) (h : Ready e a.preset 112 u s)
    (p : Nat) (eq : s.reg 29 + (0#12).signExtend 64 = addr p) (ok : Readable a (addr p)) :
    let t := cpuPut (cpuAdvance s 4) 28 ((s.mem (addr p)).zeroExtend 64)
    ∃ v, Fragment e u s v t (rb e 112 p) ∧ Ready e a.preset 116 v t := by
  let imm := 0#12
  have perm := ha.2.1.readPerm _ ok
  have win : RAMWindow (s.reg 29 + imm.signExtend 64) 1 := eq.symm ▸ ha.1.readableRAM _ perm
  have permit : canReadSpan e.canRead (s.reg 29 + imm.signExtend 64) 1 = true := by
    rw [eq];simp [canReadSpan,perm]
  have run := execute_LOAD1_RAM (setNextPC u (cpuAdvance s 4).pc) s 29 28 imm true
    (h.board.of_system (SystemRegistersAgree.setNextPC u _)) (h.agree.regs.next _)
    (h.agree.ram.of_mem_eq rfl) win permit
  obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 i112 28 _ run
  have rd : Retired e.canRead u s 4 i112 := ⟨w,rt,bd,ag,sys⟩
  apply setReg h (by decide) (by cases a.preset <;> decide) _ (by cases a.preset <;> decide)
    (decode112 _ _ h.board) rd rfl 28 _ (by decide)
  · change cpuPut (cpuAdvance s 4) 28 ((s.mem (s.reg 29 + imm.signExtend 64)).zeroExtend 64) = _
    rw [eq]
  · exact Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun x => [DataAccess.mk false x 1]) eq,rfl⟩


theorem fetchByte (he : Entry m a) (ha : admitted e m a) (hi : i < span a)
    {s108 : CPU} {u108 : SailMachine} (b : Cursor e m a i 108 u108 s108) :
    ∃ v t, Cursor e m a i 116 v t ∧ (t.reg 28).setWidth 8 = payload m a i ∧
      ∀ l, Runs e m a v t l → Runs e m a u108 s108 ([quiet e 108,rb e 112 (a.bits + i)] ++ l) := by
  have H108 := b.live
  obtain ⟨u112,f108,H112⟩ := setReg (s := s108) H108 (by decide)
    (by cases a.preset <;> decide) i108 (by cases a.preset <;> decide) (decode108 _ _ H108.board)
    (retire108 _ _ H108.agree H108.board) rfl 29 (s108.reg 13 + s108.reg 6) (by decide) (rfl)
    (ev := quiet e 108) (Event.mk.injEq .. |>.mpr ⟨H108.pc,H108.sp,rfl,rfl⟩)
  let s112 := cpuPut (cpuAdvance s108 4) 29 (s108.reg 13 + s108.reg 6)

  have eq : s112.reg 29 + (0#12).signExtend 64 = addr (a.bits + i) := by
    simp (config := {decide := true}) only [s112,putSelf,b.bits,b.num,addr,BitVec.ofNat_add]
    exact BitVec.add_zero _
  obtain ⟨v,f,H⟩ := load112 ha H112 _ eq (he.bitsByte hi)
  let t := cpuPut (cpuAdvance s112 4) 28 ((s112.mem (addr (a.bits + i))).zeroExtend 64)
  refine ⟨v,t,⟨H,b.progress,?_,?_,?_,?_,?_⟩,?_,fun _ run => f108.pre (f.pre run)⟩
  all_goals simp (config := {decide := true}) only [t,s112,putOther,putSelf,b.ptr,b.num,b.lim,b.bits,b.last]
  change ((s108.mem _).zeroExtend 64).setWidth 8 = _
  rw [b.progress.read he hi];simp

end Lantern.Proofs.RISCV64.SeenAddBits
