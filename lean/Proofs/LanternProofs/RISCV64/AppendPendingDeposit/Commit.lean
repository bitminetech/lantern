import LanternProofs.RISCV64.lantern_initialize_beacon_state_from_eth1_size.Product
import LanternProofs.RISCV64.AppendPendingDeposit.Copy

noncomputable section
namespace Lantern.Proofs.RISCV64.AppendPendingDeposit

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.AppendPendingDeposit
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions shift loadRoom br)
open lantern_store_size (alu)




variable {canRead : Addr → Nat → Bool}

abbrev Agrees := StateAgrees

private theorem retire_system {m m' mid : SailMachine} {s : CPU} {k : Nat}
    {inst : instruction} {target : Addr} (h : StateAgrees canRead m s)
    (hexec : (executeSupported inst).run (setNextPC m (cpuAdvance s k).pc) =
      .ok (.Retire_Success ()) mid)
    (hn : mid.regs.get? .nextPC = some target)
    (hr : (retireScalar k inst).run m = .ok true m')
    (hs : SystemRegistersAgree m mid) : SystemRegistersAgree m m' := by
  have ht : (retireScalar k inst).run m = .ok true (setPC mid target) := by
    simp only [retireScalar, run_bind, run_get_arch_pc m s h.regs, run_set_next_pc, ← cpuAdvance_pc,
      hexec, run_pure]
    rw [run_tick_pc mid target hn]
  rw [hr] at ht
  have he := (EStateM.Result.ok.inj ht).2
  exact he.symm ▸ hs.trans (SystemRegistersAgree.setPC mid target)

theorem retireGpr {m : SailMachine} {s : CPU} (h : Agrees canRead m s) (b : ScalarBoard m)
    (bytes : Nat) (i : instruction) (dst : Reg) (v : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (cpuAdvance s bytes).pc) dst v)) :
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
      StateAgrees canRead m' (cpuPut (cpuAdvance s bytes) dst v) ∧ SystemRegistersAgree m m' := by
  obtain ⟨m', hret, hb, ha⟩ := retire_gpr m s h b bytes i dst v hexec
  refine ⟨m', hret, hb, ha, retire_system (target := (cpuAdvance s bytes).pc) h hexec ?_ hret ?_⟩
  · rw [lookup_writeGpr_nextPC, lookup_setNextPC]
  · exact (SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.writeGpr _ dst v)

def Retired (canRead : Addr → Nat → Bool) (m : SailMachine) (s : CPU) (bytes : Nat) (i : instruction) : Prop :=
  ∃ m', (retireScalar bytes i).run m = .ok true m' ∧ ScalarBoard m' ∧
    StateAgrees canRead m' (cpuStep s i) ∧ SystemRegistersAgree m m'

private theorem retireBranchAux {m : SailMachine} {s : CPU} (h : Agrees canRead m s)
    (b : ScalarBoard m) (i : instruction) (cond : Bool) (target : Addr)
    (hexec : (executeSupported i).run (setNextPC m (cpuAdvance s 4).pc) =
      .ok (.Retire_Success ())
        (if cond then setNextPC (setNextPC m (cpuAdvance s 4).pc) target
         else setNextPC m (cpuAdvance s 4).pc))
    (hcpu : cpuStep s i = { s with pc := if cond then target else (cpuAdvance s 4).pc }) :
    Retired canRead m s 4 i := by
  obtain ⟨m', hret, hb, hag⟩ := retire_branch m s h b 4 i cond target hexec
  refine ⟨m', hret, hb, hcpu.symm ▸ hag, ?_⟩
  cases cond
  · simp only [Bool.false_eq_true, ite_false] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret (SystemRegistersAgree.setNextPC m _)
  · simp only [ite_true] at hexec
    exact retire_system h hexec (lookup_setNextPC _ _) hret
      ((SystemRegistersAgree.setNextPC m _).trans (SystemRegistersAgree.setNextPC _ _))

theorem retireBgeu (m : SailMachine) (s : CPU) (h : Agrees canRead m s) (b : ScalarBoard m)
    (x y : Reg) (imm : BitVec 13) (hi : (imm.signExtend 64).toNat % 2 = 0)
    (hp : s.pc.toNat % 2 = 0) : Retired canRead m s 4 (br x y imm .BGEU) := by
  let cond := decide ((s.reg y).toNat ≤ (s.reg x).toNat)
  apply retireBranchAux h b _ cond (s.pc + imm.signExtend 64)
  · have he := run_BTYPE_BGEU (setNextPC m (cpuAdvance s 4).pc) s (h.regs.next _)
      (b.of_system (SystemRegistersAgree.setNextPC m _)) x y imm hi hp
    by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simpa [cond, hc] using he
  · by_cases hc : (s.reg y).toNat ≤ (s.reg x).toNat <;> simp [cpuStep, lantern_store_size.cpuStep, cpuAdvance, cond, hc]

theorem exec_MUL (m : SailMachine) (s : CPU) (hagree : RegistersAgree m s)
    (rs2 rs1 rd : Reg) (op : mul_op) :
    (executeSupported (.Make_instruction_M (.MUL (.Regidx rs2, .Regidx rs1, .Regidx rd, op)))).run m =
      .ok (.Retire_Success ())
        (writeGpr m rd (mult_to_bits_half (l := 64) op.signed_rs1 op.signed_rs2
          (s.reg rs1) (s.reg rs2) op.result_part)) := by
  change (execute_MUL (.Regidx rs2) (.Regidx rs1) (.Regidx rd) op).run m = _
  unfold execute_MUL
  simp only [Functions.xlen, run_bind, run_readGpr m s hagree, run_writeGpr, run_pure, RETIRE_SUCCESS]


theorem exec_LUI (m : SailMachine) (imm : BitVec 20) (rd : Reg) :
    (executeSupported (.Make_instruction_U (.UTYPE (imm, .Regidx rd, .LUI)))).run m =
      .ok (.Retire_Success ()) (writeGpr m rd ((imm +++ 0#12).signExtend 64)) := by
  simp [executeSupported, executeScalar, execute_UTYPE, sign_extend, Sail.BitVec.signExtend,
    RETIRE_SUCCESS, run_map, run_writeGpr]

theorem access0_of_mod2 {a : Addr} (h : a.toNat % 2 = 0) :
    Sail.BitVec.access a 0 = 0#1 := by
  have h0 : a[0] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]
    simp [h]
  simp [Sail.BitVec.access, h0]




variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : CPU} {u : SailMachine}

def failLog (e : Env) (a : Args) := [quiet e (cut (shape a)+48),quiet e (cut (shape a)+50)]

def publishLog (e : Env) (a : Args) :=
  quiet e (cut (shape a)+18) :: wr e (cut (shape a)+20) (header a+8) ::
    quiet e (cut (shape a)+24) :: copyLog e a 0 24

theorem reject (ha : admitted e m a) (bad : ¬sufficient a)
    (h : Ready e m a (cut (shape a)+48) u s) :
    Runs e m a u s (failLog e a) :=
  finish1 ha h (failed bad (fun q => h.frame q (fun w => bad w.1))).1

theorem commitRow (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (h : Ready e m a (cut (shape a)+18) u s) (ptr : s.reg 10 = addr a.state)
    (src : s.reg 11 = addr a.deposit) (head : s.reg 5 = addr (header a))
    (cur : s.reg 6 = addr (a.start+a.count*192)) (count : s.reg 7 = addr a.count)
    (len : s.reg 30 = addr 192) :
    Runs e m a u s (publishLog e a) := by
  refine putShort ha h _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode18 _ u h.board) rfl 7 (by decide)
    (s.reg 7 + 1) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h.agree h.board 2
      (cInc 7 1) (addi 7 7 1) 7 _ rfl (exec_ITYPE _ s (h.agree.regs.next _) 1 7 7 .ADDI)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 mem1 val1 keep1
  have loc : s1.reg 5 + ((8 : BitVec 12).signExtend 64) = addr (header a+8) := by
    rw [keep1 5 (by decide),head];exact (BitVec.ofNat_add ..).symm
  have value : s1.reg 7 = addr (a.count+1) := by
    rw [val1,count];exact (BitVec.ofNat_add ..).symm
  have fit := he.headerFit (by decide : 8+8 ≤ 24)
  have aligned : (header a+8)%8 = 0 := by
    have := he.stateAligned
    have := he.bounds
    unfold header;omega
  have window : RAMWindow (addr (header a+8)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact ha.2.2.1.offset (by decide)
  refine storeStep ha h1 7 5 8 (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode20 _ u1 h1.board) _ loc fit aligned window
    (fun _ hw => ⟨ok,.inl hw⟩) _ value _ ?_
  intro u2 s2 h2 mem2 keep2
  have filled : Filled m a 0 s2.mem := by
    refine ⟨h2.frame,⟨he.bounds.2.2.2.2.2.2,?_⟩,fun _ hj => by omega⟩
    rw [mem2,u64At_store64Mem _ _ _ fit]
    exact Nat.mod_eq_of_lt he.bounds.2.2.2.2.2.2
  refine putShort ha h2 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode24 _ u2 h2.board) rfl 6 (by decide)
    (s2.reg 6+s2.reg 10) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h2.agree h2.board 2
      (cAdd 6 10) (alu 6 6 10 .ADD) 6 _ rfl (exec_RTYPE _ s2 (h2.agree.regs.next _) 10 6 6 .ADD)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u3 s3 h3 mem3 val3 keep3
  apply copy ha he ok 23 0 rfl u3 s3 h3 (mem3.symm ▸ filled)
  · rw [keep3 11 (by decide),keep2,keep1 11 (by decide),src];rfl
  · rw [val3,keep2,keep2,keep1 6 (by decide),keep1 10 (by decide),cur,ptr,BitVec.add_comm,← BitVec.ofNat_add];rfl
  · rw [keep3 30 (by decide),keep2,keep1 30 (by decide),len]

end Lantern.Proofs.RISCV64.AppendPendingDeposit
