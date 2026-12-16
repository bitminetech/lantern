import LanternProofs.RISCV64.AppendPendingDeposit.Ready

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




variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {u : SailMachine} {s : CPU} {i : Nat}

theorem Ready.even (h : Ready e m a i u s) (ha : admitted e m a)
    (align : i%2=0) (lim : i+4 ≤ bodyLen (shape a)) : s.pc.toNat % 2 = 0 := by
  have p := h.code ha
  have := p.aligned
  rw [h.pc,pcAt,pcNat p (by unfold fetchLen;omega)]
  omega

theorem branch (ha : admitted e m a) (h : Ready e m a i u s) (op : instruction)
    (lim : i+4 ≤ bodyLen (shape a)) (align : i%2=0)
    (wide : isRVC (half (shape a) i) = false) (dec : Dec32 (shape a) u i op)
    (nr : isRetIns op = false) (na : accesses s op = []) (j : Nat)
    (rt : ∃ w, (retireScalar 4 op).run u = .ok true w ∧ ScalarBoard w ∧
      StateAgrees e.canRead w {s with pc := pcAt e j} ∧ SystemRegistersAgree u w ∧
      cpuStep s op = {s with pc := pcAt e j})
    (log : List Event) (next : ∀ w, Ready e m a j w {s with pc := pcAt e j} →
      Runs e m a w {s with pc := pcAt e j} log) : Runs e m a u s (quiet e i :: log) := by
  obtain ⟨w,rt,bd,ag,sys,cpu⟩ := rt
  have step := step32 h.agree h.board (h.code ha) i align lim h.pc op wide dec rt
  have obs : (⟨s.pc,s.reg 2,accesses s op,none⟩ : Event) = quiet e i :=
    Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,na,rfl⟩
  obtain ⟨f,wk,abi,sys',rest⟩ := next w ⟨rfl,h.frame,h.saved,ag,bd⟩
  exact ⟨f,toNext (e := e) step ag cpu nr obs wk,abi,sys.trans sys',rest⟩

def copyLog (e : Env) (a : Args) (j : Nat) : Nat → List Event
  | 0 => [quiet e (cut (shape a)+44),quiet e (cut (shape a)+46)]
  | n+1 => rd e (cut (shape a)+26) (a.deposit+j) :: wr e (cut (shape a)+30) (dst a+j) ::
      quiet e (cut (shape a)+34) :: quiet e (cut (shape a)+36) ::
      quiet e (cut (shape a)+38) :: quiet e (cut (shape a)+40) :: copyLog e a (j+8) n

theorem copy (ha : admitted e m a) (he : Entry m a) (ok : sufficient a)
    (n j : Nat) (total : j+8*(n+1)=192) (u : SailMachine) (s : CPU)
    (h : Ready e m a (cut (shape a)+26) u s) (filled : Filled m a j s.mem)
    (src : s.reg 11 = addr (a.deposit+j)) (dest : s.reg 6 = addr (dst a+j))
    (count : s.reg 30 = addr (8*(n+1))) :
    Runs e m a u s (copyLog e a j (n+1)) := by
  induction n using Nat.strongRecOn generalizing j u s with
  | ind n ih =>
    have bound : j+8 ≤ 192 := by omega
    have js : j%8 = 0 := by omega
    have sa := he.depositAligned
    have da := he.dstAligned
    have sf : Fits (a.deposit+j) 8 := by
      have := he.depositFit
      unfold Fits at *;omega
    have sw : RAMWindow (addr (a.deposit+j)) 8 := by
      unfold addr;rw [BitVec.ofNat_add];exact ha.2.2.2.1.offset bound
    have dw : RAMWindow (addr (dst a+j)) 8 := by
      unfold addr;rw [BitVec.ofNat_add];exact (ha.2.2.2.2 ok).offset bound
    let value := u64At m (a.deposit+j)
    rw [copyLog]
    refine putStep ha h _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode26 _ u h.board) rfl 29 (by decide)
      (addr value) [⟨false,addr (a.deposit+j),8⟩] ?_ _ ?_
    · exact loadField ha h 29 11 0 (a.deposit+j) (by rw [src];exact BitVec.add_zero _)
        sf (by omega) sw (fun p hp => .inr (by unfold Within at *;omega)) value
        (filled.sourceWord he bound)
    intro u1 s1 h1 mem1 val1 keep1
    refine storeStep ha h1 29 6 0 (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode30 _ u1 h1.board) (dst a+j)
      (by rw [keep1 6 (by decide),dest];exact BitVec.add_zero _) (he.storeFits ok bound)
      (by omega) dw (fun _ => offsetWrite ok bound) (addr value) val1 _ ?_
    intro u2 s2 h2 mem2 keep2
    have data : Filled m a (j+8) s2.mem := by
      rw [mem2,mem1]
      apply filled.word he ok bound
      · rw [u64At_store64Mem _ _ _ (he.storeFits ok bound)]
        exact Nat.mod_eq_of_lt (SeenSize.u64At_lt _ _)
      · exact store64Mem_outside _ _ _ (he.storeFits ok bound)
    refine putShort ha h2 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode34 _ u2 h2.board) rfl 11 (by decide)
      (s2.reg 11 + 8) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h2.agree h2.board 2
        (cInc 11 8) (addi 11 11 8) 11 _ rfl
        (exec_ITYPE _ s2 (h2.agree.regs.next _) 8 11 11 .ADDI)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u3 s3 h3 mem3 val3 keep3
    refine putShort ha h3 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode36 _ u3 h3.board) rfl 6 (by decide)
      (s3.reg 6 + 8) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h3.agree h3.board 2
        (cInc 6 8) (addi 6 6 8) 6 _ rfl
        (exec_ITYPE _ s3 (h3.agree.regs.next _) 8 6 6 .ADDI)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u4 s4 h4 mem4 val4 keep4
    refine putShort ha h4 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode38 _ u4 h4.board) rfl 30 (by decide)
      (s4.reg 30 + (-8)) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h4.agree h4.board 2
        (cInc 30 (-8)) (addi 30 30 (-8)) 30 _ rfl
        (exec_ITYPE _ s4 (h4.agree.regs.next _) (-8) 30 30 .ADDI)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u5 s5 h5 mem5 val5 keep5

    have cnt : s5.reg 30 = addr (8*n) := by
      rw [val5,keep4 30 (by decide),keep3 30 (by decide),keep2,keep1 30 (by decide),count,Nat.mul_succ]
      unfold addr;rw [BitVec.ofNat_add,BitVec.add_assoc];exact BitVec.add_zero _
    have transferred : Filled m a (j+8) s5.mem := by rw [mem5,mem4,mem3];exact data
    let target := if n=0 then cut (shape a)+44 else cut (shape a)+26
    refine branch ha h5 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode40 _ u5 h5.board) rfl rfl target ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := lantern_store_size.retireBne u5 s5 h5.agree h5.board 30 0 (-14)
        (by decide) (h5.even ha (by cases shape a <;> decide) (by cases shape a <;> decide))
      have pc : cpuStep s5 (br 30 0 (-14) .BNE) = {s5 with pc := pcAt e target} := by
        have zero : s5.reg 0 = 0 := rfl
        have nz : s5.reg 30 = s5.reg 0 ↔ n=0 := by
          rw [cnt,zero]
          constructor
          · intro eq
            have hn := congrArg BitVec.toNat eq
            rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at hn
            simp at hn;omega
          · intro eq;rw [eq];rfl
        change (if decide (s5.reg 30 ≠ s5.reg 0) then {s5 with pc := s5.pc + ((-14 : BitVec 13).signExtend 64)}
          else cpuAdvance s5 4) = _
        by_cases zn : n=0
        · rw [ite_eq_right (by intro hn;exact (of_decide_eq_true hn) (nz.mpr zn))]
          unfold target cpuAdvance
          rw [ite_eq_left zn,h5.pc]
          unfold pcAt
          rw [BitVec.add_assoc]
          cases shape a <;> rfl
        · rw [ite_eq_left (by simpa using mt nz.mp zn)]
          unfold target;rw [ite_eq_right zn,h5.pc]
          unfold pcAt;rw [BitVec.add_assoc]
          cases shape a <;> rfl
      change StateAgrees e.canRead w (cpuStep s5 (br 30 0 (-14) .BNE)) at ag
      rw [pc] at ag
      exact ⟨w,rt,bd,ag,sys,pc⟩
    intro w hw
    cases n with
    | zero =>
      have endJ : j+8=192 := by omega
      rw [endJ] at transferred
      exact finish0 ha hw (transferred.finish ok).1
    | succ r =>
      apply ih r (by omega) (j+8) (by omega) w _ hw transferred _ _ cnt
      · change s5.reg 11 = _
        rw [keep5 11 (by decide),keep4 11 (by decide),val3,keep2,keep1 11 (by decide),src,← Nat.add_assoc]
        exact (BitVec.ofNat_add ..).symm
      · change s5.reg 6 = _
        rw [keep5 6 (by decide),val4,keep3 6 (by decide),keep2,keep1 6 (by decide),dest,← Nat.add_assoc]
        exact (BitVec.ofNat_add ..).symm

end Lantern.Proofs.RISCV64.AppendPendingDeposit
