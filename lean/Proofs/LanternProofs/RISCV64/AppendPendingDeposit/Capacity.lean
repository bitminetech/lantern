import LanternProofs.RISCV64.AppendPendingDeposit.Commit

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




variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : CPU} {u : SailMachine}

def roomLog (e : Env) (a : Args) :=
  quiet e (cut (shape a)) :: quiet e (cut (shape a)+4) :: quiet e (cut (shape a)+8) ::
    quiet e (cut (shape a)+10) :: quiet e (cut (shape a)+14) ::
      if 192 ≤ room a then publishLog e a else failLog e a

theorem checkCapacity (ha : admitted e m a) (he : Entry m a) (valid : allowed a = true)
    (h : Ready e m a (cut (shape a)) u s) (ptr : s.reg 10 = addr a.state)
    (src : s.reg 11 = addr a.deposit) (head : s.reg 5 = addr (header a))
    (start : s.reg 6 = addr a.start) (count : s.reg 7 = addr a.count)
    (next : s.reg 28 = addr a.next) :
    Runs e m a u s (roomLog e a) := by
  refine putStep ha h _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode0 _ u h.board) rfl 30 (by decide) (addr 192) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := lantern_store_size.retireAddi u s h.agree h.board 30 0 192
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 mem1 val1 keep1
  refine putStep ha h1 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode4 _ u1 h1.board) rfl 29 (by decide)
    (addr (a.count*192)) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h1.agree h1.board 4 product 29 _
      (exec_MUL _ s1 (h1.agree.regs.next _) 30 7 29 lantern_store_size.mulOp)
    have eq : cpuStep s1 product = cpuPut (cpuAdvance s1 4) 29 (addr (a.count*192)) := by
      change cpuPut (cpuAdvance s1 4) 29 (mult_to_bits_half (l := 64) .Signed .Signed (s1.reg 7) (s1.reg 30) .Low) = _
      rw [lantern_initialize_beacon_state_from_eth1_size.mulLowExact,keep1 7 (by decide),count,val1]
      unfold addr;rw [BitVec.ofNat_mul]
    change StateAgrees e.canRead w (cpuStep s1 product) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq,rfl⟩
  intro u2 s2 h2 mem2 val2 keep2
  refine putShort ha h2 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode8 _ u2 h2.board) rfl 6 (by decide)
    (s2.reg 6+s2.reg 29) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h2.agree h2.board 2
      (cAdd 6 29) (alu 6 6 29 .ADD) 6 _ rfl (exec_RTYPE _ s2 (h2.agree.regs.next _) 29 6 6 .ADD)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u3 s3 h3 mem3 val3 keep3
  have cur : s3.reg 6 = addr (a.start+a.count*192) := by
    rw [val3,val2,keep2 6 (by decide),keep1 6 (by decide),start,← BitVec.ofNat_add]
  refine putStep ha h3 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode10 _ u3 h3.board) rfl 28 (by decide)
    (s3.reg 28-s3.reg 6) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h3.agree h3.board 4 (alu 28 28 6 .SUB) 28 _
      (exec_RTYPE _ s3 (h3.agree.regs.next _) 6 28 28 .SUB)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u4 s4 h4 mem4 val4 keep4
  have left : s4.reg 28 = addr (room a) := by
    rw [val4,cur,keep3 28 (by decide),keep2 28 (by decide),keep1 28 (by decide),next,he.roomEq]
  have len : s4.reg 30 = addr 192 := by
    rw [keep4 30 (by decide),keep3 30 (by decide),keep2 30 (by decide),val1]
  let target := if 192 ≤ room a then cut (shape a)+18 else cut (shape a)+48
  refine branch ha h4 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decode14 _ u4 h4.board) rfl rfl target ?_ _ ?_
  · have dest : s4.pc + (34#13).signExtend 64 = pcAt e (cut (shape a)+48) := by
      rw [h4.pc,pcAt,pcAt,BitVec.add_assoc];cases shape a <;> rfl
    have even : Sail.BitVec.access (s4.pc + (34#13).signExtend 64) 0 = 0#1 := by
      apply access0_of_mod2
      have al := h4.even ha (by cases shape a <;> decide) (by cases shape a <;> decide)
      rw [BitVec.toNat_add];change (s4.pc.toNat + 34) % 2^64 % 2 = 0;omega
    obtain ⟨w,rt,bd,ag,sys⟩ := lantern_store_size.retireBltu u4 s4 h4.agree h4.board 28 30 34 even
    have eq : cpuStep s4 (br 28 30 34 .BLTU) = {s4 with pc := pcAt e target} := by
      change (if decide ((s4.reg 28).toNat < (s4.reg 30).toNat) then {s4 with pc := s4.pc + (34#13).signExtend 64}
        else cpuAdvance s4 4) = _
      rw [left,len,he.roomNat,show (addr 192).toNat = 192 from rfl,dest]
      unfold target
      by_cases ok : 192 ≤ room a
      · rw [ite_eq_right (by simp [Nat.not_lt.mpr ok]),ite_eq_left ok]
        unfold cpuAdvance;rw [h4.pc,pcAt,pcAt,BitVec.add_assoc];cases shape a <;> rfl
      · rw [ite_eq_left (by simp [Nat.lt_of_not_ge ok]),ite_eq_right ok]
    change StateAgrees e.canRead w (cpuStep s4 (br 28 30 34 .BLTU)) at ag
    rw [eq] at ag
    exact ⟨w,rt,bd,ag,sys,eq⟩
  intro w hw
  by_cases ok : 192 ≤ room a
  · simp only [target,ite_eq_left ok] at hw ⊢
    apply commitRow ha he ⟨valid,ok⟩ hw
    · change s4.reg 10 = _
      rw [keep4 10 (by decide),keep3 10 (by decide),keep2 10 (by decide),keep1 10 (by decide),ptr]
    · change s4.reg 11 = _
      rw [keep4 11 (by decide),keep3 11 (by decide),keep2 11 (by decide),keep1 11 (by decide),src]
    · change s4.reg 5 = _
      rw [keep4 5 (by decide),keep3 5 (by decide),keep2 5 (by decide),keep1 5 (by decide),head]
    · exact (keep4 6 (by decide)).trans cur
    · change s4.reg 7 = _
      rw [keep4 7 (by decide),keep3 7 (by decide),keep2 7 (by decide),keep1 7 (by decide),count]
    · exact len
  · simp only [target,ite_eq_right ok] at hw ⊢
    exact reject ha (fun hs => ok hs.2) hw

end Lantern.Proofs.RISCV64.AppendPendingDeposit
