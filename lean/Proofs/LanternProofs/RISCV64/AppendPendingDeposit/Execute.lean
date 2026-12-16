import LanternProofs.RISCV64.AppendPendingDeposit.Capacity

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

def guardLog (e : Env) (a : Args) :=
  if (shape a).capped then
    quiet e (first (shape a)+18) :: quiet e (first (shape a)+22) ::
      if a.count < 134217728 then roomLog e a else failLog e a
  else roomLog e a

theorem guard (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a (first (shape a)+18) u s) (ptr : s.reg 10 = addr a.state)
    (src : s.reg 11 = addr a.deposit) (head : s.reg 5 = addr (header a))
    (start : s.reg 6 = addr a.start) (count : s.reg 7 = addr a.count)
    (next : s.reg 28 = addr a.next) :
    Runs e m a u s (guardLog e a) := by
  by_cases cap : (shape a).capped = true
  · have cutEq : cut (shape a) = first (shape a)+26 := by simp [cut,cap]
    rw [guardLog,ite_eq_left cap]
    refine putStep ha h _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by generalize shape a = k at cap ⊢;cases k <;> first | decide | contradiction) (decodeF18 _ u h.board cap) rfl 29 (by decide) (addr 134217728) [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr h.agree h.board 4 (lui 29 0x8000) 29 _ (exec_LUI _ 0x8000 29)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro u1 s1 h1 mem1 val1 keep1
    let target := if a.count < 134217728 then cut (shape a) else cut (shape a)+48
    refine branch ha h1 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by generalize shape a = k at cap ⊢;cases k <;> first | decide | contradiction) (decodeF22 _ u1 h1.board cap) rfl rfl target ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireBgeu u1 s1 h1.agree h1.board 7 29 52
        (by decide) (h1.even ha (by cases shape a <;> decide) (by cases shape a <;> decide))
      have eq : cpuStep s1 (br 7 29 52 .BGEU) = {s1 with pc := pcAt e target} := by
        change (if decide ((s1.reg 29).toNat ≤ (s1.reg 7).toNat) then {s1 with pc := s1.pc + (52#13).signExtend 64}
          else cpuAdvance s1 4) = _
        rw [val1,keep1 7 (by decide),count,he.countNat,show (addr 134217728).toNat = 134217728 from rfl]
        unfold target
        by_cases good : a.count < 134217728
        · rw [ite_eq_right (by simp [Nat.not_le.mpr good]),ite_eq_left good,cutEq]
          unfold cpuAdvance;rw [h1.pc,pcAt,pcAt,BitVec.add_assoc];cases shape a <;> rfl
        · rw [ite_eq_left (by simp [Nat.le_of_not_gt good]),ite_eq_right good,cutEq,h1.pc,pcAt,pcAt,BitVec.add_assoc]
          cases shape a <;> rfl
      change StateAgrees e.canRead w (cpuStep s1 (br 7 29 52 .BGEU)) at ag
      rw [eq] at ag
      exact ⟨w,rt,bd,ag,sys,eq⟩
    intro w hw
    by_cases good : a.count < 134217728
    · simp only [target,ite_eq_left good] at hw ⊢
      apply checkCapacity ha he ((shape_allowed a).mpr (.inr good)) hw
      · exact (keep1 10 (by decide)).trans ptr
      · exact (keep1 11 (by decide)).trans src
      · exact (keep1 5 (by decide)).trans head
      · exact (keep1 6 (by decide)).trans start
      · exact (keep1 7 (by decide)).trans count
      · exact (keep1 28 (by decide)).trans next
    · simp only [target,ite_eq_right good] at hw ⊢
      exact reject ha (fun ok => by have := (shape_allowed a).mp ok.1;simp [cap,good] at this) hw
  · rw [guardLog,ite_eq_right cap]
    exact checkCapacity ha he ((shape_allowed a).mpr (.inl (by simp [cap])))
      (by simp only [cut,ite_eq_right cap];exact h) ptr src head start count next

def headerLog (e : Env) (a : Args) :=
  quiet e (first (shape a)) :: quiet e (first (shape a)+4) ::
    rd e (first (shape a)+6) (header a) :: rd e (first (shape a)+10) (header a+8) ::
    rd e (first (shape a)+14) (header a+16) :: guardLog e a

def high (k : Shape) : Addr := if first k = 4 then 0x29c000 else 0x3000

theorem readQueue (ha : admitted e m a) (he : Entry m a)
    (h : Ready e m a (first (shape a)) u s) (ptr : s.reg 10 = addr a.state)
    (src : s.reg 11 = addr a.deposit) (hi : s.reg 5 = high (shape a)) (mem : s.mem = m) :
    Runs e m a u s (headerLog e a) := by
  have win (j : Nat) (lim : j+8 ≤ 24) : RAMWindow (addr (header a+j)) 8 := by
    unfold addr;rw [BitVec.ofNat_add];exact ha.2.2.1.offset lim
  have al (j : Nat) (hj : j%8=0) : (header a+j)%8=0 := by
    have := he.stateAligned
    have := he.bounds
    unfold header;omega
  refine putStep ha h _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decodeLow _ u h.board) rfl 5 (by decide)
    (s.reg 5+(BitVec.ofNat 12 (shape a).offset).signExtend 64) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := lantern_store_size.retireAddi u s h.agree h.board 5 5 (BitVec.ofNat 12 (shape a).offset)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u1 s1 h1 mem1 val1 keep1
  have fieldVal : s1.reg 5 = addr (field a) := by
    rw [val1,hi,← shape_offset]
    cases shape a <;> rfl
  refine putShort ha h1 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decodeF4 _ u1 h1.board) rfl 5 (by decide)
    (s1.reg 5+s1.reg 10) [] ?_ _ ?_
  · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded h1.agree h1.board 2
      (cAdd 5 10) (alu 5 5 10 .ADD) 5 _ rfl (exec_RTYPE _ s1 (h1.agree.regs.next _) 10 5 5 .ADD)
    exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
  intro u2 s2 h2 mem2 val2 keep2
  have head2 : s2.reg 5 = addr (header a) := by
    rw [val2,fieldVal,keep1 10 (by decide),ptr,BitVec.add_comm,← BitVec.ofNat_add];rfl
  refine putStep ha h2 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decodeF6 _ u2 h2.board) rfl 6 (by decide)
    (addr a.start) [⟨false,addr (header a+0),8⟩] ?_ _ ?_
  · refine loadField ha h2 6 5 0 (header a+0) (by rw [head2];exact (BitVec.ofNat_add ..).symm)
      (he.headerFit (by decide)) (al _ (by decide)) (win _ (by decide)) (fun _ => he.readHeader (by decide)) _ ?_
    rw [mem2,mem1,mem];exact he.startEq
  intro u3 s3 h3 mem3 val3 keep3
  have head3 := (keep3 5 (by decide)).trans head2
  refine putStep ha h3 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decodeF10 _ u3 h3.board) rfl 7 (by decide)
    (addr a.count) [⟨false,addr (header a+8),8⟩] ?_ _ ?_
  · refine loadField ha h3 7 5 8 (header a+8) (by rw [head3];exact (BitVec.ofNat_add ..).symm)
      (he.headerFit (by decide)) (al _ (by decide)) (win _ (by decide)) (fun _ => he.readHeader (by decide)) _ ?_
    rw [mem3,mem2,mem1,mem];exact he.countEq
  intro u4 s4 h4 mem4 val4 keep4
  have head4 := (keep4 5 (by decide)).trans head3
  refine putStep ha h4 _ (by cases shape a <;> decide) (by cases shape a <;> decide) (by cases shape a <;> decide) (decodeF14 _ u4 h4.board) rfl 28 (by decide)
    (addr a.next) [⟨false,addr (header a+16),8⟩] ?_ _ ?_
  · refine loadField ha h4 28 5 16 (header a+16) (by rw [head4];exact (BitVec.ofNat_add ..).symm)
      (he.headerFit (by decide)) (al _ (by decide)) (win _ (by decide)) (fun _ => he.readHeader (by decide)) _ ?_
    rw [mem4,mem3,mem2,mem1,mem];exact he.nextEq
  intro u5 s5 h5 mem5 val5 keep5
  have head5 := (keep5 5 (by decide)).trans head4

  apply guard ha he h5 _ _ head5 _ _ val5
  · rw [keep5 10 (by decide),keep4 10 (by decide),keep3 10 (by decide),keep2 10 (by decide),keep1 10 (by decide),ptr]
  · rw [keep5 11 (by decide),keep4 11 (by decide),keep3 11 (by decide),keep2 11 (by decide),keep1 11 (by decide),src]
  · rw [keep5 6 (by decide),keep4 6 (by decide),val3]
  · rw [keep5 7 (by decide),val4]

def footprint (e : Env) (a : Args) := quiet e 0 :: headerLog e a

theorem execution (ha : admitted e m a) (he : Entry m a) :
    Runs e m a e.sail e.cpu (footprint e a) := by
  have h := ha.2.1
  have ag : StateAgrees e.canRead e.sail e.cpu := by rw [← ha.1.view];exact h.view
  have bd : ScalarBoard e.sail := ha.1.board ▸ h.board
  have pc : e.cpu.pc = pcAt e 0 := by rw [h.pc,ha.1.entryOffset];rfl
  have ptr : e.cpu.reg 10 = addr a.state := h.argRegs 0 (by simp [argsList])
  have src : e.cpu.reg 11 = addr a.deposit := h.argRegs 1 (by simp [argsList])
  have mem : e.cpu.mem = m := funext h.memory
  have H : Ready e m a 0 e.sail e.cpu := ⟨pc,fun q _ => h.memory q,fun _ _ _ _ _ _ _ _ _ => rfl,ag,bd⟩
  by_cases cap : first (shape a) = 4
  · refine putStep ha H _ (by cases shape a <;> decide) (by decide) (by generalize shape a = k at cap ⊢;cases k <;> first | decide | contradiction) (decodeHi _ e.sail bd cap) rfl 5 (by decide) 0x29c000 [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := retireGpr ag bd 4 (lui 5 0x29c) 5 _ (exec_LUI _ 0x29c 5)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro w t ht mt val keep
    exact readQueue ha he (u := w) (s := t) (by rw [cap];exact ht) ((keep _ (by decide)).trans ptr)
      ((keep _ (by decide)).trans src) (by rw [high,ite_eq_left cap];exact val) (mt.trans mem)
  · have small : first (shape a) = 2 := by generalize shape a = k at cap ⊢;cases k <;> first | rfl | contradiction
    refine putShort ha H _ (by cases shape a <;> decide) (by decide) (by generalize shape a = k at cap ⊢;cases k <;> first | decide | contradiction) (decodeShort _ e.sail bd small) rfl 5 (by decide) 0x3000 [] ?_ _ ?_
    · obtain ⟨w,rt,bd,ag,sys⟩ := PtcVote.retireGprExpanded ag bd 2 cLui (lui 5 3) 5 _ rfl (exec_LUI _ 3 5)
      exact ⟨w,rt,bd,ag,sys,rfl,rfl⟩
    intro w t ht mt val keep
    exact readQueue ha he (u := w) (s := t) (by rw [small];exact ht) ((keep _ (by decide)).trans ptr)
      ((keep _ (by decide)).trans src) (by rw [high,ite_eq_right cap];exact val) (mt.trans mem)

end Lantern.Proofs.RISCV64.AppendPendingDeposit
