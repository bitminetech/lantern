import LanternProofs.BlockRoom.Backend
import LanternProofs.X86_64.BlockRoom.Frame
namespace Lantern.X86_64.BlockRoom

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BlockRoom Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 14000000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem blockBuilderRows (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).builderRows s →
    ∃ t, (if a.room 88 96 a.growth.builders then (backend e m a).payments t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBuilderRows a .x86_64) := by
  intro s538 hb hs
  obtain ⟨h538,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vb := he.parent hb
  have vq := he.execution (parentExecution a hb)
  have vp := vb.builders
  have capacity : a.room 88 96 a.growth.builders ↔ (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8 := (wordCapacity a 88 12 a.growth.builders).symm
  simp only [capacity]
  obtain ⟨s542,E538⟩ : ∃ t, t = step i538 s538 := ⟨_,rfl⟩
  have L538 : s538.regs.get .r8 + 64 = addr (a.query+64) := by rw [arg3] <;> exact addrPlus _ 64
  have A538 : accessOf i538 s538 = [⟨false,addr (a.query+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i538,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L538
  have p538 := atom ha h538 (op:=i538) rfl (by change 542 ≤ 868;decide) E538 rfl rfl rfl (.read (a.query+64)) A538
  obtain ⟨T538,U538,k538⟩ := i538Write h538.atPc E538
  obtain ⟨h542,m538⟩ := h538.same T538
  have v538 : s542.regs.get .r11 = addr (a.growth.builders) := by rw [U538,L538,h538.read ha he (he.bodyWord (by unfold Args.query;omega) (by have := vb.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (vb.buildersEq)] <;> rfl
  obtain ⟨s546,E542⟩ : ∃ t, t = step i542 s542 := ⟨_,rfl⟩
  have L542 : s542.regs.get .r10 + 88 = addr (a.table+88) := by rw [((k538 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 88
  have A542 : accessOf i542 s542 = [⟨false,addr (a.table+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i542,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L542
  have p542 := atom ha h542 (op:=i542) rfl (by change 546 ≤ 868;decide) E542 rfl rfl rfl (.read (a.table+88)) A542
  obtain ⟨T542,U542,k542⟩ := i542Write h542.atPc E542
  obtain ⟨h546,m542⟩ := h542.same T542
  have v542 : s546.regs.get .rcx = addr (a.field 88) := by rw [U542,L542,h542.read ha he (he.tableWord 88 (by decide) (by decide)) (he.layout 88 (by decide) (by decide))] <;> rfl
  obtain ⟨s549,E546⟩ : ∃ t, t = step i546 s546 := ⟨_,rfl⟩
  have p546 := atom ha h546 (op:=i546) rfl (by change 549 ≤ 868;decide) E546 rfl rfl rfl .none rfl
  obtain ⟨T546,U546,k546⟩ := i546Write h546.atPc E546
  obtain ⟨h549,m546⟩ := h546.same T546
  have v546 : s549.regs.get .rcx = addr (a.slot 88) := by rw [U546,v542,((k542 .rdi (by decide)).trans ((k538 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s553,E549⟩ : ∃ t, t = step i549 s549 := ⟨_,rfl⟩
  have L549 : s549.regs.get .r10 + 96 = addr (a.table+96) := by rw [((k546 .r10 (by decide)).trans ((k542 .r10 (by decide)).trans ((k538 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 96
  have A549 : accessOf i549 s549 = [⟨false,addr (a.table+96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i549,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L549
  have p549 := atom ha h549 (op:=i549) rfl (by change 553 ≤ 868;decide) E549 rfl rfl rfl (.read (a.table+96)) A549
  obtain ⟨T549,U549,k549⟩ := i549Write h549.atPc E549
  obtain ⟨h553,m549⟩ := h549.same T549
  have v549 : s553.regs.get .rdx = addr (a.field 96) := by rw [U549,L549,h549.read ha he (he.tableWord 96 (by decide) (by decide)) (he.layout 96 (by decide) (by decide))] <;> rfl
  obtain ⟨s556,E553⟩ : ∃ t, t = step i553 s553 := ⟨_,rfl⟩
  have p553 := atom ha h553 (op:=i553) rfl (by change 556 ≤ 868;decide) E553 rfl rfl rfl .none rfl
  obtain ⟨T553,U553,k553⟩ := i553Write h553.atPc E553
  obtain ⟨h556,m553⟩ := h553.same T553
  have v553 : s556.regs.get .rdx = addr (a.slot 96) := by rw [U553,v549,((k549 .rdi (by decide)).trans ((k546 .rdi (by decide)).trans ((k542 .rdi (by decide)).trans ((k538 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s559,E556⟩ : ∃ t, t = step i556 s556 := ⟨_,rfl⟩
  have L556 : s556.regs.get .rdx = addr (a.slot 96) := by rw [v553]
  have A556 : accessOf i556 s556 = [⟨false,addr (a.slot 96),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i556,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L556
  have p556 := atom ha h556 (op:=i556) rfl (by change 559 ≤ 868;decide) E556 rfl rfl rfl (.read (a.slot 96)) A556
  obtain ⟨T556,U556,k556⟩ := i556Write h556.atPc E556
  obtain ⟨h559,m556⟩ := h556.same T556
  have v556 : s559.regs.get .rdx = addr (a.first 96) := by rw [U556,L556,h556.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s562,E559⟩ : ∃ t, t = step i559 s559 := ⟨_,rfl⟩
  have L559 : s559.regs.get .rcx = addr (a.slot 88) := by rw [((k556 .rcx (by decide)).trans ((k553 .rcx (by decide)).trans ((k549 .rcx (by decide)).trans v546)))]
  have A559 : accessOf i559 s559 = [⟨false,addr (a.slot 88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i559,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L559
  have p559 := atom ha h559 (op:=i559) rfl (by change 562 ≤ 868;decide) E559 rfl rfl rfl (.read (a.slot 88)) A559
  obtain ⟨T559,U559,k559⟩ := i559Write h559.atPc E559
  obtain ⟨h562,m559⟩ := h559.same T559
  have v559 : s562.regs.get .rax = addr (a.first 88) := by rw [U559,L559,h559.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s565,E562⟩ : ∃ t, t = step i562 s562 := ⟨_,rfl⟩
  have p562 := atom ha h562 (op:=i562) rfl (by change 565 ≤ 868;decide) E562 rfl rfl rfl .none rfl
  obtain ⟨T562,U562,k562⟩ := i562Write h562.atPc E562
  obtain ⟨h565,m562⟩ := h562.same T562
  have v562 : s565.regs.get .rdx = addr (a.space 88) := by rw [U562,((k559 .rdx (by decide)).trans v556),v559,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s569,E565⟩ : ∃ t, t = step i565 s565 := ⟨_,rfl⟩
  have L565 : s565.regs.get .rcx + 8 = addr (a.slot 88+8) := by rw [((k562 .rcx (by decide)).trans ((k559 .rcx (by decide)).trans ((k556 .rcx (by decide)).trans ((k553 .rcx (by decide)).trans ((k549 .rcx (by decide)).trans v546)))))] <;> exact addrPlus _ 8
  have A565 : accessOf i565 s565 = [⟨false,addr (a.slot 88+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i565,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L565
  have p565 := atom ha h565 (op:=i565) rfl (by change 569 ≤ 868;decide) E565 rfl rfl rfl (.read (a.slot 88+8)) A565
  obtain ⟨T565,U565,k565⟩ := i565Write h565.atPc E565
  obtain ⟨h569,m565⟩ := h565.same T565
  have v565 : s569.regs.get .rax = addr (a.count 88) := by rw [U565,L565,h565.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s572,E569⟩ : ∃ t, t = step i569 s569 := ⟨_,rfl⟩
  have p569 := atom ha h569 (op:=i569) rfl (by change 572 ≤ 868;decide) E569 rfl rfl rfl .none rfl
  obtain ⟨T569,U569,k569⟩ := i569Write h569.atPc E569
  obtain ⟨h572,m569⟩ := h569.same T569
  have v569 : s572.regs.get .rax = addr (a.count 88+a.growth.builders) := by rw [U569,v565,((k565 .r11 (by decide)).trans ((k562 .r11 (by decide)).trans ((k559 .r11 (by decide)).trans ((k556 .r11 (by decide)).trans ((k553 .r11 (by decide)).trans ((k549 .r11 (by decide)).trans ((k546 .r11 (by decide)).trans ((k542 .r11 (by decide)).trans v538)))))))),addrPlus] <;> rfl
  obtain ⟨s576,E572⟩ : ∃ t, t = step i572 s572 := ⟨_,rfl⟩
  have p572 := atom ha h572 (op:=i572) rfl (by change 576 ≤ 868;decide) E572 rfl rfl rfl .none rfl
  obtain ⟨T572,U572,k572⟩ := i572Write h572.atPc E572
  obtain ⟨h576,m572⟩ := h572.same T572
  have v572 : s576.regs.get .rdx = addr (a.space 88 / 8) := by rw [U572,((k569 .rdx (by decide)).trans ((k565 .rdx (by decide)).trans v562)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s581,E576⟩ : ∃ t, t = step i576 s576 := ⟨_,rfl⟩
  have p576 := atom ha h576 (op:=i576) rfl (by change 581 ≤ 868;decide) E576 rfl rfl rfl .none rfl
  obtain ⟨T576,U576,k576⟩ := i576Write h576.atPc E576
  obtain ⟨h581,m576⟩ := h576.same T576
  have v576 : s581.regs.get .rcx = addr (12) := by rw [U576] <;> rfl
  obtain ⟨s585,E581⟩ : ∃ t, t = step i581 s581 := ⟨_,rfl⟩
  have p581 := atom ha h581 (op:=i581) rfl (by change 585 ≤ 868;decide) E581 rfl rfl rfl .none rfl
  obtain ⟨T581,U581,k581⟩ := i581Write h581.atPc E581
  obtain ⟨h585,m581⟩ := h581.same T581
  have v581 : s585.regs.get .rax = addr ((a.count 88+a.growth.builders)*12) := by rw [U581,((k576 .rax (by decide)).trans ((k572 .rax (by decide)).trans v569)),v576,addrMul] <;> rfl
  obtain ⟨s588,E585⟩ : ∃ t, t = step i585 s585 := ⟨_,rfl⟩
  have p585 := atom ha h585 (op:=i585) rfl (by change 588 ≤ 868;decide) E585 rfl rfl rfl .none rfl
  obtain ⟨T585,F585,k585⟩ := i585Write h585.atPc E585
  obtain ⟨h588,m585⟩ := h585.same T585
  by_cases ok : (a.count 88+a.growth.builders)*12 ≤ a.space 88 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s594,E588⟩ : ∃ t, t = step i588 s588 := ⟨_,rfl⟩
    have p588 := atom ha h588 (op:=i588) rfl (by change 594 ≤ 868;decide) E588 rfl rfl rfl .none rfl
    have flag588 : Cc.eval .b s588.flags = false := by
      rw [F585,((k581 .rdx (by decide)).trans ((k576 .rdx (by decide)).trans v572)),v581,below _ _ (vp.wordsLt he) (need88 he vp vb.bound)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T588,k588,_⟩ := jump588 ha h588.atPc h588.guard E588 false flag588
    obtain ⟨h594,m588⟩ := h588.same T588
    exact ⟨s594,⟨h594,
        ((congrArg (fun b => b.get .rdi) k588).trans ((congrArg (fun b => b.get .rdi) k585).trans ((k581 .rdi (by decide)).trans ((k576 .rdi (by decide)).trans ((k572 .rdi (by decide)).trans ((k569 .rdi (by decide)).trans ((k565 .rdi (by decide)).trans ((k562 .rdi (by decide)).trans ((k559 .rdi (by decide)).trans ((k556 .rdi (by decide)).trans ((k553 .rdi (by decide)).trans ((k549 .rdi (by decide)).trans ((k546 .rdi (by decide)).trans ((k542 .rdi (by decide)).trans ((k538 .rdi (by decide)).trans arg0))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k588).trans ((congrArg (fun b => b.get .rsi) k585).trans ((k581 .rsi (by decide)).trans ((k576 .rsi (by decide)).trans ((k572 .rsi (by decide)).trans ((k569 .rsi (by decide)).trans ((k565 .rsi (by decide)).trans ((k562 .rsi (by decide)).trans ((k559 .rsi (by decide)).trans ((k556 .rsi (by decide)).trans ((k553 .rsi (by decide)).trans ((k549 .rsi (by decide)).trans ((k546 .rsi (by decide)).trans ((k542 .rsi (by decide)).trans ((k538 .rsi (by decide)).trans arg1))))))))))))))),
        ((congrArg (fun b => b.get .r10) k588).trans ((congrArg (fun b => b.get .r10) k585).trans ((k581 .r10 (by decide)).trans ((k576 .r10 (by decide)).trans ((k572 .r10 (by decide)).trans ((k569 .r10 (by decide)).trans ((k565 .r10 (by decide)).trans ((k562 .r10 (by decide)).trans ((k559 .r10 (by decide)).trans ((k556 .r10 (by decide)).trans ((k553 .r10 (by decide)).trans ((k549 .r10 (by decide)).trans ((k546 .r10 (by decide)).trans ((k542 .r10 (by decide)).trans ((k538 .r10 (by decide)).trans arg2))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k588).trans ((congrArg (fun b => b.get .rbx) k585).trans ((k581 .rbx (by decide)).trans ((k576 .rbx (by decide)).trans ((k572 .rbx (by decide)).trans ((k569 .rbx (by decide)).trans ((k565 .rbx (by decide)).trans ((k562 .rbx (by decide)).trans ((k559 .rbx (by decide)).trans ((k556 .rbx (by decide)).trans ((k553 .rbx (by decide)).trans ((k549 .rbx (by decide)).trans ((k546 .rbx (by decide)).trans ((k542 .rbx (by decide)).trans ((k538 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k588).trans ((congrArg (fun b => b.get .rbp) k585).trans ((k581 .rbp (by decide)).trans ((k576 .rbp (by decide)).trans ((k572 .rbp (by decide)).trans ((k569 .rbp (by decide)).trans ((k565 .rbp (by decide)).trans ((k562 .rbp (by decide)).trans ((k559 .rbp (by decide)).trans ((k556 .rbp (by decide)).trans ((k553 .rbp (by decide)).trans ((k549 .rbp (by decide)).trans ((k546 .rbp (by decide)).trans ((k542 .rbp (by decide)).trans ((k538 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k588).trans ((congrArg (fun b => b.get .r12) k585).trans ((k581 .r12 (by decide)).trans ((k576 .r12 (by decide)).trans ((k572 .r12 (by decide)).trans ((k569 .r12 (by decide)).trans ((k565 .r12 (by decide)).trans ((k562 .r12 (by decide)).trans ((k559 .r12 (by decide)).trans ((k556 .r12 (by decide)).trans ((k553 .r12 (by decide)).trans ((k549 .r12 (by decide)).trans ((k546 .r12 (by decide)).trans ((k542 .r12 (by decide)).trans ((k538 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k588).trans ((congrArg (fun b => b.get .r13) k585).trans ((k581 .r13 (by decide)).trans ((k576 .r13 (by decide)).trans ((k572 .r13 (by decide)).trans ((k569 .r13 (by decide)).trans ((k565 .r13 (by decide)).trans ((k562 .r13 (by decide)).trans ((k559 .r13 (by decide)).trans ((k556 .r13 (by decide)).trans ((k553 .r13 (by decide)).trans ((k549 .r13 (by decide)).trans ((k546 .r13 (by decide)).trans ((k542 .r13 (by decide)).trans ((k538 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k588).trans ((congrArg (fun b => b.get .r14) k585).trans ((k581 .r14 (by decide)).trans ((k576 .r14 (by decide)).trans ((k572 .r14 (by decide)).trans ((k569 .r14 (by decide)).trans ((k565 .r14 (by decide)).trans ((k562 .r14 (by decide)).trans ((k559 .r14 (by decide)).trans ((k556 .r14 (by decide)).trans ((k553 .r14 (by decide)).trans ((k549 .r14 (by decide)).trans ((k546 .r14 (by decide)).trans ((k542 .r14 (by decide)).trans ((k538 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k588).trans ((congrArg (fun b => b.get .r15) k585).trans ((k581 .r15 (by decide)).trans ((k576 .r15 (by decide)).trans ((k572 .r15 (by decide)).trans ((k569 .r15 (by decide)).trans ((k565 .r15 (by decide)).trans ((k562 .r15 (by decide)).trans ((k559 .r15 (by decide)).trans ((k556 .r15 (by decide)).trans ((k553 .r15 (by decide)).trans ((k549 .r15 (by decide)).trans ((k546 .r15 (by decide)).trans ((k542 .r15 (by decide)).trans ((k538 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m588).trans ((congrArg Mem.read m585).trans ((congrArg Mem.read m581).trans ((congrArg Mem.read m576).trans ((congrArg Mem.read m572).trans ((congrArg Mem.read m569).trans ((congrArg Mem.read m565).trans ((congrArg Mem.read m562).trans ((congrArg Mem.read m559).trans ((congrArg Mem.read m556).trans ((congrArg Mem.read m553).trans ((congrArg Mem.read m549).trans ((congrArg Mem.read m546).trans ((congrArg Mem.read m542).trans ((congrArg Mem.read m538).trans mem)))))))))))))))⟩,
      (p538.join (p542.join (p546.join (p549.join (p553.join (p556.join (p559.join (p562.join (p565.join (p569.join (p572.join (p576.join (p581.join (p585.join p588))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E588⟩ : ∃ t, t = step i588 s588 := ⟨_,rfl⟩
    have p588 := atom ha h588 (op:=i588) rfl (by change 594 ≤ 868;decide) E588 rfl rfl rfl .none rfl
    have flag588 : Cc.eval .b s588.flags = true := by
      rw [F585,((k581 .rdx (by decide)).trans ((k576 .rdx (by decide)).trans v572)),v581,below _ _ (vp.wordsLt he) (need88 he vp vb.bound)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T588,k588,_⟩ := jump588 ha h588.atPc h588.guard E588 true flag588
    obtain ⟨h862,m588⟩ := h588.same T588
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k588).trans ((congrArg (fun b => b.get .rbx) k585).trans ((k581 .rbx (by decide)).trans ((k576 .rbx (by decide)).trans ((k572 .rbx (by decide)).trans ((k569 .rbx (by decide)).trans ((k565 .rbx (by decide)).trans ((k562 .rbx (by decide)).trans ((k559 .rbx (by decide)).trans ((k556 .rbx (by decide)).trans ((k553 .rbx (by decide)).trans ((k549 .rbx (by decide)).trans ((k546 .rbx (by decide)).trans ((k542 .rbx (by decide)).trans ((k538 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k588).trans ((congrArg (fun b => b.get .rbp) k585).trans ((k581 .rbp (by decide)).trans ((k576 .rbp (by decide)).trans ((k572 .rbp (by decide)).trans ((k569 .rbp (by decide)).trans ((k565 .rbp (by decide)).trans ((k562 .rbp (by decide)).trans ((k559 .rbp (by decide)).trans ((k556 .rbp (by decide)).trans ((k553 .rbp (by decide)).trans ((k549 .rbp (by decide)).trans ((k546 .rbp (by decide)).trans ((k542 .rbp (by decide)).trans ((k538 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k588).trans ((congrArg (fun b => b.get .r12) k585).trans ((k581 .r12 (by decide)).trans ((k576 .r12 (by decide)).trans ((k572 .r12 (by decide)).trans ((k569 .r12 (by decide)).trans ((k565 .r12 (by decide)).trans ((k562 .r12 (by decide)).trans ((k559 .r12 (by decide)).trans ((k556 .r12 (by decide)).trans ((k553 .r12 (by decide)).trans ((k549 .r12 (by decide)).trans ((k546 .r12 (by decide)).trans ((k542 .r12 (by decide)).trans ((k538 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k588).trans ((congrArg (fun b => b.get .r13) k585).trans ((k581 .r13 (by decide)).trans ((k576 .r13 (by decide)).trans ((k572 .r13 (by decide)).trans ((k569 .r13 (by decide)).trans ((k565 .r13 (by decide)).trans ((k562 .r13 (by decide)).trans ((k559 .r13 (by decide)).trans ((k556 .r13 (by decide)).trans ((k553 .r13 (by decide)).trans ((k549 .r13 (by decide)).trans ((k546 .r13 (by decide)).trans ((k542 .r13 (by decide)).trans ((k538 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k588).trans ((congrArg (fun b => b.get .r14) k585).trans ((k581 .r14 (by decide)).trans ((k576 .r14 (by decide)).trans ((k572 .r14 (by decide)).trans ((k569 .r14 (by decide)).trans ((k565 .r14 (by decide)).trans ((k562 .r14 (by decide)).trans ((k559 .r14 (by decide)).trans ((k556 .r14 (by decide)).trans ((k553 .r14 (by decide)).trans ((k549 .r14 (by decide)).trans ((k546 .r14 (by decide)).trans ((k542 .r14 (by decide)).trans ((k538 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k588).trans ((congrArg (fun b => b.get .r15) k585).trans ((k581 .r15 (by decide)).trans ((k576 .r15 (by decide)).trans ((k572 .r15 (by decide)).trans ((k569 .r15 (by decide)).trans ((k565 .r15 (by decide)).trans ((k562 .r15 (by decide)).trans ((k559 .r15 (by decide)).trans ((k556 .r15 (by decide)).trans ((k553 .r15 (by decide)).trans ((k549 .r15 (by decide)).trans ((k546 .r15 (by decide)).trans ((k542 .r15 (by decide)).trans ((k538 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m588).trans ((congrArg Mem.read m585).trans ((congrArg Mem.read m581).trans ((congrArg Mem.read m576).trans ((congrArg Mem.read m572).trans ((congrArg Mem.read m569).trans ((congrArg Mem.read m565).trans ((congrArg Mem.read m562).trans ((congrArg Mem.read m559).trans ((congrArg Mem.read m556).trans ((congrArg Mem.read m553).trans ((congrArg Mem.read m549).trans ((congrArg Mem.read m546).trans ((congrArg Mem.read m542).trans ((congrArg Mem.read m538).trans mem)))))))))))))))⟩,
      (p538.join (p542.join (p546.join (p549.join (p553.join (p556.join (p559.join (p562.join (p565.join (p569.join (p572.join (p576.join (p581.join (p585.join p588))))))))))))))⟩

end Lantern.X86_64.BlockRoom
