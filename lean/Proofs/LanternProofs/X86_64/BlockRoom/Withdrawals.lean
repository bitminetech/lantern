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

theorem blockWithdrawals (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).withdrawals s →
    ∃ t, (if a.room 72 24 a.growth.withdrawals then (backend e m a).consolidations t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksWithdrawals a .x86_64) := by
  intro s413 hq hs
  obtain ⟨h413,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.withdrawals
  have capacity : a.room 72 24 a.growth.withdrawals ↔ (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8 := (wordCapacity a 72 3 a.growth.withdrawals).symm
  simp only [capacity]
  obtain ⟨s417,E413⟩ : ∃ t, t = step i413 s413 := ⟨_,rfl⟩
  have L413 : s413.regs.get .r8 + 32 = addr (a.query+32) := by rw [arg3] <;> exact addrPlus _ 32
  have A413 : accessOf i413 s413 = [⟨false,addr (a.query+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i413,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L413
  have p413 := atom ha h413 (op:=i413) rfl (by change 417 ≤ 868;decide) E413 rfl rfl rfl (.read (a.query+32)) A413
  obtain ⟨T413,U413,k413⟩ := i413Write h413.atPc E413
  obtain ⟨h417,m413⟩ := h413.same T413
  have v413 : s417.regs.get .r11 = addr (a.growth.withdrawals) := by rw [U413,L413,h413.read ha he (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (vq.withdraw)] <;> rfl
  obtain ⟨s421,E417⟩ : ∃ t, t = step i417 s417 := ⟨_,rfl⟩
  have L417 : s417.regs.get .r10 + 72 = addr (a.table+72) := by rw [((k413 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 72
  have A417 : accessOf i417 s417 = [⟨false,addr (a.table+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i417,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L417
  have p417 := atom ha h417 (op:=i417) rfl (by change 421 ≤ 868;decide) E417 rfl rfl rfl (.read (a.table+72)) A417
  obtain ⟨T417,U417,k417⟩ := i417Write h417.atPc E417
  obtain ⟨h421,m417⟩ := h417.same T417
  have v417 : s421.regs.get .rcx = addr (a.field 72) := by rw [U417,L417,h417.read ha he (he.tableWord 72 (by decide) (by decide)) (he.layout 72 (by decide) (by decide))] <;> rfl
  obtain ⟨s424,E421⟩ : ∃ t, t = step i421 s421 := ⟨_,rfl⟩
  have p421 := atom ha h421 (op:=i421) rfl (by change 424 ≤ 868;decide) E421 rfl rfl rfl .none rfl
  obtain ⟨T421,U421,k421⟩ := i421Write h421.atPc E421
  obtain ⟨h424,m421⟩ := h421.same T421
  have v421 : s424.regs.get .rcx = addr (a.slot 72) := by rw [U421,v417,((k417 .rdi (by decide)).trans ((k413 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s428,E424⟩ : ∃ t, t = step i424 s424 := ⟨_,rfl⟩
  have L424 : s424.regs.get .r10 + 80 = addr (a.table+80) := by rw [((k421 .r10 (by decide)).trans ((k417 .r10 (by decide)).trans ((k413 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 80
  have A424 : accessOf i424 s424 = [⟨false,addr (a.table+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i424,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L424
  have p424 := atom ha h424 (op:=i424) rfl (by change 428 ≤ 868;decide) E424 rfl rfl rfl (.read (a.table+80)) A424
  obtain ⟨T424,U424,k424⟩ := i424Write h424.atPc E424
  obtain ⟨h428,m424⟩ := h424.same T424
  have v424 : s428.regs.get .rdx = addr (a.field 80) := by rw [U424,L424,h424.read ha he (he.tableWord 80 (by decide) (by decide)) (he.layout 80 (by decide) (by decide))] <;> rfl
  obtain ⟨s431,E428⟩ : ∃ t, t = step i428 s428 := ⟨_,rfl⟩
  have p428 := atom ha h428 (op:=i428) rfl (by change 431 ≤ 868;decide) E428 rfl rfl rfl .none rfl
  obtain ⟨T428,U428,k428⟩ := i428Write h428.atPc E428
  obtain ⟨h431,m428⟩ := h428.same T428
  have v428 : s431.regs.get .rdx = addr (a.slot 80) := by rw [U428,v424,((k424 .rdi (by decide)).trans ((k421 .rdi (by decide)).trans ((k417 .rdi (by decide)).trans ((k413 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s434,E431⟩ : ∃ t, t = step i431 s431 := ⟨_,rfl⟩
  have L431 : s431.regs.get .rdx = addr (a.slot 80) := by rw [v428]
  have A431 : accessOf i431 s431 = [⟨false,addr (a.slot 80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i431,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L431
  have p431 := atom ha h431 (op:=i431) rfl (by change 434 ≤ 868;decide) E431 rfl rfl rfl (.read (a.slot 80)) A431
  obtain ⟨T431,U431,k431⟩ := i431Write h431.atPc E431
  obtain ⟨h434,m431⟩ := h431.same T431
  have v431 : s434.regs.get .rdx = addr (a.first 80) := by rw [U431,L431,h431.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s437,E434⟩ : ∃ t, t = step i434 s434 := ⟨_,rfl⟩
  have L434 : s434.regs.get .rcx = addr (a.slot 72) := by rw [((k431 .rcx (by decide)).trans ((k428 .rcx (by decide)).trans ((k424 .rcx (by decide)).trans v421)))]
  have A434 : accessOf i434 s434 = [⟨false,addr (a.slot 72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i434,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L434
  have p434 := atom ha h434 (op:=i434) rfl (by change 437 ≤ 868;decide) E434 rfl rfl rfl (.read (a.slot 72)) A434
  obtain ⟨T434,U434,k434⟩ := i434Write h434.atPc E434
  obtain ⟨h437,m434⟩ := h434.same T434
  have v434 : s437.regs.get .rax = addr (a.first 72) := by rw [U434,L434,h434.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s440,E437⟩ : ∃ t, t = step i437 s437 := ⟨_,rfl⟩
  have p437 := atom ha h437 (op:=i437) rfl (by change 440 ≤ 868;decide) E437 rfl rfl rfl .none rfl
  obtain ⟨T437,U437,k437⟩ := i437Write h437.atPc E437
  obtain ⟨h440,m437⟩ := h437.same T437
  have v437 : s440.regs.get .rdx = addr (a.space 72) := by rw [U437,((k434 .rdx (by decide)).trans v431),v434,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s444,E440⟩ : ∃ t, t = step i440 s440 := ⟨_,rfl⟩
  have L440 : s440.regs.get .rcx + 8 = addr (a.slot 72+8) := by rw [((k437 .rcx (by decide)).trans ((k434 .rcx (by decide)).trans ((k431 .rcx (by decide)).trans ((k428 .rcx (by decide)).trans ((k424 .rcx (by decide)).trans v421)))))] <;> exact addrPlus _ 8
  have A440 : accessOf i440 s440 = [⟨false,addr (a.slot 72+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i440,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L440
  have p440 := atom ha h440 (op:=i440) rfl (by change 444 ≤ 868;decide) E440 rfl rfl rfl (.read (a.slot 72+8)) A440
  obtain ⟨T440,U440,k440⟩ := i440Write h440.atPc E440
  obtain ⟨h444,m440⟩ := h440.same T440
  have v440 : s444.regs.get .rax = addr (a.count 72) := by rw [U440,L440,h440.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s447,E444⟩ : ∃ t, t = step i444 s444 := ⟨_,rfl⟩
  have p444 := atom ha h444 (op:=i444) rfl (by change 447 ≤ 868;decide) E444 rfl rfl rfl .none rfl
  obtain ⟨T444,U444,k444⟩ := i444Write h444.atPc E444
  obtain ⟨h447,m444⟩ := h444.same T444
  have v444 : s447.regs.get .rax = addr (a.count 72+a.growth.withdrawals) := by rw [U444,v440,((k440 .r11 (by decide)).trans ((k437 .r11 (by decide)).trans ((k434 .r11 (by decide)).trans ((k431 .r11 (by decide)).trans ((k428 .r11 (by decide)).trans ((k424 .r11 (by decide)).trans ((k421 .r11 (by decide)).trans ((k417 .r11 (by decide)).trans v413)))))))),addrPlus] <;> rfl
  obtain ⟨s451,E447⟩ : ∃ t, t = step i447 s447 := ⟨_,rfl⟩
  have p447 := atom ha h447 (op:=i447) rfl (by change 451 ≤ 868;decide) E447 rfl rfl rfl .none rfl
  obtain ⟨T447,U447,k447⟩ := i447Write h447.atPc E447
  obtain ⟨h451,m447⟩ := h447.same T447
  have v447 : s451.regs.get .rdx = addr (a.space 72 / 8) := by rw [U447,((k444 .rdx (by decide)).trans ((k440 .rdx (by decide)).trans v437)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s456,E451⟩ : ∃ t, t = step i451 s451 := ⟨_,rfl⟩
  have p451 := atom ha h451 (op:=i451) rfl (by change 456 ≤ 868;decide) E451 rfl rfl rfl .none rfl
  obtain ⟨T451,U451,k451⟩ := i451Write h451.atPc E451
  obtain ⟨h456,m451⟩ := h451.same T451
  have v451 : s456.regs.get .rcx = addr (3) := by rw [U451] <;> rfl
  obtain ⟨s460,E456⟩ : ∃ t, t = step i456 s456 := ⟨_,rfl⟩
  have p456 := atom ha h456 (op:=i456) rfl (by change 460 ≤ 868;decide) E456 rfl rfl rfl .none rfl
  obtain ⟨T456,U456,k456⟩ := i456Write h456.atPc E456
  obtain ⟨h460,m456⟩ := h456.same T456
  have v456 : s460.regs.get .rax = addr ((a.count 72+a.growth.withdrawals)*3) := by rw [U456,((k451 .rax (by decide)).trans ((k447 .rax (by decide)).trans v444)),v451,addrMul] <;> rfl
  obtain ⟨s463,E460⟩ : ∃ t, t = step i460 s460 := ⟨_,rfl⟩
  have p460 := atom ha h460 (op:=i460) rfl (by change 463 ≤ 868;decide) E460 rfl rfl rfl .none rfl
  obtain ⟨T460,F460,k460⟩ := i460Write h460.atPc E460
  obtain ⟨h463,m460⟩ := h460.same T460
  by_cases ok : (a.count 72+a.growth.withdrawals)*3 ≤ a.space 72 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s469,E463⟩ : ∃ t, t = step i463 s463 := ⟨_,rfl⟩
    have p463 := atom ha h463 (op:=i463) rfl (by change 469 ≤ 868;decide) E463 rfl rfl rfl .none rfl
    have flag463 : Cc.eval .b s463.flags = false := by
      rw [F460,((k456 .rdx (by decide)).trans ((k451 .rdx (by decide)).trans v447)),v456,below _ _ (vp.wordsLt he) (need72 he vp vq.sizes.2)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T463,k463,_⟩ := jump463 ha h463.atPc h463.guard E463 false flag463
    obtain ⟨h469,m463⟩ := h463.same T463
    exact ⟨s469,⟨h469,
        ((congrArg (fun b => b.get .rdi) k463).trans ((congrArg (fun b => b.get .rdi) k460).trans ((k456 .rdi (by decide)).trans ((k451 .rdi (by decide)).trans ((k447 .rdi (by decide)).trans ((k444 .rdi (by decide)).trans ((k440 .rdi (by decide)).trans ((k437 .rdi (by decide)).trans ((k434 .rdi (by decide)).trans ((k431 .rdi (by decide)).trans ((k428 .rdi (by decide)).trans ((k424 .rdi (by decide)).trans ((k421 .rdi (by decide)).trans ((k417 .rdi (by decide)).trans ((k413 .rdi (by decide)).trans arg0))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k463).trans ((congrArg (fun b => b.get .rsi) k460).trans ((k456 .rsi (by decide)).trans ((k451 .rsi (by decide)).trans ((k447 .rsi (by decide)).trans ((k444 .rsi (by decide)).trans ((k440 .rsi (by decide)).trans ((k437 .rsi (by decide)).trans ((k434 .rsi (by decide)).trans ((k431 .rsi (by decide)).trans ((k428 .rsi (by decide)).trans ((k424 .rsi (by decide)).trans ((k421 .rsi (by decide)).trans ((k417 .rsi (by decide)).trans ((k413 .rsi (by decide)).trans arg1))))))))))))))),
        ((congrArg (fun b => b.get .r10) k463).trans ((congrArg (fun b => b.get .r10) k460).trans ((k456 .r10 (by decide)).trans ((k451 .r10 (by decide)).trans ((k447 .r10 (by decide)).trans ((k444 .r10 (by decide)).trans ((k440 .r10 (by decide)).trans ((k437 .r10 (by decide)).trans ((k434 .r10 (by decide)).trans ((k431 .r10 (by decide)).trans ((k428 .r10 (by decide)).trans ((k424 .r10 (by decide)).trans ((k421 .r10 (by decide)).trans ((k417 .r10 (by decide)).trans ((k413 .r10 (by decide)).trans arg2))))))))))))))),
        ((congrArg (fun b => b.get .r8) k463).trans ((congrArg (fun b => b.get .r8) k460).trans ((k456 .r8 (by decide)).trans ((k451 .r8 (by decide)).trans ((k447 .r8 (by decide)).trans ((k444 .r8 (by decide)).trans ((k440 .r8 (by decide)).trans ((k437 .r8 (by decide)).trans ((k434 .r8 (by decide)).trans ((k431 .r8 (by decide)).trans ((k428 .r8 (by decide)).trans ((k424 .r8 (by decide)).trans ((k421 .r8 (by decide)).trans ((k417 .r8 (by decide)).trans ((k413 .r8 (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k463).trans ((congrArg (fun b => b.get .rbx) k460).trans ((k456 .rbx (by decide)).trans ((k451 .rbx (by decide)).trans ((k447 .rbx (by decide)).trans ((k444 .rbx (by decide)).trans ((k440 .rbx (by decide)).trans ((k437 .rbx (by decide)).trans ((k434 .rbx (by decide)).trans ((k431 .rbx (by decide)).trans ((k428 .rbx (by decide)).trans ((k424 .rbx (by decide)).trans ((k421 .rbx (by decide)).trans ((k417 .rbx (by decide)).trans ((k413 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k463).trans ((congrArg (fun b => b.get .rbp) k460).trans ((k456 .rbp (by decide)).trans ((k451 .rbp (by decide)).trans ((k447 .rbp (by decide)).trans ((k444 .rbp (by decide)).trans ((k440 .rbp (by decide)).trans ((k437 .rbp (by decide)).trans ((k434 .rbp (by decide)).trans ((k431 .rbp (by decide)).trans ((k428 .rbp (by decide)).trans ((k424 .rbp (by decide)).trans ((k421 .rbp (by decide)).trans ((k417 .rbp (by decide)).trans ((k413 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k463).trans ((congrArg (fun b => b.get .r12) k460).trans ((k456 .r12 (by decide)).trans ((k451 .r12 (by decide)).trans ((k447 .r12 (by decide)).trans ((k444 .r12 (by decide)).trans ((k440 .r12 (by decide)).trans ((k437 .r12 (by decide)).trans ((k434 .r12 (by decide)).trans ((k431 .r12 (by decide)).trans ((k428 .r12 (by decide)).trans ((k424 .r12 (by decide)).trans ((k421 .r12 (by decide)).trans ((k417 .r12 (by decide)).trans ((k413 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k463).trans ((congrArg (fun b => b.get .r13) k460).trans ((k456 .r13 (by decide)).trans ((k451 .r13 (by decide)).trans ((k447 .r13 (by decide)).trans ((k444 .r13 (by decide)).trans ((k440 .r13 (by decide)).trans ((k437 .r13 (by decide)).trans ((k434 .r13 (by decide)).trans ((k431 .r13 (by decide)).trans ((k428 .r13 (by decide)).trans ((k424 .r13 (by decide)).trans ((k421 .r13 (by decide)).trans ((k417 .r13 (by decide)).trans ((k413 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k463).trans ((congrArg (fun b => b.get .r14) k460).trans ((k456 .r14 (by decide)).trans ((k451 .r14 (by decide)).trans ((k447 .r14 (by decide)).trans ((k444 .r14 (by decide)).trans ((k440 .r14 (by decide)).trans ((k437 .r14 (by decide)).trans ((k434 .r14 (by decide)).trans ((k431 .r14 (by decide)).trans ((k428 .r14 (by decide)).trans ((k424 .r14 (by decide)).trans ((k421 .r14 (by decide)).trans ((k417 .r14 (by decide)).trans ((k413 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k463).trans ((congrArg (fun b => b.get .r15) k460).trans ((k456 .r15 (by decide)).trans ((k451 .r15 (by decide)).trans ((k447 .r15 (by decide)).trans ((k444 .r15 (by decide)).trans ((k440 .r15 (by decide)).trans ((k437 .r15 (by decide)).trans ((k434 .r15 (by decide)).trans ((k431 .r15 (by decide)).trans ((k428 .r15 (by decide)).trans ((k424 .r15 (by decide)).trans ((k421 .r15 (by decide)).trans ((k417 .r15 (by decide)).trans ((k413 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m463).trans ((congrArg Mem.read m460).trans ((congrArg Mem.read m456).trans ((congrArg Mem.read m451).trans ((congrArg Mem.read m447).trans ((congrArg Mem.read m444).trans ((congrArg Mem.read m440).trans ((congrArg Mem.read m437).trans ((congrArg Mem.read m434).trans ((congrArg Mem.read m431).trans ((congrArg Mem.read m428).trans ((congrArg Mem.read m424).trans ((congrArg Mem.read m421).trans ((congrArg Mem.read m417).trans ((congrArg Mem.read m413).trans mem)))))))))))))))⟩,
      (p413.join (p417.join (p421.join (p424.join (p428.join (p431.join (p434.join (p437.join (p440.join (p444.join (p447.join (p451.join (p456.join (p460.join p463))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E463⟩ : ∃ t, t = step i463 s463 := ⟨_,rfl⟩
    have p463 := atom ha h463 (op:=i463) rfl (by change 469 ≤ 868;decide) E463 rfl rfl rfl .none rfl
    have flag463 : Cc.eval .b s463.flags = true := by
      rw [F460,((k456 .rdx (by decide)).trans ((k451 .rdx (by decide)).trans v447)),v456,below _ _ (vp.wordsLt he) (need72 he vp vq.sizes.2)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T463,k463,_⟩ := jump463 ha h463.atPc h463.guard E463 true flag463
    obtain ⟨h862,m463⟩ := h463.same T463
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k463).trans ((congrArg (fun b => b.get .rbx) k460).trans ((k456 .rbx (by decide)).trans ((k451 .rbx (by decide)).trans ((k447 .rbx (by decide)).trans ((k444 .rbx (by decide)).trans ((k440 .rbx (by decide)).trans ((k437 .rbx (by decide)).trans ((k434 .rbx (by decide)).trans ((k431 .rbx (by decide)).trans ((k428 .rbx (by decide)).trans ((k424 .rbx (by decide)).trans ((k421 .rbx (by decide)).trans ((k417 .rbx (by decide)).trans ((k413 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k463).trans ((congrArg (fun b => b.get .rbp) k460).trans ((k456 .rbp (by decide)).trans ((k451 .rbp (by decide)).trans ((k447 .rbp (by decide)).trans ((k444 .rbp (by decide)).trans ((k440 .rbp (by decide)).trans ((k437 .rbp (by decide)).trans ((k434 .rbp (by decide)).trans ((k431 .rbp (by decide)).trans ((k428 .rbp (by decide)).trans ((k424 .rbp (by decide)).trans ((k421 .rbp (by decide)).trans ((k417 .rbp (by decide)).trans ((k413 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k463).trans ((congrArg (fun b => b.get .r12) k460).trans ((k456 .r12 (by decide)).trans ((k451 .r12 (by decide)).trans ((k447 .r12 (by decide)).trans ((k444 .r12 (by decide)).trans ((k440 .r12 (by decide)).trans ((k437 .r12 (by decide)).trans ((k434 .r12 (by decide)).trans ((k431 .r12 (by decide)).trans ((k428 .r12 (by decide)).trans ((k424 .r12 (by decide)).trans ((k421 .r12 (by decide)).trans ((k417 .r12 (by decide)).trans ((k413 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k463).trans ((congrArg (fun b => b.get .r13) k460).trans ((k456 .r13 (by decide)).trans ((k451 .r13 (by decide)).trans ((k447 .r13 (by decide)).trans ((k444 .r13 (by decide)).trans ((k440 .r13 (by decide)).trans ((k437 .r13 (by decide)).trans ((k434 .r13 (by decide)).trans ((k431 .r13 (by decide)).trans ((k428 .r13 (by decide)).trans ((k424 .r13 (by decide)).trans ((k421 .r13 (by decide)).trans ((k417 .r13 (by decide)).trans ((k413 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k463).trans ((congrArg (fun b => b.get .r14) k460).trans ((k456 .r14 (by decide)).trans ((k451 .r14 (by decide)).trans ((k447 .r14 (by decide)).trans ((k444 .r14 (by decide)).trans ((k440 .r14 (by decide)).trans ((k437 .r14 (by decide)).trans ((k434 .r14 (by decide)).trans ((k431 .r14 (by decide)).trans ((k428 .r14 (by decide)).trans ((k424 .r14 (by decide)).trans ((k421 .r14 (by decide)).trans ((k417 .r14 (by decide)).trans ((k413 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k463).trans ((congrArg (fun b => b.get .r15) k460).trans ((k456 .r15 (by decide)).trans ((k451 .r15 (by decide)).trans ((k447 .r15 (by decide)).trans ((k444 .r15 (by decide)).trans ((k440 .r15 (by decide)).trans ((k437 .r15 (by decide)).trans ((k434 .r15 (by decide)).trans ((k431 .r15 (by decide)).trans ((k428 .r15 (by decide)).trans ((k424 .r15 (by decide)).trans ((k421 .r15 (by decide)).trans ((k417 .r15 (by decide)).trans ((k413 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m463).trans ((congrArg Mem.read m460).trans ((congrArg Mem.read m456).trans ((congrArg Mem.read m451).trans ((congrArg Mem.read m447).trans ((congrArg Mem.read m444).trans ((congrArg Mem.read m440).trans ((congrArg Mem.read m437).trans ((congrArg Mem.read m434).trans ((congrArg Mem.read m431).trans ((congrArg Mem.read m428).trans ((congrArg Mem.read m424).trans ((congrArg Mem.read m421).trans ((congrArg Mem.read m417).trans ((congrArg Mem.read m413).trans mem)))))))))))))))⟩,
      (p413.join (p417.join (p421.join (p424.join (p428.join (p431.join (p434.join (p437.join (p440.join (p444.join (p447.join (p451.join (p456.join (p460.join p463))))))))))))))⟩

end Lantern.X86_64.BlockRoom
