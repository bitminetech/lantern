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

theorem blockDeposits (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).deposits s →
    ∃ t, (if a.room 64 192 a.pending then (backend e m a).withdrawals t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksDeposits a .x86_64) := by
  intro s338 hq hs
  obtain ⟨h338,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.deposits
  have capacity : a.room 64 192 a.pending ↔ (a.count 64+a.pending)*24 ≤ a.space 64 / 8 := (wordCapacity a 64 24 a.pending).symm
  simp only [capacity]
  obtain ⟨s341,E338⟩ : ∃ t, t = step i338 s338 := ⟨_,rfl⟩
  have p338 := atom ha h338 (op:=i338) rfl (by change 341 ≤ 868;decide) E338 rfl rfl rfl .none rfl
  obtain ⟨T338,U338,k338⟩ := i338Write h338.atPc E338
  obtain ⟨h341,m338⟩ := h338.same T338
  have v338 : s341.regs.get .r8 = addr (a.body+a.field 56) := by rw [U338,arg4,arg1,BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s344,E341⟩ : ∃ t, t = step i341 s341 := ⟨_,rfl⟩
  have L341 : s341.regs.get .r8 = addr (a.body+a.field 56) := by rw [v338]
  have A341 : accessOf i341 s341 = [⟨false,addr (a.body+a.field 56),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i341,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L341
  have p341 := atom ha h341 (op:=i341) rfl (by change 344 ≤ 868;decide) E341 rfl rfl rfl (.read (a.body+a.field 56)) A341
  obtain ⟨T341,U341,k341⟩ := i341Write h341.atPc E341
  obtain ⟨h344,m341⟩ := h341.same T341
  have v341 : s344.regs.get .r8 = addr (a.requestOffset) := by rw [U341,L341,h341.read ha he (he.bodyWord (by omega) (by have := vq.field;omega) (by have := he.bodyAligned;have := vq.aligned;omega)) (vq.offset)] <;> rfl
  obtain ⟨s347,E344⟩ : ∃ t, t = step i344 s344 := ⟨_,rfl⟩
  have p344 := atom ha h344 (op:=i344) rfl (by change 347 ≤ 868;decide) E344 rfl rfl rfl .none rfl
  obtain ⟨T344,U344,k344⟩ := i344Write h344.atPc E344
  obtain ⟨h347,m344⟩ := h344.same T344
  have v344 : s347.regs.get .r8 = addr (a.query) := by rw [U344,v341,((k341 .rsi (by decide)).trans ((k338 .rsi (by decide)).trans arg1)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s351,E347⟩ : ∃ t, t = step i347 s347 := ⟨_,rfl⟩
  have L347 : s347.regs.get .r8 + 16 = addr (a.query+16) := by rw [v344] <;> exact addrPlus _ 16
  have A347 : accessOf i347 s347 = [⟨false,addr (a.query+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i347,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L347
  have p347 := atom ha h347 (op:=i347) rfl (by change 351 ≤ 868;decide) E347 rfl rfl rfl (.read (a.query+16)) A347
  obtain ⟨T347,U347,k347⟩ := i347Write h347.atPc E347
  obtain ⟨h351,m347⟩ := h347.same T347
  have v347 : s351.regs.get .rcx = addr (a.growth.requests) := by rw [U347,L347,h347.read ha he (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (vq.dep)] <;> rfl
  obtain ⟨s354,E351⟩ : ∃ t, t = step i351 s351 := ⟨_,rfl⟩
  have p351 := atom ha h351 (op:=i351) rfl (by change 354 ≤ 868;decide) E351 rfl rfl rfl .none rfl
  obtain ⟨T351,U351,k351⟩ := i351Write h351.atPc E351
  obtain ⟨h354,m351⟩ := h351.same T351
  have v351 : s354.regs.get .r11 = addr (a.extra+a.growth.requests) := by rw [U351,((k347 .r11 (by decide)).trans ((k344 .r11 (by decide)).trans ((k341 .r11 (by decide)).trans ((k338 .r11 (by decide)).trans arg3)))),v347,addrPlus] <;> rfl
  obtain ⟨s358,E354⟩ : ∃ t, t = step i354 s354 := ⟨_,rfl⟩
  have L354 : s354.regs.get .r8 + 48 = addr (a.query+48) := by rw [((k351 .r8 (by decide)).trans ((k347 .r8 (by decide)).trans v344))] <;> exact addrPlus _ 48
  have A354 : accessOf i354 s354 = [⟨false,addr (a.query+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i354,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L354
  have p354 := atom ha h354 (op:=i354) rfl (by change 358 ≤ 868;decide) E354 rfl rfl rfl (.read (a.query+48)) A354
  obtain ⟨T354,U354,k354⟩ := i354Write h354.atPc E354
  obtain ⟨h358,m354⟩ := h354.same T354
  have v354 : s358.regs.get .rcx = addr (a.growth.consolidations) := by rw [U354,L354,h354.read ha he (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (vq.cons)] <;> rfl
  obtain ⟨s361,E358⟩ : ∃ t, t = step i358 s358 := ⟨_,rfl⟩
  have p358 := atom ha h358 (op:=i358) rfl (by change 361 ≤ 868;decide) E358 rfl rfl rfl .none rfl
  obtain ⟨T358,U358,k358⟩ := i358Write h358.atPc E358
  obtain ⟨h361,m358⟩ := h358.same T358
  have v358 : s361.regs.get .r11 = addr (a.pending) := by rw [U358,((k354 .r11 (by decide)).trans v351),v354,addrPlus] <;> rfl
  obtain ⟨s365,E361⟩ : ∃ t, t = step i361 s361 := ⟨_,rfl⟩
  have L361 : s361.regs.get .r10 + 64 = addr (a.table+64) := by rw [((k358 .r10 (by decide)).trans ((k354 .r10 (by decide)).trans ((k351 .r10 (by decide)).trans ((k347 .r10 (by decide)).trans ((k344 .r10 (by decide)).trans ((k341 .r10 (by decide)).trans ((k338 .r10 (by decide)).trans arg2)))))))] <;> exact addrPlus _ 64
  have A361 : accessOf i361 s361 = [⟨false,addr (a.table+64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i361,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L361
  have p361 := atom ha h361 (op:=i361) rfl (by change 365 ≤ 868;decide) E361 rfl rfl rfl (.read (a.table+64)) A361
  obtain ⟨T361,U361,k361⟩ := i361Write h361.atPc E361
  obtain ⟨h365,m361⟩ := h361.same T361
  have v361 : s365.regs.get .rcx = addr (a.field 64) := by rw [U361,L361,h361.read ha he (he.tableWord 64 (by decide) (by decide)) (he.layout 64 (by decide) (by decide))] <;> rfl
  obtain ⟨s368,E365⟩ : ∃ t, t = step i365 s365 := ⟨_,rfl⟩
  have p365 := atom ha h365 (op:=i365) rfl (by change 368 ≤ 868;decide) E365 rfl rfl rfl .none rfl
  obtain ⟨T365,U365,k365⟩ := i365Write h365.atPc E365
  obtain ⟨h368,m365⟩ := h365.same T365
  have v365 : s368.regs.get .rcx = addr (a.slot 64) := by rw [U365,v361,((k361 .rdi (by decide)).trans ((k358 .rdi (by decide)).trans ((k354 .rdi (by decide)).trans ((k351 .rdi (by decide)).trans ((k347 .rdi (by decide)).trans ((k344 .rdi (by decide)).trans ((k341 .rdi (by decide)).trans ((k338 .rdi (by decide)).trans arg0)))))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s372,E368⟩ : ∃ t, t = step i368 s368 := ⟨_,rfl⟩
  have L368 : s368.regs.get .r10 + 72 = addr (a.table+72) := by rw [((k365 .r10 (by decide)).trans ((k361 .r10 (by decide)).trans ((k358 .r10 (by decide)).trans ((k354 .r10 (by decide)).trans ((k351 .r10 (by decide)).trans ((k347 .r10 (by decide)).trans ((k344 .r10 (by decide)).trans ((k341 .r10 (by decide)).trans ((k338 .r10 (by decide)).trans arg2)))))))))] <;> exact addrPlus _ 72
  have A368 : accessOf i368 s368 = [⟨false,addr (a.table+72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i368,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L368
  have p368 := atom ha h368 (op:=i368) rfl (by change 372 ≤ 868;decide) E368 rfl rfl rfl (.read (a.table+72)) A368
  obtain ⟨T368,U368,k368⟩ := i368Write h368.atPc E368
  obtain ⟨h372,m368⟩ := h368.same T368
  have v368 : s372.regs.get .rdx = addr (a.field 72) := by rw [U368,L368,h368.read ha he (he.tableWord 72 (by decide) (by decide)) (he.layout 72 (by decide) (by decide))] <;> rfl
  obtain ⟨s375,E372⟩ : ∃ t, t = step i372 s372 := ⟨_,rfl⟩
  have p372 := atom ha h372 (op:=i372) rfl (by change 375 ≤ 868;decide) E372 rfl rfl rfl .none rfl
  obtain ⟨T372,U372,k372⟩ := i372Write h372.atPc E372
  obtain ⟨h375,m372⟩ := h372.same T372
  have v372 : s375.regs.get .rdx = addr (a.slot 72) := by rw [U372,v368,((k368 .rdi (by decide)).trans ((k365 .rdi (by decide)).trans ((k361 .rdi (by decide)).trans ((k358 .rdi (by decide)).trans ((k354 .rdi (by decide)).trans ((k351 .rdi (by decide)).trans ((k347 .rdi (by decide)).trans ((k344 .rdi (by decide)).trans ((k341 .rdi (by decide)).trans ((k338 .rdi (by decide)).trans arg0)))))))))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s378,E375⟩ : ∃ t, t = step i375 s375 := ⟨_,rfl⟩
  have L375 : s375.regs.get .rdx = addr (a.slot 72) := by rw [v372]
  have A375 : accessOf i375 s375 = [⟨false,addr (a.slot 72),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i375,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L375
  have p375 := atom ha h375 (op:=i375) rfl (by change 378 ≤ 868;decide) E375 rfl rfl rfl (.read (a.slot 72)) A375
  obtain ⟨T375,U375,k375⟩ := i375Write h375.atPc E375
  obtain ⟨h378,m375⟩ := h375.same T375
  have v375 : s378.regs.get .rdx = addr (a.first 72) := by rw [U375,L375,h375.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s381,E378⟩ : ∃ t, t = step i378 s378 := ⟨_,rfl⟩
  have L378 : s378.regs.get .rcx = addr (a.slot 64) := by rw [((k375 .rcx (by decide)).trans ((k372 .rcx (by decide)).trans ((k368 .rcx (by decide)).trans v365)))]
  have A378 : accessOf i378 s378 = [⟨false,addr (a.slot 64),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i378,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L378
  have p378 := atom ha h378 (op:=i378) rfl (by change 381 ≤ 868;decide) E378 rfl rfl rfl (.read (a.slot 64)) A378
  obtain ⟨T378,U378,k378⟩ := i378Write h378.atPc E378
  obtain ⟨h381,m378⟩ := h378.same T378
  have v378 : s381.regs.get .rax = addr (a.first 64) := by rw [U378,L378,h378.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s384,E381⟩ : ∃ t, t = step i381 s381 := ⟨_,rfl⟩
  have p381 := atom ha h381 (op:=i381) rfl (by change 384 ≤ 868;decide) E381 rfl rfl rfl .none rfl
  obtain ⟨T381,U381,k381⟩ := i381Write h381.atPc E381
  obtain ⟨h384,m381⟩ := h381.same T381
  have v381 : s384.regs.get .rdx = addr (a.space 64) := by rw [U381,((k378 .rdx (by decide)).trans v375),v378,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s388,E384⟩ : ∃ t, t = step i384 s384 := ⟨_,rfl⟩
  have L384 : s384.regs.get .rcx + 8 = addr (a.slot 64+8) := by rw [((k381 .rcx (by decide)).trans ((k378 .rcx (by decide)).trans ((k375 .rcx (by decide)).trans ((k372 .rcx (by decide)).trans ((k368 .rcx (by decide)).trans v365)))))] <;> exact addrPlus _ 8
  have A384 : accessOf i384 s384 = [⟨false,addr (a.slot 64+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i384,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L384
  have p384 := atom ha h384 (op:=i384) rfl (by change 388 ≤ 868;decide) E384 rfl rfl rfl (.read (a.slot 64+8)) A384
  obtain ⟨T384,U384,k384⟩ := i384Write h384.atPc E384
  obtain ⟨h388,m384⟩ := h384.same T384
  have v384 : s388.regs.get .rax = addr (a.count 64) := by rw [U384,L384,h384.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s391,E388⟩ : ∃ t, t = step i388 s388 := ⟨_,rfl⟩
  have p388 := atom ha h388 (op:=i388) rfl (by change 391 ≤ 868;decide) E388 rfl rfl rfl .none rfl
  obtain ⟨T388,U388,k388⟩ := i388Write h388.atPc E388
  obtain ⟨h391,m388⟩ := h388.same T388
  have v388 : s391.regs.get .rax = addr (a.count 64+a.pending) := by rw [U388,v384,((k384 .r11 (by decide)).trans ((k381 .r11 (by decide)).trans ((k378 .r11 (by decide)).trans ((k375 .r11 (by decide)).trans ((k372 .r11 (by decide)).trans ((k368 .r11 (by decide)).trans ((k365 .r11 (by decide)).trans ((k361 .r11 (by decide)).trans v358)))))))),addrPlus] <;> rfl
  obtain ⟨s395,E391⟩ : ∃ t, t = step i391 s391 := ⟨_,rfl⟩
  have p391 := atom ha h391 (op:=i391) rfl (by change 395 ≤ 868;decide) E391 rfl rfl rfl .none rfl
  obtain ⟨T391,U391,k391⟩ := i391Write h391.atPc E391
  obtain ⟨h395,m391⟩ := h391.same T391
  have v391 : s395.regs.get .rdx = addr (a.space 64 / 8) := by rw [U391,((k388 .rdx (by decide)).trans ((k384 .rdx (by decide)).trans v381)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s400,E395⟩ : ∃ t, t = step i395 s395 := ⟨_,rfl⟩
  have p395 := atom ha h395 (op:=i395) rfl (by change 400 ≤ 868;decide) E395 rfl rfl rfl .none rfl
  obtain ⟨T395,U395,k395⟩ := i395Write h395.atPc E395
  obtain ⟨h400,m395⟩ := h395.same T395
  have v395 : s400.regs.get .rcx = addr (24) := by rw [U395] <;> rfl
  obtain ⟨s404,E400⟩ : ∃ t, t = step i400 s400 := ⟨_,rfl⟩
  have p400 := atom ha h400 (op:=i400) rfl (by change 404 ≤ 868;decide) E400 rfl rfl rfl .none rfl
  obtain ⟨T400,U400,k400⟩ := i400Write h400.atPc E400
  obtain ⟨h404,m400⟩ := h400.same T400
  have v400 : s404.regs.get .rax = addr ((a.count 64+a.pending)*24) := by rw [U400,((k395 .rax (by decide)).trans ((k391 .rax (by decide)).trans v388)),v395,addrMul] <;> rfl
  obtain ⟨s407,E404⟩ : ∃ t, t = step i404 s404 := ⟨_,rfl⟩
  have p404 := atom ha h404 (op:=i404) rfl (by change 407 ≤ 868;decide) E404 rfl rfl rfl .none rfl
  obtain ⟨T404,F404,k404⟩ := i404Write h404.atPc E404
  obtain ⟨h407,m404⟩ := h404.same T404
  by_cases ok : (a.count 64+a.pending)*24 ≤ a.space 64 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s413,E407⟩ : ∃ t, t = step i407 s407 := ⟨_,rfl⟩
    have p407 := atom ha h407 (op:=i407) rfl (by change 413 ≤ 868;decide) E407 rfl rfl rfl .none rfl
    have flag407 : Cc.eval .b s407.flags = false := by
      rw [F404,((k400 .rdx (by decide)).trans ((k395 .rdx (by decide)).trans v391)),v400,below _ _ (vp.wordsLt he) (need64 he vp vq.sizes.1)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T407,k407,_⟩ := jump407 ha h407.atPc h407.guard E407 false flag407
    obtain ⟨h413,m407⟩ := h407.same T407
    exact ⟨s413,⟨h413,
        ((congrArg (fun b => b.get .rdi) k407).trans ((congrArg (fun b => b.get .rdi) k404).trans ((k400 .rdi (by decide)).trans ((k395 .rdi (by decide)).trans ((k391 .rdi (by decide)).trans ((k388 .rdi (by decide)).trans ((k384 .rdi (by decide)).trans ((k381 .rdi (by decide)).trans ((k378 .rdi (by decide)).trans ((k375 .rdi (by decide)).trans ((k372 .rdi (by decide)).trans ((k368 .rdi (by decide)).trans ((k365 .rdi (by decide)).trans ((k361 .rdi (by decide)).trans ((k358 .rdi (by decide)).trans ((k354 .rdi (by decide)).trans ((k351 .rdi (by decide)).trans ((k347 .rdi (by decide)).trans ((k344 .rdi (by decide)).trans ((k341 .rdi (by decide)).trans ((k338 .rdi (by decide)).trans arg0))))))))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k407).trans ((congrArg (fun b => b.get .rsi) k404).trans ((k400 .rsi (by decide)).trans ((k395 .rsi (by decide)).trans ((k391 .rsi (by decide)).trans ((k388 .rsi (by decide)).trans ((k384 .rsi (by decide)).trans ((k381 .rsi (by decide)).trans ((k378 .rsi (by decide)).trans ((k375 .rsi (by decide)).trans ((k372 .rsi (by decide)).trans ((k368 .rsi (by decide)).trans ((k365 .rsi (by decide)).trans ((k361 .rsi (by decide)).trans ((k358 .rsi (by decide)).trans ((k354 .rsi (by decide)).trans ((k351 .rsi (by decide)).trans ((k347 .rsi (by decide)).trans ((k344 .rsi (by decide)).trans ((k341 .rsi (by decide)).trans ((k338 .rsi (by decide)).trans arg1))))))))))))))))))))),
        ((congrArg (fun b => b.get .r10) k407).trans ((congrArg (fun b => b.get .r10) k404).trans ((k400 .r10 (by decide)).trans ((k395 .r10 (by decide)).trans ((k391 .r10 (by decide)).trans ((k388 .r10 (by decide)).trans ((k384 .r10 (by decide)).trans ((k381 .r10 (by decide)).trans ((k378 .r10 (by decide)).trans ((k375 .r10 (by decide)).trans ((k372 .r10 (by decide)).trans ((k368 .r10 (by decide)).trans ((k365 .r10 (by decide)).trans ((k361 .r10 (by decide)).trans ((k358 .r10 (by decide)).trans ((k354 .r10 (by decide)).trans ((k351 .r10 (by decide)).trans ((k347 .r10 (by decide)).trans ((k344 .r10 (by decide)).trans ((k341 .r10 (by decide)).trans ((k338 .r10 (by decide)).trans arg2))))))))))))))))))))),
        ((congrArg (fun b => b.get .r8) k407).trans ((congrArg (fun b => b.get .r8) k404).trans ((k400 .r8 (by decide)).trans ((k395 .r8 (by decide)).trans ((k391 .r8 (by decide)).trans ((k388 .r8 (by decide)).trans ((k384 .r8 (by decide)).trans ((k381 .r8 (by decide)).trans ((k378 .r8 (by decide)).trans ((k375 .r8 (by decide)).trans ((k372 .r8 (by decide)).trans ((k368 .r8 (by decide)).trans ((k365 .r8 (by decide)).trans ((k361 .r8 (by decide)).trans ((k358 .r8 (by decide)).trans ((k354 .r8 (by decide)).trans ((k351 .r8 (by decide)).trans ((k347 .r8 (by decide)).trans v344)))))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k407).trans ((congrArg (fun b => b.get .rbx) k404).trans ((k400 .rbx (by decide)).trans ((k395 .rbx (by decide)).trans ((k391 .rbx (by decide)).trans ((k388 .rbx (by decide)).trans ((k384 .rbx (by decide)).trans ((k381 .rbx (by decide)).trans ((k378 .rbx (by decide)).trans ((k375 .rbx (by decide)).trans ((k372 .rbx (by decide)).trans ((k368 .rbx (by decide)).trans ((k365 .rbx (by decide)).trans ((k361 .rbx (by decide)).trans ((k358 .rbx (by decide)).trans ((k354 .rbx (by decide)).trans ((k351 .rbx (by decide)).trans ((k347 .rbx (by decide)).trans ((k344 .rbx (by decide)).trans ((k341 .rbx (by decide)).trans ((k338 .rbx (by decide)).trans arg5))))))))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k407).trans ((congrArg (fun b => b.get .rbp) k404).trans ((k400 .rbp (by decide)).trans ((k395 .rbp (by decide)).trans ((k391 .rbp (by decide)).trans ((k388 .rbp (by decide)).trans ((k384 .rbp (by decide)).trans ((k381 .rbp (by decide)).trans ((k378 .rbp (by decide)).trans ((k375 .rbp (by decide)).trans ((k372 .rbp (by decide)).trans ((k368 .rbp (by decide)).trans ((k365 .rbp (by decide)).trans ((k361 .rbp (by decide)).trans ((k358 .rbp (by decide)).trans ((k354 .rbp (by decide)).trans ((k351 .rbp (by decide)).trans ((k347 .rbp (by decide)).trans ((k344 .rbp (by decide)).trans ((k341 .rbp (by decide)).trans ((k338 .rbp (by decide)).trans arg6))))))))))))))))))))),
        ((congrArg (fun b => b.get .r12) k407).trans ((congrArg (fun b => b.get .r12) k404).trans ((k400 .r12 (by decide)).trans ((k395 .r12 (by decide)).trans ((k391 .r12 (by decide)).trans ((k388 .r12 (by decide)).trans ((k384 .r12 (by decide)).trans ((k381 .r12 (by decide)).trans ((k378 .r12 (by decide)).trans ((k375 .r12 (by decide)).trans ((k372 .r12 (by decide)).trans ((k368 .r12 (by decide)).trans ((k365 .r12 (by decide)).trans ((k361 .r12 (by decide)).trans ((k358 .r12 (by decide)).trans ((k354 .r12 (by decide)).trans ((k351 .r12 (by decide)).trans ((k347 .r12 (by decide)).trans ((k344 .r12 (by decide)).trans ((k341 .r12 (by decide)).trans ((k338 .r12 (by decide)).trans arg7))))))))))))))))))))),
        ((congrArg (fun b => b.get .r13) k407).trans ((congrArg (fun b => b.get .r13) k404).trans ((k400 .r13 (by decide)).trans ((k395 .r13 (by decide)).trans ((k391 .r13 (by decide)).trans ((k388 .r13 (by decide)).trans ((k384 .r13 (by decide)).trans ((k381 .r13 (by decide)).trans ((k378 .r13 (by decide)).trans ((k375 .r13 (by decide)).trans ((k372 .r13 (by decide)).trans ((k368 .r13 (by decide)).trans ((k365 .r13 (by decide)).trans ((k361 .r13 (by decide)).trans ((k358 .r13 (by decide)).trans ((k354 .r13 (by decide)).trans ((k351 .r13 (by decide)).trans ((k347 .r13 (by decide)).trans ((k344 .r13 (by decide)).trans ((k341 .r13 (by decide)).trans ((k338 .r13 (by decide)).trans arg8))))))))))))))))))))),
        ((congrArg (fun b => b.get .r14) k407).trans ((congrArg (fun b => b.get .r14) k404).trans ((k400 .r14 (by decide)).trans ((k395 .r14 (by decide)).trans ((k391 .r14 (by decide)).trans ((k388 .r14 (by decide)).trans ((k384 .r14 (by decide)).trans ((k381 .r14 (by decide)).trans ((k378 .r14 (by decide)).trans ((k375 .r14 (by decide)).trans ((k372 .r14 (by decide)).trans ((k368 .r14 (by decide)).trans ((k365 .r14 (by decide)).trans ((k361 .r14 (by decide)).trans ((k358 .r14 (by decide)).trans ((k354 .r14 (by decide)).trans ((k351 .r14 (by decide)).trans ((k347 .r14 (by decide)).trans ((k344 .r14 (by decide)).trans ((k341 .r14 (by decide)).trans ((k338 .r14 (by decide)).trans arg9))))))))))))))))))))),
        ((congrArg (fun b => b.get .r15) k407).trans ((congrArg (fun b => b.get .r15) k404).trans ((k400 .r15 (by decide)).trans ((k395 .r15 (by decide)).trans ((k391 .r15 (by decide)).trans ((k388 .r15 (by decide)).trans ((k384 .r15 (by decide)).trans ((k381 .r15 (by decide)).trans ((k378 .r15 (by decide)).trans ((k375 .r15 (by decide)).trans ((k372 .r15 (by decide)).trans ((k368 .r15 (by decide)).trans ((k365 .r15 (by decide)).trans ((k361 .r15 (by decide)).trans ((k358 .r15 (by decide)).trans ((k354 .r15 (by decide)).trans ((k351 .r15 (by decide)).trans ((k347 .r15 (by decide)).trans ((k344 .r15 (by decide)).trans ((k341 .r15 (by decide)).trans ((k338 .r15 (by decide)).trans arg10))))))))))))))))))))),
        ((congrArg Mem.read m407).trans ((congrArg Mem.read m404).trans ((congrArg Mem.read m400).trans ((congrArg Mem.read m395).trans ((congrArg Mem.read m391).trans ((congrArg Mem.read m388).trans ((congrArg Mem.read m384).trans ((congrArg Mem.read m381).trans ((congrArg Mem.read m378).trans ((congrArg Mem.read m375).trans ((congrArg Mem.read m372).trans ((congrArg Mem.read m368).trans ((congrArg Mem.read m365).trans ((congrArg Mem.read m361).trans ((congrArg Mem.read m358).trans ((congrArg Mem.read m354).trans ((congrArg Mem.read m351).trans ((congrArg Mem.read m347).trans ((congrArg Mem.read m344).trans ((congrArg Mem.read m341).trans ((congrArg Mem.read m338).trans mem)))))))))))))))))))))⟩,
      (p338.join (p341.join (p344.join (p347.join (p351.join (p354.join (p358.join (p361.join (p365.join (p368.join (p372.join (p375.join (p378.join (p381.join (p384.join (p388.join (p391.join (p395.join (p400.join (p404.join p407))))))))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E407⟩ : ∃ t, t = step i407 s407 := ⟨_,rfl⟩
    have p407 := atom ha h407 (op:=i407) rfl (by change 413 ≤ 868;decide) E407 rfl rfl rfl .none rfl
    have flag407 : Cc.eval .b s407.flags = true := by
      rw [F404,((k400 .rdx (by decide)).trans ((k395 .rdx (by decide)).trans v391)),v400,below _ _ (vp.wordsLt he) (need64 he vp vq.sizes.1)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T407,k407,_⟩ := jump407 ha h407.atPc h407.guard E407 true flag407
    obtain ⟨h862,m407⟩ := h407.same T407
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k407).trans ((congrArg (fun b => b.get .rbx) k404).trans ((k400 .rbx (by decide)).trans ((k395 .rbx (by decide)).trans ((k391 .rbx (by decide)).trans ((k388 .rbx (by decide)).trans ((k384 .rbx (by decide)).trans ((k381 .rbx (by decide)).trans ((k378 .rbx (by decide)).trans ((k375 .rbx (by decide)).trans ((k372 .rbx (by decide)).trans ((k368 .rbx (by decide)).trans ((k365 .rbx (by decide)).trans ((k361 .rbx (by decide)).trans ((k358 .rbx (by decide)).trans ((k354 .rbx (by decide)).trans ((k351 .rbx (by decide)).trans ((k347 .rbx (by decide)).trans ((k344 .rbx (by decide)).trans ((k341 .rbx (by decide)).trans ((k338 .rbx (by decide)).trans arg5))))))))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k407).trans ((congrArg (fun b => b.get .rbp) k404).trans ((k400 .rbp (by decide)).trans ((k395 .rbp (by decide)).trans ((k391 .rbp (by decide)).trans ((k388 .rbp (by decide)).trans ((k384 .rbp (by decide)).trans ((k381 .rbp (by decide)).trans ((k378 .rbp (by decide)).trans ((k375 .rbp (by decide)).trans ((k372 .rbp (by decide)).trans ((k368 .rbp (by decide)).trans ((k365 .rbp (by decide)).trans ((k361 .rbp (by decide)).trans ((k358 .rbp (by decide)).trans ((k354 .rbp (by decide)).trans ((k351 .rbp (by decide)).trans ((k347 .rbp (by decide)).trans ((k344 .rbp (by decide)).trans ((k341 .rbp (by decide)).trans ((k338 .rbp (by decide)).trans arg6))))))))))))))))))))),
        ((congrArg (fun b => b.get .r12) k407).trans ((congrArg (fun b => b.get .r12) k404).trans ((k400 .r12 (by decide)).trans ((k395 .r12 (by decide)).trans ((k391 .r12 (by decide)).trans ((k388 .r12 (by decide)).trans ((k384 .r12 (by decide)).trans ((k381 .r12 (by decide)).trans ((k378 .r12 (by decide)).trans ((k375 .r12 (by decide)).trans ((k372 .r12 (by decide)).trans ((k368 .r12 (by decide)).trans ((k365 .r12 (by decide)).trans ((k361 .r12 (by decide)).trans ((k358 .r12 (by decide)).trans ((k354 .r12 (by decide)).trans ((k351 .r12 (by decide)).trans ((k347 .r12 (by decide)).trans ((k344 .r12 (by decide)).trans ((k341 .r12 (by decide)).trans ((k338 .r12 (by decide)).trans arg7))))))))))))))))))))),
        ((congrArg (fun b => b.get .r13) k407).trans ((congrArg (fun b => b.get .r13) k404).trans ((k400 .r13 (by decide)).trans ((k395 .r13 (by decide)).trans ((k391 .r13 (by decide)).trans ((k388 .r13 (by decide)).trans ((k384 .r13 (by decide)).trans ((k381 .r13 (by decide)).trans ((k378 .r13 (by decide)).trans ((k375 .r13 (by decide)).trans ((k372 .r13 (by decide)).trans ((k368 .r13 (by decide)).trans ((k365 .r13 (by decide)).trans ((k361 .r13 (by decide)).trans ((k358 .r13 (by decide)).trans ((k354 .r13 (by decide)).trans ((k351 .r13 (by decide)).trans ((k347 .r13 (by decide)).trans ((k344 .r13 (by decide)).trans ((k341 .r13 (by decide)).trans ((k338 .r13 (by decide)).trans arg8))))))))))))))))))))),
        ((congrArg (fun b => b.get .r14) k407).trans ((congrArg (fun b => b.get .r14) k404).trans ((k400 .r14 (by decide)).trans ((k395 .r14 (by decide)).trans ((k391 .r14 (by decide)).trans ((k388 .r14 (by decide)).trans ((k384 .r14 (by decide)).trans ((k381 .r14 (by decide)).trans ((k378 .r14 (by decide)).trans ((k375 .r14 (by decide)).trans ((k372 .r14 (by decide)).trans ((k368 .r14 (by decide)).trans ((k365 .r14 (by decide)).trans ((k361 .r14 (by decide)).trans ((k358 .r14 (by decide)).trans ((k354 .r14 (by decide)).trans ((k351 .r14 (by decide)).trans ((k347 .r14 (by decide)).trans ((k344 .r14 (by decide)).trans ((k341 .r14 (by decide)).trans ((k338 .r14 (by decide)).trans arg9))))))))))))))))))))),
        ((congrArg (fun b => b.get .r15) k407).trans ((congrArg (fun b => b.get .r15) k404).trans ((k400 .r15 (by decide)).trans ((k395 .r15 (by decide)).trans ((k391 .r15 (by decide)).trans ((k388 .r15 (by decide)).trans ((k384 .r15 (by decide)).trans ((k381 .r15 (by decide)).trans ((k378 .r15 (by decide)).trans ((k375 .r15 (by decide)).trans ((k372 .r15 (by decide)).trans ((k368 .r15 (by decide)).trans ((k365 .r15 (by decide)).trans ((k361 .r15 (by decide)).trans ((k358 .r15 (by decide)).trans ((k354 .r15 (by decide)).trans ((k351 .r15 (by decide)).trans ((k347 .r15 (by decide)).trans ((k344 .r15 (by decide)).trans ((k341 .r15 (by decide)).trans ((k338 .r15 (by decide)).trans arg10))))))))))))))))))))),
        ((congrArg Mem.read m407).trans ((congrArg Mem.read m404).trans ((congrArg Mem.read m400).trans ((congrArg Mem.read m395).trans ((congrArg Mem.read m391).trans ((congrArg Mem.read m388).trans ((congrArg Mem.read m384).trans ((congrArg Mem.read m381).trans ((congrArg Mem.read m378).trans ((congrArg Mem.read m375).trans ((congrArg Mem.read m372).trans ((congrArg Mem.read m368).trans ((congrArg Mem.read m365).trans ((congrArg Mem.read m361).trans ((congrArg Mem.read m358).trans ((congrArg Mem.read m354).trans ((congrArg Mem.read m351).trans ((congrArg Mem.read m347).trans ((congrArg Mem.read m344).trans ((congrArg Mem.read m341).trans ((congrArg Mem.read m338).trans mem)))))))))))))))))))))⟩,
      (p338.join (p341.join (p344.join (p347.join (p351.join (p354.join (p358.join (p361.join (p365.join (p368.join (p372.join (p375.join (p378.join (p381.join (p384.join (p388.join (p391.join (p395.join (p400.join (p404.join p407))))))))))))))))))))⟩

end Lantern.X86_64.BlockRoom
