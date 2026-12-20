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

theorem blockConsolidations (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.execution → (backend e m a).consolidations s →
    ∃ t, (if a.room 80 16 a.growth.consolidations then (backend e m a).builders t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksConsolidations a .x86_64) := by
  intro s469 hq hs
  obtain ⟨h469,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vq := he.execution hq
  have vp := vq.consolidations
  have capacity : a.room 80 16 a.growth.consolidations ↔ (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8 := (wordCapacity a 80 2 a.growth.consolidations).symm
  simp only [capacity]
  obtain ⟨s473,E469⟩ : ∃ t, t = step i469 s469 := ⟨_,rfl⟩
  have L469 : s469.regs.get .r8 + 48 = addr (a.query+48) := by rw [arg3] <;> exact addrPlus _ 48
  have A469 : accessOf i469 s469 = [⟨false,addr (a.query+48),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i469,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L469
  have p469 := atom ha h469 (op:=i469) rfl (by change 473 ≤ 868;decide) E469 rfl rfl rfl (.read (a.query+48)) A469
  obtain ⟨T469,U469,k469⟩ := i469Write h469.atPc E469
  obtain ⟨h473,m469⟩ := h469.same T469
  have v469 : s473.regs.get .r11 = addr (a.growth.consolidations) := by rw [U469,L469,h469.read ha he (he.bodyWord (by unfold Args.query;omega) (by have := vq.fit;unfold Args.query;omega) (by have := he.bodyAligned;have al := vq.alignment;unfold Args.query;omega)) (vq.cons)] <;> rfl
  obtain ⟨s477,E473⟩ : ∃ t, t = step i473 s473 := ⟨_,rfl⟩
  have L473 : s473.regs.get .r10 + 80 = addr (a.table+80) := by rw [((k469 .r10 (by decide)).trans arg2)] <;> exact addrPlus _ 80
  have A473 : accessOf i473 s473 = [⟨false,addr (a.table+80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i473,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L473
  have p473 := atom ha h473 (op:=i473) rfl (by change 477 ≤ 868;decide) E473 rfl rfl rfl (.read (a.table+80)) A473
  obtain ⟨T473,U473,k473⟩ := i473Write h473.atPc E473
  obtain ⟨h477,m473⟩ := h473.same T473
  have v473 : s477.regs.get .rcx = addr (a.field 80) := by rw [U473,L473,h473.read ha he (he.tableWord 80 (by decide) (by decide)) (he.layout 80 (by decide) (by decide))] <;> rfl
  obtain ⟨s480,E477⟩ : ∃ t, t = step i477 s477 := ⟨_,rfl⟩
  have p477 := atom ha h477 (op:=i477) rfl (by change 480 ≤ 868;decide) E477 rfl rfl rfl .none rfl
  obtain ⟨T477,U477,k477⟩ := i477Write h477.atPc E477
  obtain ⟨h480,m477⟩ := h477.same T477
  have v477 : s480.regs.get .rcx = addr (a.slot 80) := by rw [U477,v473,((k473 .rdi (by decide)).trans ((k469 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s484,E480⟩ : ∃ t, t = step i480 s480 := ⟨_,rfl⟩
  have L480 : s480.regs.get .r10 + 88 = addr (a.table+88) := by rw [((k477 .r10 (by decide)).trans ((k473 .r10 (by decide)).trans ((k469 .r10 (by decide)).trans arg2)))] <;> exact addrPlus _ 88
  have A480 : accessOf i480 s480 = [⟨false,addr (a.table+88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i480,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L480
  have p480 := atom ha h480 (op:=i480) rfl (by change 484 ≤ 868;decide) E480 rfl rfl rfl (.read (a.table+88)) A480
  obtain ⟨T480,U480,k480⟩ := i480Write h480.atPc E480
  obtain ⟨h484,m480⟩ := h480.same T480
  have v480 : s484.regs.get .rdx = addr (a.field 88) := by rw [U480,L480,h480.read ha he (he.tableWord 88 (by decide) (by decide)) (he.layout 88 (by decide) (by decide))] <;> rfl
  obtain ⟨s487,E484⟩ : ∃ t, t = step i484 s484 := ⟨_,rfl⟩
  have p484 := atom ha h484 (op:=i484) rfl (by change 487 ≤ 868;decide) E484 rfl rfl rfl .none rfl
  obtain ⟨T484,U484,k484⟩ := i484Write h484.atPc E484
  obtain ⟨h487,m484⟩ := h484.same T484
  have v484 : s487.regs.get .rdx = addr (a.slot 88) := by rw [U484,v480,((k480 .rdi (by decide)).trans ((k477 .rdi (by decide)).trans ((k473 .rdi (by decide)).trans ((k469 .rdi (by decide)).trans arg0)))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s490,E487⟩ : ∃ t, t = step i487 s487 := ⟨_,rfl⟩
  have L487 : s487.regs.get .rdx = addr (a.slot 88) := by rw [v484]
  have A487 : accessOf i487 s487 = [⟨false,addr (a.slot 88),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i487,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L487
  have p487 := atom ha h487 (op:=i487) rfl (by change 490 ≤ 868;decide) E487 rfl rfl rfl (.read (a.slot 88)) A487
  obtain ⟨T487,U487,k487⟩ := i487Write h487.atPc E487
  obtain ⟨h490,m487⟩ := h487.same T487
  have v487 : s490.regs.get .rdx = addr (a.first 88) := by rw [U487,L487,h487.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s493,E490⟩ : ∃ t, t = step i490 s490 := ⟨_,rfl⟩
  have L490 : s490.regs.get .rcx = addr (a.slot 80) := by rw [((k487 .rcx (by decide)).trans ((k484 .rcx (by decide)).trans ((k480 .rcx (by decide)).trans v477)))]
  have A490 : accessOf i490 s490 = [⟨false,addr (a.slot 80),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i490,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L490
  have p490 := atom ha h490 (op:=i490) rfl (by change 493 ≤ 868;decide) E490 rfl rfl rfl (.read (a.slot 80)) A490
  obtain ⟨T490,U490,k490⟩ := i490Write h490.atPc E490
  obtain ⟨h493,m490⟩ := h490.same T490
  have v490 : s493.regs.get .rax = addr (a.first 80) := by rw [U490,L490,h490.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s496,E493⟩ : ∃ t, t = step i493 s493 := ⟨_,rfl⟩
  have p493 := atom ha h493 (op:=i493) rfl (by change 496 ≤ 868;decide) E493 rfl rfl rfl .none rfl
  obtain ⟨T493,U493,k493⟩ := i493Write h493.atPc E493
  obtain ⟨h496,m493⟩ := h493.same T493
  have v493 : s496.regs.get .rdx = addr (a.space 80) := by rw [U493,((k490 .rdx (by decide)).trans v487),v490,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s500,E496⟩ : ∃ t, t = step i496 s496 := ⟨_,rfl⟩
  have L496 : s496.regs.get .rcx + 8 = addr (a.slot 80+8) := by rw [((k493 .rcx (by decide)).trans ((k490 .rcx (by decide)).trans ((k487 .rcx (by decide)).trans ((k484 .rcx (by decide)).trans ((k480 .rcx (by decide)).trans v477)))))] <;> exact addrPlus _ 8
  have A496 : accessOf i496 s496 = [⟨false,addr (a.slot 80+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i496,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L496
  have p496 := atom ha h496 (op:=i496) rfl (by change 500 ≤ 868;decide) E496 rfl rfl rfl (.read (a.slot 80+8)) A496
  obtain ⟨T496,U496,k496⟩ := i496Write h496.atPc E496
  obtain ⟨h500,m496⟩ := h496.same T496
  have v496 : s500.regs.get .rax = addr (a.count 80) := by rw [U496,L496,h496.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s503,E500⟩ : ∃ t, t = step i500 s500 := ⟨_,rfl⟩
  have p500 := atom ha h500 (op:=i500) rfl (by change 503 ≤ 868;decide) E500 rfl rfl rfl .none rfl
  obtain ⟨T500,U500,k500⟩ := i500Write h500.atPc E500
  obtain ⟨h503,m500⟩ := h500.same T500
  have v500 : s503.regs.get .rax = addr (a.count 80+a.growth.consolidations) := by rw [U500,v496,((k496 .r11 (by decide)).trans ((k493 .r11 (by decide)).trans ((k490 .r11 (by decide)).trans ((k487 .r11 (by decide)).trans ((k484 .r11 (by decide)).trans ((k480 .r11 (by decide)).trans ((k477 .r11 (by decide)).trans ((k473 .r11 (by decide)).trans v469)))))))),addrPlus] <;> rfl
  obtain ⟨s507,E503⟩ : ∃ t, t = step i503 s503 := ⟨_,rfl⟩
  have p503 := atom ha h503 (op:=i503) rfl (by change 507 ≤ 868;decide) E503 rfl rfl rfl .none rfl
  obtain ⟨T503,U503,k503⟩ := i503Write h503.atPc E503
  obtain ⟨h507,m503⟩ := h503.same T503
  have v503 : s507.regs.get .rdx = addr (a.space 80 / 8) := by rw [U503,((k500 .rdx (by decide)).trans ((k496 .rdx (by decide)).trans v493)),rightShift _ 3 (vp.spaceLt he)] <;> rfl
  obtain ⟨s512,E507⟩ : ∃ t, t = step i507 s507 := ⟨_,rfl⟩
  have p507 := atom ha h507 (op:=i507) rfl (by change 512 ≤ 868;decide) E507 rfl rfl rfl .none rfl
  obtain ⟨T507,U507,k507⟩ := i507Write h507.atPc E507
  obtain ⟨h512,m507⟩ := h507.same T507
  have v507 : s512.regs.get .rcx = addr (2) := by rw [U507] <;> rfl
  obtain ⟨s516,E512⟩ : ∃ t, t = step i512 s512 := ⟨_,rfl⟩
  have p512 := atom ha h512 (op:=i512) rfl (by change 516 ≤ 868;decide) E512 rfl rfl rfl .none rfl
  obtain ⟨T512,U512,k512⟩ := i512Write h512.atPc E512
  obtain ⟨h516,m512⟩ := h512.same T512
  have v512 : s516.regs.get .rax = addr ((a.count 80+a.growth.consolidations)*2) := by rw [U512,((k507 .rax (by decide)).trans ((k503 .rax (by decide)).trans v500)),v507,addrMul] <;> rfl
  obtain ⟨s519,E516⟩ : ∃ t, t = step i516 s516 := ⟨_,rfl⟩
  have p516 := atom ha h516 (op:=i516) rfl (by change 519 ≤ 868;decide) E516 rfl rfl rfl .none rfl
  obtain ⟨T516,F516,k516⟩ := i516Write h516.atPc E516
  obtain ⟨h519,m516⟩ := h516.same T516
  by_cases ok : (a.count 80+a.growth.consolidations)*2 ≤ a.space 80 / 8
  · simp only [ite_eq_left ok]
    obtain ⟨s525,E519⟩ : ∃ t, t = step i519 s519 := ⟨_,rfl⟩
    have p519 := atom ha h519 (op:=i519) rfl (by change 525 ≤ 868;decide) E519 rfl rfl rfl .none rfl
    have flag519 : Cc.eval .b s519.flags = false := by
      rw [F516,((k512 .rdx (by decide)).trans ((k507 .rdx (by decide)).trans v503)),v512,below _ _ (vp.wordsLt he) (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T519,k519,_⟩ := jump519 ha h519.atPc h519.guard E519 false flag519
    obtain ⟨h525,m519⟩ := h519.same T519
    exact ⟨s525,⟨h525,
        ((congrArg (fun b => b.get .rdi) k519).trans ((congrArg (fun b => b.get .rdi) k516).trans ((k512 .rdi (by decide)).trans ((k507 .rdi (by decide)).trans ((k503 .rdi (by decide)).trans ((k500 .rdi (by decide)).trans ((k496 .rdi (by decide)).trans ((k493 .rdi (by decide)).trans ((k490 .rdi (by decide)).trans ((k487 .rdi (by decide)).trans ((k484 .rdi (by decide)).trans ((k480 .rdi (by decide)).trans ((k477 .rdi (by decide)).trans ((k473 .rdi (by decide)).trans ((k469 .rdi (by decide)).trans arg0))))))))))))))),
        ((congrArg (fun b => b.get .rsi) k519).trans ((congrArg (fun b => b.get .rsi) k516).trans ((k512 .rsi (by decide)).trans ((k507 .rsi (by decide)).trans ((k503 .rsi (by decide)).trans ((k500 .rsi (by decide)).trans ((k496 .rsi (by decide)).trans ((k493 .rsi (by decide)).trans ((k490 .rsi (by decide)).trans ((k487 .rsi (by decide)).trans ((k484 .rsi (by decide)).trans ((k480 .rsi (by decide)).trans ((k477 .rsi (by decide)).trans ((k473 .rsi (by decide)).trans ((k469 .rsi (by decide)).trans arg1))))))))))))))),
        ((congrArg (fun b => b.get .r10) k519).trans ((congrArg (fun b => b.get .r10) k516).trans ((k512 .r10 (by decide)).trans ((k507 .r10 (by decide)).trans ((k503 .r10 (by decide)).trans ((k500 .r10 (by decide)).trans ((k496 .r10 (by decide)).trans ((k493 .r10 (by decide)).trans ((k490 .r10 (by decide)).trans ((k487 .r10 (by decide)).trans ((k484 .r10 (by decide)).trans ((k480 .r10 (by decide)).trans ((k477 .r10 (by decide)).trans ((k473 .r10 (by decide)).trans ((k469 .r10 (by decide)).trans arg2))))))))))))))),
        ((congrArg (fun b => b.get .r8) k519).trans ((congrArg (fun b => b.get .r8) k516).trans ((k512 .r8 (by decide)).trans ((k507 .r8 (by decide)).trans ((k503 .r8 (by decide)).trans ((k500 .r8 (by decide)).trans ((k496 .r8 (by decide)).trans ((k493 .r8 (by decide)).trans ((k490 .r8 (by decide)).trans ((k487 .r8 (by decide)).trans ((k484 .r8 (by decide)).trans ((k480 .r8 (by decide)).trans ((k477 .r8 (by decide)).trans ((k473 .r8 (by decide)).trans ((k469 .r8 (by decide)).trans arg3))))))))))))))),
        ((congrArg (fun b => b.get .rbx) k519).trans ((congrArg (fun b => b.get .rbx) k516).trans ((k512 .rbx (by decide)).trans ((k507 .rbx (by decide)).trans ((k503 .rbx (by decide)).trans ((k500 .rbx (by decide)).trans ((k496 .rbx (by decide)).trans ((k493 .rbx (by decide)).trans ((k490 .rbx (by decide)).trans ((k487 .rbx (by decide)).trans ((k484 .rbx (by decide)).trans ((k480 .rbx (by decide)).trans ((k477 .rbx (by decide)).trans ((k473 .rbx (by decide)).trans ((k469 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k519).trans ((congrArg (fun b => b.get .rbp) k516).trans ((k512 .rbp (by decide)).trans ((k507 .rbp (by decide)).trans ((k503 .rbp (by decide)).trans ((k500 .rbp (by decide)).trans ((k496 .rbp (by decide)).trans ((k493 .rbp (by decide)).trans ((k490 .rbp (by decide)).trans ((k487 .rbp (by decide)).trans ((k484 .rbp (by decide)).trans ((k480 .rbp (by decide)).trans ((k477 .rbp (by decide)).trans ((k473 .rbp (by decide)).trans ((k469 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k519).trans ((congrArg (fun b => b.get .r12) k516).trans ((k512 .r12 (by decide)).trans ((k507 .r12 (by decide)).trans ((k503 .r12 (by decide)).trans ((k500 .r12 (by decide)).trans ((k496 .r12 (by decide)).trans ((k493 .r12 (by decide)).trans ((k490 .r12 (by decide)).trans ((k487 .r12 (by decide)).trans ((k484 .r12 (by decide)).trans ((k480 .r12 (by decide)).trans ((k477 .r12 (by decide)).trans ((k473 .r12 (by decide)).trans ((k469 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k519).trans ((congrArg (fun b => b.get .r13) k516).trans ((k512 .r13 (by decide)).trans ((k507 .r13 (by decide)).trans ((k503 .r13 (by decide)).trans ((k500 .r13 (by decide)).trans ((k496 .r13 (by decide)).trans ((k493 .r13 (by decide)).trans ((k490 .r13 (by decide)).trans ((k487 .r13 (by decide)).trans ((k484 .r13 (by decide)).trans ((k480 .r13 (by decide)).trans ((k477 .r13 (by decide)).trans ((k473 .r13 (by decide)).trans ((k469 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k519).trans ((congrArg (fun b => b.get .r14) k516).trans ((k512 .r14 (by decide)).trans ((k507 .r14 (by decide)).trans ((k503 .r14 (by decide)).trans ((k500 .r14 (by decide)).trans ((k496 .r14 (by decide)).trans ((k493 .r14 (by decide)).trans ((k490 .r14 (by decide)).trans ((k487 .r14 (by decide)).trans ((k484 .r14 (by decide)).trans ((k480 .r14 (by decide)).trans ((k477 .r14 (by decide)).trans ((k473 .r14 (by decide)).trans ((k469 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k519).trans ((congrArg (fun b => b.get .r15) k516).trans ((k512 .r15 (by decide)).trans ((k507 .r15 (by decide)).trans ((k503 .r15 (by decide)).trans ((k500 .r15 (by decide)).trans ((k496 .r15 (by decide)).trans ((k493 .r15 (by decide)).trans ((k490 .r15 (by decide)).trans ((k487 .r15 (by decide)).trans ((k484 .r15 (by decide)).trans ((k480 .r15 (by decide)).trans ((k477 .r15 (by decide)).trans ((k473 .r15 (by decide)).trans ((k469 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m519).trans ((congrArg Mem.read m516).trans ((congrArg Mem.read m512).trans ((congrArg Mem.read m507).trans ((congrArg Mem.read m503).trans ((congrArg Mem.read m500).trans ((congrArg Mem.read m496).trans ((congrArg Mem.read m493).trans ((congrArg Mem.read m490).trans ((congrArg Mem.read m487).trans ((congrArg Mem.read m484).trans ((congrArg Mem.read m480).trans ((congrArg Mem.read m477).trans ((congrArg Mem.read m473).trans ((congrArg Mem.read m469).trans mem)))))))))))))))⟩,
      (p469.join (p473.join (p477.join (p480.join (p484.join (p487.join (p490.join (p493.join (p496.join (p500.join (p503.join (p507.join (p512.join (p516.join p519))))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E519⟩ : ∃ t, t = step i519 s519 := ⟨_,rfl⟩
    have p519 := atom ha h519 (op:=i519) rfl (by change 525 ≤ 868;decide) E519 rfl rfl rfl .none rfl
    have flag519 : Cc.eval .b s519.flags = true := by
      rw [F516,((k512 .rdx (by decide)).trans ((k507 .rdx (by decide)).trans v503)),v512,below _ _ (vp.wordsLt he) (need80 he vp (by have := vq.sizes.1;unfold Args.pending at this;omega))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T519,k519,_⟩ := jump519 ha h519.atPc h519.guard E519 true flag519
    obtain ⟨h862,m519⟩ := h519.same T519
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k519).trans ((congrArg (fun b => b.get .rbx) k516).trans ((k512 .rbx (by decide)).trans ((k507 .rbx (by decide)).trans ((k503 .rbx (by decide)).trans ((k500 .rbx (by decide)).trans ((k496 .rbx (by decide)).trans ((k493 .rbx (by decide)).trans ((k490 .rbx (by decide)).trans ((k487 .rbx (by decide)).trans ((k484 .rbx (by decide)).trans ((k480 .rbx (by decide)).trans ((k477 .rbx (by decide)).trans ((k473 .rbx (by decide)).trans ((k469 .rbx (by decide)).trans arg4))))))))))))))),
        ((congrArg (fun b => b.get .rbp) k519).trans ((congrArg (fun b => b.get .rbp) k516).trans ((k512 .rbp (by decide)).trans ((k507 .rbp (by decide)).trans ((k503 .rbp (by decide)).trans ((k500 .rbp (by decide)).trans ((k496 .rbp (by decide)).trans ((k493 .rbp (by decide)).trans ((k490 .rbp (by decide)).trans ((k487 .rbp (by decide)).trans ((k484 .rbp (by decide)).trans ((k480 .rbp (by decide)).trans ((k477 .rbp (by decide)).trans ((k473 .rbp (by decide)).trans ((k469 .rbp (by decide)).trans arg5))))))))))))))),
        ((congrArg (fun b => b.get .r12) k519).trans ((congrArg (fun b => b.get .r12) k516).trans ((k512 .r12 (by decide)).trans ((k507 .r12 (by decide)).trans ((k503 .r12 (by decide)).trans ((k500 .r12 (by decide)).trans ((k496 .r12 (by decide)).trans ((k493 .r12 (by decide)).trans ((k490 .r12 (by decide)).trans ((k487 .r12 (by decide)).trans ((k484 .r12 (by decide)).trans ((k480 .r12 (by decide)).trans ((k477 .r12 (by decide)).trans ((k473 .r12 (by decide)).trans ((k469 .r12 (by decide)).trans arg6))))))))))))))),
        ((congrArg (fun b => b.get .r13) k519).trans ((congrArg (fun b => b.get .r13) k516).trans ((k512 .r13 (by decide)).trans ((k507 .r13 (by decide)).trans ((k503 .r13 (by decide)).trans ((k500 .r13 (by decide)).trans ((k496 .r13 (by decide)).trans ((k493 .r13 (by decide)).trans ((k490 .r13 (by decide)).trans ((k487 .r13 (by decide)).trans ((k484 .r13 (by decide)).trans ((k480 .r13 (by decide)).trans ((k477 .r13 (by decide)).trans ((k473 .r13 (by decide)).trans ((k469 .r13 (by decide)).trans arg7))))))))))))))),
        ((congrArg (fun b => b.get .r14) k519).trans ((congrArg (fun b => b.get .r14) k516).trans ((k512 .r14 (by decide)).trans ((k507 .r14 (by decide)).trans ((k503 .r14 (by decide)).trans ((k500 .r14 (by decide)).trans ((k496 .r14 (by decide)).trans ((k493 .r14 (by decide)).trans ((k490 .r14 (by decide)).trans ((k487 .r14 (by decide)).trans ((k484 .r14 (by decide)).trans ((k480 .r14 (by decide)).trans ((k477 .r14 (by decide)).trans ((k473 .r14 (by decide)).trans ((k469 .r14 (by decide)).trans arg8))))))))))))))),
        ((congrArg (fun b => b.get .r15) k519).trans ((congrArg (fun b => b.get .r15) k516).trans ((k512 .r15 (by decide)).trans ((k507 .r15 (by decide)).trans ((k503 .r15 (by decide)).trans ((k500 .r15 (by decide)).trans ((k496 .r15 (by decide)).trans ((k493 .r15 (by decide)).trans ((k490 .r15 (by decide)).trans ((k487 .r15 (by decide)).trans ((k484 .r15 (by decide)).trans ((k480 .r15 (by decide)).trans ((k477 .r15 (by decide)).trans ((k473 .r15 (by decide)).trans ((k469 .r15 (by decide)).trans arg9))))))))))))))),
        ((congrArg Mem.read m519).trans ((congrArg Mem.read m516).trans ((congrArg Mem.read m512).trans ((congrArg Mem.read m507).trans ((congrArg Mem.read m503).trans ((congrArg Mem.read m500).trans ((congrArg Mem.read m496).trans ((congrArg Mem.read m493).trans ((congrArg Mem.read m490).trans ((congrArg Mem.read m487).trans ((congrArg Mem.read m484).trans ((congrArg Mem.read m480).trans ((congrArg Mem.read m477).trans ((congrArg Mem.read m473).trans ((congrArg Mem.read m469).trans mem)))))))))))))))⟩,
      (p469.join (p473.join (p477.join (p480.join (p484.join (p487.join (p490.join (p493.join (p496.join (p500.join (p503.join (p507.join (p512.join (p516.join p519))))))))))))))⟩

end Lantern.X86_64.BlockRoom
