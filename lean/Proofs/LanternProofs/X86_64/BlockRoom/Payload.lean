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

theorem blockPayload (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.fork = .gloas → (backend e m a).payload s →
    ∃ t, (if a.withdrawBytes ≤ a.extent-a.first 112 then (backend e m a).finish t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksPayload a .x86_64) := by
  intro s707 hb hs
  obtain ⟨h707,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,mem⟩ := hs
  have vb := he.parent hb
  have withdraw : u64At m (a.table+128) = a.withdrawBytes := by rw [he.layout _ (by decide) (by decide)];simp [Args.field,hb]
  obtain ⟨s714,E707⟩ : ∃ t, t = step i707 s707 := ⟨_,rfl⟩
  have L707 : s707.regs.get .r10 + 128 = addr (a.table+128) := by rw [arg1] <;> exact addrPlus _ 128
  have A707 : accessOf i707 s707 = [⟨false,addr (a.table+128),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i707,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L707
  have p707 := atom ha h707 (op:=i707) rfl (by change 714 ≤ 868;decide) E707 rfl rfl rfl (.read (a.table+128)) A707
  obtain ⟨T707,U707,k707⟩ := i707Write h707.atPc E707
  obtain ⟨h714,m707⟩ := h707.same T707
  have v707 : s714.regs.get .r11 = addr (a.withdrawBytes) := by rw [U707,L707,h707.read ha he (he.tableWord 128 (by decide) (by decide)) (withdraw)] <;> rfl
  obtain ⟨s718,E714⟩ : ∃ t, t = step i714 s714 := ⟨_,rfl⟩
  have L714 : s714.regs.get .r10 + 112 = addr (a.table+112) := by rw [((k707 .r10 (by decide)).trans arg1)] <;> exact addrPlus _ 112
  have A714 : accessOf i714 s714 = [⟨false,addr (a.table+112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i714,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L714
  have p714 := atom ha h714 (op:=i714) rfl (by change 718 ≤ 868;decide) E714 rfl rfl rfl (.read (a.table+112)) A714
  obtain ⟨T714,U714,k714⟩ := i714Write h714.atPc E714
  obtain ⟨h718,m714⟩ := h714.same T714
  have v714 : s718.regs.get .rcx = addr (a.field 112) := by rw [U714,L714,h714.read ha he (he.tableWord 112 (by decide) (by decide)) (he.layout 112 (by decide) (by decide))] <;> rfl
  obtain ⟨s721,E718⟩ : ∃ t, t = step i718 s718 := ⟨_,rfl⟩
  have p718 := atom ha h718 (op:=i718) rfl (by change 721 ≤ 868;decide) E718 rfl rfl rfl .none rfl
  obtain ⟨T718,U718,k718⟩ := i718Write h718.atPc E718
  obtain ⟨h721,m718⟩ := h718.same T718
  have v718 : s721.regs.get .rcx = addr (a.slot 112) := by rw [U718,v714,((k714 .rdi (by decide)).trans ((k707 .rdi (by decide)).trans arg0)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s724,E721⟩ : ∃ t, t = step i721 s721 := ⟨_,rfl⟩
  have L721 : s721.regs.get .rdi = addr (a.state) := by rw [((k718 .rdi (by decide)).trans ((k714 .rdi (by decide)).trans ((k707 .rdi (by decide)).trans arg0)))]
  have A721 : accessOf i721 s721 = [⟨false,addr (a.state),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i721,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L721
  have p721 := atom ha h721 (op:=i721) rfl (by change 724 ≤ 868;decide) E721 rfl rfl rfl (.read (a.state)) A721
  obtain ⟨T721,U721,k721⟩ := i721Write h721.atPc E721
  obtain ⟨h724,m721⟩ := h721.same T721
  have v721 : s724.regs.get .rdx = addr (a.extent) := by rw [U721,L721,h721.read ha he (he.sizeWord) (he.stateSize)] <;> rfl
  obtain ⟨s727,E724⟩ : ∃ t, t = step i724 s724 := ⟨_,rfl⟩
  have L724 : s724.regs.get .rcx = addr (a.slot 112) := by rw [((k721 .rcx (by decide)).trans v718)]
  have A724 : accessOf i724 s724 = [⟨false,addr (a.slot 112),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i724,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L724
  have p724 := atom ha h724 (op:=i724) rfl (by change 727 ≤ 868;decide) E724 rfl rfl rfl (.read (a.slot 112)) A724
  obtain ⟨T724,U724,k724⟩ := i724Write h724.atPc E724
  obtain ⟨h727,m724⟩ := h724.same T724
  have v724 : s727.regs.get .rax = addr (a.first 112) := by rw [U724,L724,h724.read ha he (vb.last.word he) (vb.last.value)] <;> rfl
  obtain ⟨s730,E727⟩ : ∃ t, t = step i727 s727 := ⟨_,rfl⟩
  have p727 := atom ha h727 (op:=i727) rfl (by change 730 ≤ 868;decide) E727 rfl rfl rfl .none rfl
  obtain ⟨T727,U727,k727⟩ := i727Write h727.atPc E727
  obtain ⟨h730,m727⟩ := h727.same T727
  have v727 : s730.regs.get .rdx = addr (a.extent-a.first 112) := by rw [U727,((k724 .rdx (by decide)).trans v721),v724,addrMinus (vb.last.inside)] <;> rfl
  obtain ⟨s733,E730⟩ : ∃ t, t = step i730 s730 := ⟨_,rfl⟩
  have p730 := atom ha h730 (op:=i730) rfl (by change 733 ≤ 868;decide) E730 rfl rfl rfl .none rfl
  obtain ⟨T730,F730,k730⟩ := i730Write h730.atPc E730
  obtain ⟨h733,m730⟩ := h730.same T730
  by_cases ok : a.withdrawBytes ≤ a.extent-a.first 112
  · simp only [ite_eq_left ok]
    obtain ⟨s735,E733⟩ : ∃ t, t = step i733 s733 := ⟨_,rfl⟩
    have p733 := atom ha h733 (op:=i733) rfl (by change 735 ≤ 868;decide) E733 rfl rfl rfl .none rfl
    have flag733 : Cc.eval .b s733.flags = false := by
      rw [F730,v727,((k727 .r11 (by decide)).trans ((k724 .r11 (by decide)).trans ((k721 .r11 (by decide)).trans ((k718 .r11 (by decide)).trans ((k714 .r11 (by decide)).trans v707))))),below _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt) (withdrawLt a)];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T733,k733,_⟩ := jump733 ha h733.atPc h733.guard E733 false flag733
    obtain ⟨h735,m733⟩ := h733.same T733
    exact ⟨s735,⟨h735,
        ((congrArg (fun b => b.get .rbx) k733).trans ((congrArg (fun b => b.get .rbx) k730).trans ((k727 .rbx (by decide)).trans ((k724 .rbx (by decide)).trans ((k721 .rbx (by decide)).trans ((k718 .rbx (by decide)).trans ((k714 .rbx (by decide)).trans ((k707 .rbx (by decide)).trans arg2)))))))),
        ((congrArg (fun b => b.get .rbp) k733).trans ((congrArg (fun b => b.get .rbp) k730).trans ((k727 .rbp (by decide)).trans ((k724 .rbp (by decide)).trans ((k721 .rbp (by decide)).trans ((k718 .rbp (by decide)).trans ((k714 .rbp (by decide)).trans ((k707 .rbp (by decide)).trans arg3)))))))),
        ((congrArg (fun b => b.get .r12) k733).trans ((congrArg (fun b => b.get .r12) k730).trans ((k727 .r12 (by decide)).trans ((k724 .r12 (by decide)).trans ((k721 .r12 (by decide)).trans ((k718 .r12 (by decide)).trans ((k714 .r12 (by decide)).trans ((k707 .r12 (by decide)).trans arg4)))))))),
        ((congrArg (fun b => b.get .r13) k733).trans ((congrArg (fun b => b.get .r13) k730).trans ((k727 .r13 (by decide)).trans ((k724 .r13 (by decide)).trans ((k721 .r13 (by decide)).trans ((k718 .r13 (by decide)).trans ((k714 .r13 (by decide)).trans ((k707 .r13 (by decide)).trans arg5)))))))),
        ((congrArg (fun b => b.get .r14) k733).trans ((congrArg (fun b => b.get .r14) k730).trans ((k727 .r14 (by decide)).trans ((k724 .r14 (by decide)).trans ((k721 .r14 (by decide)).trans ((k718 .r14 (by decide)).trans ((k714 .r14 (by decide)).trans ((k707 .r14 (by decide)).trans arg6)))))))),
        ((congrArg (fun b => b.get .r15) k733).trans ((congrArg (fun b => b.get .r15) k730).trans ((k727 .r15 (by decide)).trans ((k724 .r15 (by decide)).trans ((k721 .r15 (by decide)).trans ((k718 .r15 (by decide)).trans ((k714 .r15 (by decide)).trans ((k707 .r15 (by decide)).trans arg7)))))))),
        ((congrArg Mem.read m733).trans ((congrArg Mem.read m730).trans ((congrArg Mem.read m727).trans ((congrArg Mem.read m724).trans ((congrArg Mem.read m721).trans ((congrArg Mem.read m718).trans ((congrArg Mem.read m714).trans ((congrArg Mem.read m707).trans mem))))))))⟩,
      (p707.join (p714.join (p718.join (p721.join (p724.join (p727.join (p730.join p733)))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E733⟩ : ∃ t, t = step i733 s733 := ⟨_,rfl⟩
    have p733 := atom ha h733 (op:=i733) rfl (by change 735 ≤ 868;decide) E733 rfl rfl rfl .none rfl
    have flag733 : Cc.eval .b s733.flags = true := by
      rw [F730,v727,((k727 .r11 (by decide)).trans ((k724 .r11 (by decide)).trans ((k721 .r11 (by decide)).trans ((k718 .r11 (by decide)).trans ((k714 .r11 (by decide)).trans v707))))),below _ _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) he.extentLt) (withdrawLt a)];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T733,k733,_⟩ := jump733 ha h733.atPc h733.guard E733 true flag733
    obtain ⟨h862,m733⟩ := h733.same T733
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k733).trans ((congrArg (fun b => b.get .rbx) k730).trans ((k727 .rbx (by decide)).trans ((k724 .rbx (by decide)).trans ((k721 .rbx (by decide)).trans ((k718 .rbx (by decide)).trans ((k714 .rbx (by decide)).trans ((k707 .rbx (by decide)).trans arg2)))))))),
        ((congrArg (fun b => b.get .rbp) k733).trans ((congrArg (fun b => b.get .rbp) k730).trans ((k727 .rbp (by decide)).trans ((k724 .rbp (by decide)).trans ((k721 .rbp (by decide)).trans ((k718 .rbp (by decide)).trans ((k714 .rbp (by decide)).trans ((k707 .rbp (by decide)).trans arg3)))))))),
        ((congrArg (fun b => b.get .r12) k733).trans ((congrArg (fun b => b.get .r12) k730).trans ((k727 .r12 (by decide)).trans ((k724 .r12 (by decide)).trans ((k721 .r12 (by decide)).trans ((k718 .r12 (by decide)).trans ((k714 .r12 (by decide)).trans ((k707 .r12 (by decide)).trans arg4)))))))),
        ((congrArg (fun b => b.get .r13) k733).trans ((congrArg (fun b => b.get .r13) k730).trans ((k727 .r13 (by decide)).trans ((k724 .r13 (by decide)).trans ((k721 .r13 (by decide)).trans ((k718 .r13 (by decide)).trans ((k714 .r13 (by decide)).trans ((k707 .r13 (by decide)).trans arg5)))))))),
        ((congrArg (fun b => b.get .r14) k733).trans ((congrArg (fun b => b.get .r14) k730).trans ((k727 .r14 (by decide)).trans ((k724 .r14 (by decide)).trans ((k721 .r14 (by decide)).trans ((k718 .r14 (by decide)).trans ((k714 .r14 (by decide)).trans ((k707 .r14 (by decide)).trans arg6)))))))),
        ((congrArg (fun b => b.get .r15) k733).trans ((congrArg (fun b => b.get .r15) k730).trans ((k727 .r15 (by decide)).trans ((k724 .r15 (by decide)).trans ((k721 .r15 (by decide)).trans ((k718 .r15 (by decide)).trans ((k714 .r15 (by decide)).trans ((k707 .r15 (by decide)).trans arg7)))))))),
        ((congrArg Mem.read m733).trans ((congrArg Mem.read m730).trans ((congrArg Mem.read m727).trans ((congrArg Mem.read m724).trans ((congrArg Mem.read m721).trans ((congrArg Mem.read m718).trans ((congrArg Mem.read m714).trans ((congrArg Mem.read m707).trans mem))))))))⟩,
      (p707.join (p714.join (p718.join (p721.join (p724.join (p727.join (p730.join p733)))))))⟩

end Lantern.X86_64.BlockRoom
