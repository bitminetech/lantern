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

theorem blockBalances (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, a.legacy → (backend e m a).balances s →
    ∃ t, (if a.room 16 8 a.extra then (backend e m a).phase t else (backend e m a).failed t) ∧ (backend e m a).segment s t (ticksBalances a .x86_64) := by
  intro s138 hl hs
  obtain ⟨h138,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,mem⟩ := hs
  have vr := he.registry hl
  have vp := vr.balances
  have capacity : a.room 16 8 a.extra ↔ (a.count 16+a.extra)*8 ≤ a.space 16 := by simp [Args.room]
  simp only [capacity]
  obtain ⟨s142,E138⟩ : ∃ t, t = step i138 s138 := ⟨_,rfl⟩
  have L138 : s138.regs.get .r10 + 16 = addr (a.table+16) := by rw [arg2] <;> exact addrPlus _ 16
  have A138 : accessOf i138 s138 = [⟨false,addr (a.table+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i138,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L138
  have p138 := atom ha h138 (op:=i138) rfl (by change 142 ≤ 868;decide) E138 rfl rfl rfl (.read (a.table+16)) A138
  obtain ⟨T138,U138,k138⟩ := i138Write h138.atPc E138
  obtain ⟨h142,m138⟩ := h138.same T138
  have v138 : s142.regs.get .rcx = addr (a.field 16) := by rw [U138,L138,h138.read ha he (he.tableWord 16 (by decide) (by decide)) (he.layout 16 (by decide) (by decide))] <;> rfl
  obtain ⟨s145,E142⟩ : ∃ t, t = step i142 s142 := ⟨_,rfl⟩
  have p142 := atom ha h142 (op:=i142) rfl (by change 145 ≤ 868;decide) E142 rfl rfl rfl .none rfl
  obtain ⟨T142,U142,k142⟩ := i142Write h142.atPc E142
  obtain ⟨h145,m142⟩ := h142.same T142
  have v142 : s145.regs.get .rcx = addr (a.slot 16) := by rw [U142,v138,((k138 .rdi (by decide)).trans arg0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s149,E145⟩ : ∃ t, t = step i145 s145 := ⟨_,rfl⟩
  have L145 : s145.regs.get .r10 + 24 = addr (a.table+24) := by rw [((k142 .r10 (by decide)).trans ((k138 .r10 (by decide)).trans arg2))] <;> exact addrPlus _ 24
  have A145 : accessOf i145 s145 = [⟨false,addr (a.table+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L145
  have p145 := atom ha h145 (op:=i145) rfl (by change 149 ≤ 868;decide) E145 rfl rfl rfl (.read (a.table+24)) A145
  obtain ⟨T145,U145,k145⟩ := i145Write h145.atPc E145
  obtain ⟨h149,m145⟩ := h145.same T145
  have v145 : s149.regs.get .rdx = addr (a.field 24) := by rw [U145,L145,h145.read ha he (he.tableWord 24 (by decide) (by decide)) (he.layout 24 (by decide) (by decide))] <;> rfl
  obtain ⟨s152,E149⟩ : ∃ t, t = step i149 s149 := ⟨_,rfl⟩
  have p149 := atom ha h149 (op:=i149) rfl (by change 152 ≤ 868;decide) E149 rfl rfl rfl .none rfl
  obtain ⟨T149,U149,k149⟩ := i149Write h149.atPc E149
  obtain ⟨h152,m149⟩ := h149.same T149
  have v149 : s152.regs.get .rdx = addr (a.slot 24) := by rw [U149,v145,((k145 .rdi (by decide)).trans ((k142 .rdi (by decide)).trans ((k138 .rdi (by decide)).trans arg0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s155,E152⟩ : ∃ t, t = step i152 s152 := ⟨_,rfl⟩
  have L152 : s152.regs.get .rdx = addr (a.slot 24) := by rw [v149]
  have A152 : accessOf i152 s152 = [⟨false,addr (a.slot 24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L152
  have p152 := atom ha h152 (op:=i152) rfl (by change 155 ≤ 868;decide) E152 rfl rfl rfl (.read (a.slot 24)) A152
  obtain ⟨T152,U152,k152⟩ := i152Write h152.atPc E152
  obtain ⟨h155,m152⟩ := h152.same T152
  have v152 : s155.regs.get .rdx = addr (a.first 24) := by rw [U152,L152,h152.read ha he (vp.stop.word he) (vp.stop.value)] <;> rfl
  obtain ⟨s158,E155⟩ : ∃ t, t = step i155 s155 := ⟨_,rfl⟩
  have L155 : s155.regs.get .rcx = addr (a.slot 16) := by rw [((k152 .rcx (by decide)).trans ((k149 .rcx (by decide)).trans ((k145 .rcx (by decide)).trans v142)))]
  have A155 : accessOf i155 s155 = [⟨false,addr (a.slot 16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i155,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L155
  have p155 := atom ha h155 (op:=i155) rfl (by change 158 ≤ 868;decide) E155 rfl rfl rfl (.read (a.slot 16)) A155
  obtain ⟨T155,U155,k155⟩ := i155Write h155.atPc E155
  obtain ⟨h158,m155⟩ := h155.same T155
  have v155 : s158.regs.get .rax = addr (a.first 16) := by rw [U155,L155,h155.read ha he (vp.start.word he) (vp.start.value)] <;> rfl
  obtain ⟨s161,E158⟩ : ∃ t, t = step i158 s158 := ⟨_,rfl⟩
  have p158 := atom ha h158 (op:=i158) rfl (by change 161 ≤ 868;decide) E158 rfl rfl rfl .none rfl
  obtain ⟨T158,U158,k158⟩ := i158Write h158.atPc E158
  obtain ⟨h161,m158⟩ := h158.same T158
  have v158 : s161.regs.get .rdx = addr (a.space 16) := by rw [U158,((k155 .rdx (by decide)).trans v152),v155,addrMinus (vp.ordered)] <;> rfl
  obtain ⟨s165,E161⟩ : ∃ t, t = step i161 s161 := ⟨_,rfl⟩
  have L161 : s161.regs.get .rcx + 8 = addr (a.slot 16+8) := by rw [((k158 .rcx (by decide)).trans ((k155 .rcx (by decide)).trans ((k152 .rcx (by decide)).trans ((k149 .rcx (by decide)).trans ((k145 .rcx (by decide)).trans v142)))))] <;> exact addrPlus _ 8
  have A161 : accessOf i161 s161 = [⟨false,addr (a.slot 16+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L161
  have p161 := atom ha h161 (op:=i161) rfl (by change 165 ≤ 868;decide) E161 rfl rfl rfl (.read (a.slot 16+8)) A161
  obtain ⟨T161,U161,k161⟩ := i161Write h161.atPc E161
  obtain ⟨h165,m161⟩ := h161.same T161
  have v161 : s165.regs.get .rax = addr (a.count 16) := by rw [U161,L161,h161.read ha he (vp.word he) (vp.count)] <;> rfl
  obtain ⟨s168,E165⟩ : ∃ t, t = step i165 s165 := ⟨_,rfl⟩
  have p165 := atom ha h165 (op:=i165) rfl (by change 168 ≤ 868;decide) E165 rfl rfl rfl .none rfl
  obtain ⟨T165,U165,k165⟩ := i165Write h165.atPc E165
  obtain ⟨h168,m165⟩ := h165.same T165
  have v165 : s168.regs.get .rax = addr (a.count 16+a.extra) := by rw [U165,v161,((k161 .r11 (by decide)).trans ((k158 .r11 (by decide)).trans ((k155 .r11 (by decide)).trans ((k152 .r11 (by decide)).trans ((k149 .r11 (by decide)).trans ((k145 .r11 (by decide)).trans ((k142 .r11 (by decide)).trans ((k138 .r11 (by decide)).trans arg3)))))))),addrPlus] <;> rfl
  obtain ⟨s173,E168⟩ : ∃ t, t = step i168 s168 := ⟨_,rfl⟩
  have p168 := atom ha h168 (op:=i168) rfl (by change 173 ≤ 868;decide) E168 rfl rfl rfl .none rfl
  obtain ⟨T168,U168,k168⟩ := i168Write h168.atPc E168
  obtain ⟨h173,m168⟩ := h168.same T168
  have v168 : s173.regs.get .rcx = addr (8) := by rw [U168] <;> rfl
  obtain ⟨s177,E173⟩ : ∃ t, t = step i173 s173 := ⟨_,rfl⟩
  have p173 := atom ha h173 (op:=i173) rfl (by change 177 ≤ 868;decide) E173 rfl rfl rfl .none rfl
  obtain ⟨T173,U173,k173⟩ := i173Write h173.atPc E173
  obtain ⟨h177,m173⟩ := h173.same T173
  have v173 : s177.regs.get .rax = addr ((a.count 16+a.extra)*8) := by rw [U173,((k168 .rax (by decide)).trans v165),v168,addrMul] <;> rfl
  obtain ⟨s180,E177⟩ : ∃ t, t = step i177 s177 := ⟨_,rfl⟩
  have p177 := atom ha h177 (op:=i177) rfl (by change 180 ≤ 868;decide) E177 rfl rfl rfl .none rfl
  obtain ⟨T177,F177,k177⟩ := i177Write h177.atPc E177
  obtain ⟨h180,m177⟩ := h177.same T177
  by_cases ok : (a.count 16+a.extra)*8 ≤ a.space 16
  · simp only [ite_eq_left ok]
    obtain ⟨s186,E180⟩ : ∃ t, t = step i180 s180 := ⟨_,rfl⟩
    have p180 := atom ha h180 (op:=i180) rfl (by change 186 ≤ 868;decide) E180 rfl rfl rfl .none rfl
    have flag180 : Cc.eval .b s180.flags = false := by
      rw [F177,((k173 .rdx (by decide)).trans ((k168 .rdx (by decide)).trans ((k165 .rdx (by decide)).trans ((k161 .rdx (by decide)).trans v158)))),v173,below _ _ (vp.spaceLt he) (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];exact decide_eq_false (Nat.not_lt.mpr ok)
    obtain ⟨T180,k180,_⟩ := jump180 ha h180.atPc h180.guard E180 false flag180
    obtain ⟨h186,m180⟩ := h180.same T180
    exact ⟨s186,⟨h186,
        ((congrArg (fun b => b.get .rdi) k180).trans ((congrArg (fun b => b.get .rdi) k177).trans ((k173 .rdi (by decide)).trans ((k168 .rdi (by decide)).trans ((k165 .rdi (by decide)).trans ((k161 .rdi (by decide)).trans ((k158 .rdi (by decide)).trans ((k155 .rdi (by decide)).trans ((k152 .rdi (by decide)).trans ((k149 .rdi (by decide)).trans ((k145 .rdi (by decide)).trans ((k142 .rdi (by decide)).trans ((k138 .rdi (by decide)).trans arg0))))))))))))),
        ((congrArg (fun b => b.get .rsi) k180).trans ((congrArg (fun b => b.get .rsi) k177).trans ((k173 .rsi (by decide)).trans ((k168 .rsi (by decide)).trans ((k165 .rsi (by decide)).trans ((k161 .rsi (by decide)).trans ((k158 .rsi (by decide)).trans ((k155 .rsi (by decide)).trans ((k152 .rsi (by decide)).trans ((k149 .rsi (by decide)).trans ((k145 .rsi (by decide)).trans ((k142 .rsi (by decide)).trans ((k138 .rsi (by decide)).trans arg1))))))))))))),
        ((congrArg (fun b => b.get .r10) k180).trans ((congrArg (fun b => b.get .r10) k177).trans ((k173 .r10 (by decide)).trans ((k168 .r10 (by decide)).trans ((k165 .r10 (by decide)).trans ((k161 .r10 (by decide)).trans ((k158 .r10 (by decide)).trans ((k155 .r10 (by decide)).trans ((k152 .r10 (by decide)).trans ((k149 .r10 (by decide)).trans ((k145 .r10 (by decide)).trans ((k142 .r10 (by decide)).trans ((k138 .r10 (by decide)).trans arg2))))))))))))),
        ((congrArg (fun b => b.get .r11) k180).trans ((congrArg (fun b => b.get .r11) k177).trans ((k173 .r11 (by decide)).trans ((k168 .r11 (by decide)).trans ((k165 .r11 (by decide)).trans ((k161 .r11 (by decide)).trans ((k158 .r11 (by decide)).trans ((k155 .r11 (by decide)).trans ((k152 .r11 (by decide)).trans ((k149 .r11 (by decide)).trans ((k145 .r11 (by decide)).trans ((k142 .r11 (by decide)).trans ((k138 .r11 (by decide)).trans arg3))))))))))))),
        ((congrArg (fun b => b.get .rbx) k180).trans ((congrArg (fun b => b.get .rbx) k177).trans ((k173 .rbx (by decide)).trans ((k168 .rbx (by decide)).trans ((k165 .rbx (by decide)).trans ((k161 .rbx (by decide)).trans ((k158 .rbx (by decide)).trans ((k155 .rbx (by decide)).trans ((k152 .rbx (by decide)).trans ((k149 .rbx (by decide)).trans ((k145 .rbx (by decide)).trans ((k142 .rbx (by decide)).trans ((k138 .rbx (by decide)).trans arg4))))))))))))),
        ((congrArg (fun b => b.get .rbp) k180).trans ((congrArg (fun b => b.get .rbp) k177).trans ((k173 .rbp (by decide)).trans ((k168 .rbp (by decide)).trans ((k165 .rbp (by decide)).trans ((k161 .rbp (by decide)).trans ((k158 .rbp (by decide)).trans ((k155 .rbp (by decide)).trans ((k152 .rbp (by decide)).trans ((k149 .rbp (by decide)).trans ((k145 .rbp (by decide)).trans ((k142 .rbp (by decide)).trans ((k138 .rbp (by decide)).trans arg5))))))))))))),
        ((congrArg (fun b => b.get .r12) k180).trans ((congrArg (fun b => b.get .r12) k177).trans ((k173 .r12 (by decide)).trans ((k168 .r12 (by decide)).trans ((k165 .r12 (by decide)).trans ((k161 .r12 (by decide)).trans ((k158 .r12 (by decide)).trans ((k155 .r12 (by decide)).trans ((k152 .r12 (by decide)).trans ((k149 .r12 (by decide)).trans ((k145 .r12 (by decide)).trans ((k142 .r12 (by decide)).trans ((k138 .r12 (by decide)).trans arg6))))))))))))),
        ((congrArg (fun b => b.get .r13) k180).trans ((congrArg (fun b => b.get .r13) k177).trans ((k173 .r13 (by decide)).trans ((k168 .r13 (by decide)).trans ((k165 .r13 (by decide)).trans ((k161 .r13 (by decide)).trans ((k158 .r13 (by decide)).trans ((k155 .r13 (by decide)).trans ((k152 .r13 (by decide)).trans ((k149 .r13 (by decide)).trans ((k145 .r13 (by decide)).trans ((k142 .r13 (by decide)).trans ((k138 .r13 (by decide)).trans arg7))))))))))))),
        ((congrArg (fun b => b.get .r14) k180).trans ((congrArg (fun b => b.get .r14) k177).trans ((k173 .r14 (by decide)).trans ((k168 .r14 (by decide)).trans ((k165 .r14 (by decide)).trans ((k161 .r14 (by decide)).trans ((k158 .r14 (by decide)).trans ((k155 .r14 (by decide)).trans ((k152 .r14 (by decide)).trans ((k149 .r14 (by decide)).trans ((k145 .r14 (by decide)).trans ((k142 .r14 (by decide)).trans ((k138 .r14 (by decide)).trans arg8))))))))))))),
        ((congrArg (fun b => b.get .r15) k180).trans ((congrArg (fun b => b.get .r15) k177).trans ((k173 .r15 (by decide)).trans ((k168 .r15 (by decide)).trans ((k165 .r15 (by decide)).trans ((k161 .r15 (by decide)).trans ((k158 .r15 (by decide)).trans ((k155 .r15 (by decide)).trans ((k152 .r15 (by decide)).trans ((k149 .r15 (by decide)).trans ((k145 .r15 (by decide)).trans ((k142 .r15 (by decide)).trans ((k138 .r15 (by decide)).trans arg9))))))))))))),
        ((congrArg Mem.read m180).trans ((congrArg Mem.read m177).trans ((congrArg Mem.read m173).trans ((congrArg Mem.read m168).trans ((congrArg Mem.read m165).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m158).trans ((congrArg Mem.read m155).trans ((congrArg Mem.read m152).trans ((congrArg Mem.read m149).trans ((congrArg Mem.read m145).trans ((congrArg Mem.read m142).trans ((congrArg Mem.read m138).trans mem)))))))))))))⟩,
      (p138.join (p142.join (p145.join (p149.join (p152.join (p155.join (p158.join (p161.join (p165.join (p168.join (p173.join (p177.join p180))))))))))))⟩
  · simp only [ite_eq_right ok]
    obtain ⟨s862,E180⟩ : ∃ t, t = step i180 s180 := ⟨_,rfl⟩
    have p180 := atom ha h180 (op:=i180) rfl (by change 186 ≤ 868;decide) E180 rfl rfl rfl .none rfl
    have flag180 : Cc.eval .b s180.flags = true := by
      rw [F177,((k173 .rdx (by decide)).trans ((k168 .rdx (by decide)).trans ((k165 .rdx (by decide)).trans ((k161 .rdx (by decide)).trans v158)))),v173,below _ _ (vp.spaceLt he) (vr.needLt (i:=16) (n:=8) (by decide) (Or.inl (by decide)) (by decide))];exact decide_eq_true (Nat.lt_of_not_le ok)
    obtain ⟨T180,k180,_⟩ := jump180 ha h180.atPc h180.guard E180 true flag180
    obtain ⟨h862,m180⟩ := h180.same T180
    exact ⟨s862,⟨h862,
        ((congrArg (fun b => b.get .rbx) k180).trans ((congrArg (fun b => b.get .rbx) k177).trans ((k173 .rbx (by decide)).trans ((k168 .rbx (by decide)).trans ((k165 .rbx (by decide)).trans ((k161 .rbx (by decide)).trans ((k158 .rbx (by decide)).trans ((k155 .rbx (by decide)).trans ((k152 .rbx (by decide)).trans ((k149 .rbx (by decide)).trans ((k145 .rbx (by decide)).trans ((k142 .rbx (by decide)).trans ((k138 .rbx (by decide)).trans arg4))))))))))))),
        ((congrArg (fun b => b.get .rbp) k180).trans ((congrArg (fun b => b.get .rbp) k177).trans ((k173 .rbp (by decide)).trans ((k168 .rbp (by decide)).trans ((k165 .rbp (by decide)).trans ((k161 .rbp (by decide)).trans ((k158 .rbp (by decide)).trans ((k155 .rbp (by decide)).trans ((k152 .rbp (by decide)).trans ((k149 .rbp (by decide)).trans ((k145 .rbp (by decide)).trans ((k142 .rbp (by decide)).trans ((k138 .rbp (by decide)).trans arg5))))))))))))),
        ((congrArg (fun b => b.get .r12) k180).trans ((congrArg (fun b => b.get .r12) k177).trans ((k173 .r12 (by decide)).trans ((k168 .r12 (by decide)).trans ((k165 .r12 (by decide)).trans ((k161 .r12 (by decide)).trans ((k158 .r12 (by decide)).trans ((k155 .r12 (by decide)).trans ((k152 .r12 (by decide)).trans ((k149 .r12 (by decide)).trans ((k145 .r12 (by decide)).trans ((k142 .r12 (by decide)).trans ((k138 .r12 (by decide)).trans arg6))))))))))))),
        ((congrArg (fun b => b.get .r13) k180).trans ((congrArg (fun b => b.get .r13) k177).trans ((k173 .r13 (by decide)).trans ((k168 .r13 (by decide)).trans ((k165 .r13 (by decide)).trans ((k161 .r13 (by decide)).trans ((k158 .r13 (by decide)).trans ((k155 .r13 (by decide)).trans ((k152 .r13 (by decide)).trans ((k149 .r13 (by decide)).trans ((k145 .r13 (by decide)).trans ((k142 .r13 (by decide)).trans ((k138 .r13 (by decide)).trans arg7))))))))))))),
        ((congrArg (fun b => b.get .r14) k180).trans ((congrArg (fun b => b.get .r14) k177).trans ((k173 .r14 (by decide)).trans ((k168 .r14 (by decide)).trans ((k165 .r14 (by decide)).trans ((k161 .r14 (by decide)).trans ((k158 .r14 (by decide)).trans ((k155 .r14 (by decide)).trans ((k152 .r14 (by decide)).trans ((k149 .r14 (by decide)).trans ((k145 .r14 (by decide)).trans ((k142 .r14 (by decide)).trans ((k138 .r14 (by decide)).trans arg8))))))))))))),
        ((congrArg (fun b => b.get .r15) k180).trans ((congrArg (fun b => b.get .r15) k177).trans ((k173 .r15 (by decide)).trans ((k168 .r15 (by decide)).trans ((k165 .r15 (by decide)).trans ((k161 .r15 (by decide)).trans ((k158 .r15 (by decide)).trans ((k155 .r15 (by decide)).trans ((k152 .r15 (by decide)).trans ((k149 .r15 (by decide)).trans ((k145 .r15 (by decide)).trans ((k142 .r15 (by decide)).trans ((k138 .r15 (by decide)).trans arg9))))))))))))),
        ((congrArg Mem.read m180).trans ((congrArg Mem.read m177).trans ((congrArg Mem.read m173).trans ((congrArg Mem.read m168).trans ((congrArg Mem.read m165).trans ((congrArg Mem.read m161).trans ((congrArg Mem.read m158).trans ((congrArg Mem.read m155).trans ((congrArg Mem.read m152).trans ((congrArg Mem.read m149).trans ((congrArg Mem.read m145).trans ((congrArg Mem.read m142).trans ((congrArg Mem.read m138).trans mem)))))))))))))⟩,
      (p138.join (p142.join (p145.join (p149.join (p152.join (p155.join (p158.join (p161.join (p165.join (p168.join (p173.join (p177.join p180))))))))))))⟩

end Lantern.X86_64.BlockRoom
