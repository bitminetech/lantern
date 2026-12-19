import LanternProofs.X86_64.UpgradeSize.Inspect
namespace Lantern.X86_64.UpgradeSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.UpgradeSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem inspectStandard (ha : admitted e m a) (he : Entry m a) {s i n pos}
    (total : i+(n+1) = a.count) (hz : a.other ≠ 0) (ac : (a.record i).activation ≠ 18446744073709551615) (cr : (a.record i).credential ≠ 2#8)
    (hs : (backend e m a).scan pos i (n+1) s) :
    ∃ t, inspected e m a pos i (n+1) t ∧ (backend e m a).segment s t (checks .x86_64 a i) := by
  have lt : i < a.count := by omega
  obtain ⟨cur,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  simp [checks,inspected,Args.queued,hz,ac,cr]
  rw [ite_eq_right hz] at cur
  let s168 := s
  have h168 := cur
  obtain ⟨s171,E168⟩ : ∃ t, t = step i146 s168 := ⟨_,rfl⟩
  have p168 := atom ha h168 (op:=i146) rfl (by change 171 ≤ 259;decide) E168 rfl rfl rfl .none rfl
  obtain ⟨T168,F168,k168⟩ := i146Write h168.atPc E168
  obtain ⟨h171,m168⟩ := h168.same T168
  obtain ⟨s173,E171⟩ : ∃ t, t = step i147 s171 := ⟨_,rfl⟩
  have p171 := atom ha h171 (op:=i147) rfl (by change 173 ≤ 259;decide) E171 rfl rfl rfl .none rfl
  have flag171 : Cc.eval .e s171.flags = false := by
    rw [F168,testZero];exact decide_eq_false (by rw [arg3];exact notZero (by omega) (boundedCount he total))
  obtain ⟨T171,k171,_⟩ := jump147 ha h171.atPc h171.guard E171 false flag171
  obtain ⟨h173,m171⟩ := h171.same T171
  have hi := actBound he hz lt
  have flag : ¬addr (a.record i).activation = 18446744073709551615 := fun q => ac ((activeEq _ hi).mp q)
  obtain ⟨s178,E173⟩ : ∃ t, t = step i148 s173 := ⟨_,rfl⟩
  have L173 : s173.regs.get .rsi + 104 = addr (a.item i+104) := by rw [((congrArg (fun b => b.get .rsi) k171).trans ((congrArg (fun b => b.get .rsi) k168).trans arg2))];exact addrPlus _ 104
  have A173 : accessOf i148 s173 = [⟨false,addr (a.item i+104),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L173
  have p173 := atom ha h173 (op:=i148) rfl (by change 178 ≤ 259;decide) E173 rfl rfl rfl (.read (a.item i+104)) A173
  obtain ⟨T173,F173,k173⟩ := i148Write h173.atPc E173
  obtain ⟨h178,m173⟩ := h173.same T173
  obtain ⟨s180,E178⟩ : ∃ t, t = step i149 s178 := ⟨_,rfl⟩
  have p178 := atom ha h178 (op:=i149) rfl (by change 180 ≤ 259;decide) E178 rfl rfl rfl .none rfl
  have flag178 : Cc.eval .e s178.flags = false := by
    rw [F173,L173,h173.read ha he (he.source.actWord he lt hz) (he.source.activation hz i lt),eqQ];exact decide_eq_false flag
  obtain ⟨T178,k178,_⟩ := jump149 ha h178.atPc h178.guard E178 false flag178
  obtain ⟨h180,m178⟩ := h178.same T178
  obtain ⟨s184,E180⟩ : ∃ t, t = step i150 s180 := ⟨_,rfl⟩
  have L180 : s180.regs.get .rsi + 48 = addr (a.item i+48) := by rw [((congrArg (fun b => b.get .rsi) k178).trans ((congrArg (fun b => b.get .rsi) k173).trans ((congrArg (fun b => b.get .rsi) k171).trans ((congrArg (fun b => b.get .rsi) k168).trans arg2))))];exact addrPlus _ 48
  have A180 : accessOf i150 s180 = [⟨false,addr (a.item i+48),1⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i150,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L180
  have p180 := atom ha h180 (op:=i150) rfl (by change 184 ≤ 259;decide) E180 rfl rfl rfl (.byte (a.item i+48)) A180
  obtain ⟨T180,F180,k180⟩ := i150Write h180.atPc E180
  obtain ⟨h184,m180⟩ := h180.same T180
  obtain ⟨s200,E184⟩ : ∃ t, t = step i151 s184 := ⟨_,rfl⟩
  have p184 := atom ha h184 (op:=i151) rfl (by change 186 ≤ 259;decide) E184 rfl rfl rfl .none rfl
  have flag184 : Cc.eval .ne s184.flags = true := by
    rw [F180,L180,readOne,((congrArg Mem.read m178).trans ((congrArg Mem.read m173).trans ((congrArg Mem.read m171).trans ((congrArg Mem.read m168).trans mem)))),he.source.credential i lt,show (2 : Val) = (2#8).zeroExtend 64 from rfl,neB];exact decide_eq_true cr
  obtain ⟨T184,k184,_⟩ := jump151 ha h184.atPc h184.guard E184 true flag184
  obtain ⟨h200,m184⟩ := h184.same T184
  exact ⟨s200,⟨by rw [ite_eq_right hz];exact h200,
      ((congrArg (fun b => b.get .rdx) k184).trans ((congrArg (fun b => b.get .rdx) k180).trans ((congrArg (fun b => b.get .rdx) k178).trans ((congrArg (fun b => b.get .rdx) k173).trans ((congrArg (fun b => b.get .rdx) k171).trans ((congrArg (fun b => b.get .rdx) k168).trans arg0)))))),
      ((congrArg (fun b => b.get .r8) k184).trans ((congrArg (fun b => b.get .r8) k180).trans ((congrArg (fun b => b.get .r8) k178).trans ((congrArg (fun b => b.get .r8) k173).trans ((congrArg (fun b => b.get .r8) k171).trans ((congrArg (fun b => b.get .r8) k168).trans arg1)))))),
      ((congrArg (fun b => b.get .rsi) k184).trans ((congrArg (fun b => b.get .rsi) k180).trans ((congrArg (fun b => b.get .rsi) k178).trans ((congrArg (fun b => b.get .rsi) k173).trans ((congrArg (fun b => b.get .rsi) k171).trans ((congrArg (fun b => b.get .rsi) k168).trans arg2)))))),
      ((congrArg (fun b => b.get .r10) k184).trans ((congrArg (fun b => b.get .r10) k180).trans ((congrArg (fun b => b.get .r10) k178).trans ((congrArg (fun b => b.get .r10) k173).trans ((congrArg (fun b => b.get .r10) k171).trans ((congrArg (fun b => b.get .r10) k168).trans arg3)))))),
      (fun _ => ((congrArg (fun b => b.get .rdi) k184).trans ((congrArg (fun b => b.get .rdi) k180).trans ((congrArg (fun b => b.get .rdi) k178).trans ((congrArg (fun b => b.get .rdi) k173).trans ((congrArg (fun b => b.get .rdi) k171).trans ((congrArg (fun b => b.get .rdi) k168).trans (arg4 hz)))))))),
      (fun _ => ((congrArg (fun b => b.get .r11) k184).trans ((congrArg (fun b => b.get .r11) k180).trans ((congrArg (fun b => b.get .r11) k178).trans ((congrArg (fun b => b.get .r11) k173).trans ((congrArg (fun b => b.get .r11) k171).trans ((congrArg (fun b => b.get .r11) k168).trans (arg5 hz)))))))),
      ((congrArg (fun b => b.get .rbx) k184).trans ((congrArg (fun b => b.get .rbx) k180).trans ((congrArg (fun b => b.get .rbx) k178).trans ((congrArg (fun b => b.get .rbx) k173).trans ((congrArg (fun b => b.get .rbx) k171).trans ((congrArg (fun b => b.get .rbx) k168).trans arg6)))))),
      ((congrArg (fun b => b.get .rbp) k184).trans ((congrArg (fun b => b.get .rbp) k180).trans ((congrArg (fun b => b.get .rbp) k178).trans ((congrArg (fun b => b.get .rbp) k173).trans ((congrArg (fun b => b.get .rbp) k171).trans ((congrArg (fun b => b.get .rbp) k168).trans arg7)))))),
      ((congrArg (fun b => b.get .r12) k184).trans ((congrArg (fun b => b.get .r12) k180).trans ((congrArg (fun b => b.get .r12) k178).trans ((congrArg (fun b => b.get .r12) k173).trans ((congrArg (fun b => b.get .r12) k171).trans ((congrArg (fun b => b.get .r12) k168).trans arg8)))))),
      ((congrArg (fun b => b.get .r13) k184).trans ((congrArg (fun b => b.get .r13) k180).trans ((congrArg (fun b => b.get .r13) k178).trans ((congrArg (fun b => b.get .r13) k173).trans ((congrArg (fun b => b.get .r13) k171).trans ((congrArg (fun b => b.get .r13) k168).trans arg9)))))),
      ((congrArg (fun b => b.get .r14) k184).trans ((congrArg (fun b => b.get .r14) k180).trans ((congrArg (fun b => b.get .r14) k178).trans ((congrArg (fun b => b.get .r14) k173).trans ((congrArg (fun b => b.get .r14) k171).trans ((congrArg (fun b => b.get .r14) k168).trans arg10)))))),
      ((congrArg (fun b => b.get .r15) k184).trans ((congrArg (fun b => b.get .r15) k180).trans ((congrArg (fun b => b.get .r15) k178).trans ((congrArg (fun b => b.get .r15) k173).trans ((congrArg (fun b => b.get .r15) k171).trans ((congrArg (fun b => b.get .r15) k168).trans arg11)))))),
      ((congrArg Mem.read m184).trans ((congrArg Mem.read m180).trans ((congrArg Mem.read m178).trans ((congrArg Mem.read m173).trans ((congrArg Mem.read m171).trans ((congrArg Mem.read m168).trans mem))))))⟩,
    (p168.join (p171.join (p173.join (p178.join (p180.join p184)))))⟩

end Lantern.X86_64.UpgradeSize
