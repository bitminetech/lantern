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

theorem blockOldItem (ha : admitted e m a) (he : Entry m a) :
    ∀ {s p n ns left}, Walk m a p (n::ns) → n ≤ left → (backend e m a).oldItem p ns.length left s →
    ∃ t, (backend e m a).oldTest (p+n) ns.length (left-n) t ∧ (backend e m a).segment s t (ticksOldItem p .x86_64) := by
  intro s788 p n ns left w hl hs
  obtain ⟨h788,arg0,arg1,arg2,arg3,arg4,arg5,arg6,arg7,arg8,arg9,arg10,arg11,mem⟩ := hs
  obtain ⟨s791,E788⟩ : ∃ t, t = step i788 s788 := ⟨_,rfl⟩
  have L788 : s788.regs.get .rax = addr (p) := by rw [arg3]
  have A788 : accessOf i788 s788 = [⟨false,addr (p),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i788,Ea.addr,Ea.offset,Scale.toVal,BitVec.mul_one]
    simpa [addr,BitVec.add_assoc] using L788
  have p788 := atom ha h788 (op:=i788) rfl (by change 791 ≤ 868;decide) E788 rfl rfl rfl (.read (p)) A788
  obtain ⟨T788,U788,k788⟩ := i788Write h788.atPc E788
  obtain ⟨h791,m788⟩ := h788.same T788
  have v788 : s791.regs.get .rcx = addr (n) := by rw [U788,L788,h788.read ha he (w.word he) (w.read)] <;> rfl
  obtain ⟨s794,E791⟩ : ∃ t, t = step i791 s791 := ⟨_,rfl⟩
  have p791 := atom ha h791 (op:=i791) rfl (by change 794 ≤ 868;decide) E791 rfl rfl rfl .none rfl
  obtain ⟨T791,U791,k791⟩ := i791Write h791.atPc E791
  obtain ⟨h794,m791⟩ := h791.same T791
  have v791 : s794.regs.get .rdx = addr (left-n) := by rw [U791,((k788 .rdx (by decide)).trans arg5),v788,addrMinus hl] <;> rfl
  obtain ⟨s797,E794⟩ : ∃ t, t = step i794 s794 := ⟨_,rfl⟩
  have p794 := atom ha h794 (op:=i794) rfl (by change 797 ≤ 868;decide) E794 rfl rfl rfl .none rfl
  obtain ⟨T794,U794,k794⟩ := i794Write h794.atPc E794
  obtain ⟨h797,m794⟩ := h794.same T794
  have v794 : s797.regs.get .rax = addr (p+n) := by rw [U794,((k791 .rax (by decide)).trans ((k788 .rax (by decide)).trans arg3)),((k791 .rcx (by decide)).trans v788),addrPlus] <;> rfl
  have dec : addr (ns.length+1) - addr 1 = addr ns.length := by rw [← addrPlus,BitVec.add_sub_cancel]
  obtain ⟨s801,E797⟩ : ∃ t, t = step i797 s797 := ⟨_,rfl⟩
  have p797 := atom ha h797 (op:=i797) rfl (by change 801 ≤ 868;decide) E797 rfl rfl rfl .none rfl
  obtain ⟨T797,U797,k797⟩ := i797Write h797.atPc E797
  obtain ⟨h801,m797⟩ := h797.same T797
  have v797 : s801.regs.get .r9 = addr (ns.length) := by rw [U797,((k794 .r9 (by decide)).trans ((k791 .r9 (by decide)).trans ((k788 .r9 (by decide)).trans arg4))),show (1 : Val) = addr 1 from rfl,dec] <;> rfl
  obtain ⟨s783,E801⟩ : ∃ t, t = step i801 s801 := ⟨_,rfl⟩
  have p801 := atom ha h801 (op:=i801) rfl (by change 803 ≤ 868;decide) E801 rfl rfl rfl .none rfl
  obtain ⟨T801,k801⟩ := jump801 ha h801.atPc h801.guard E801
  obtain ⟨h783,m801⟩ := h801.same T801
  exact ⟨s783,⟨h783,
      ((congrArg (fun b => b.get .rdi) k801).trans ((k797 .rdi (by decide)).trans ((k794 .rdi (by decide)).trans ((k791 .rdi (by decide)).trans ((k788 .rdi (by decide)).trans arg0))))),
      ((congrArg (fun b => b.get .r10) k801).trans ((k797 .r10 (by decide)).trans ((k794 .r10 (by decide)).trans ((k791 .r10 (by decide)).trans ((k788 .r10 (by decide)).trans arg1))))),
      ((congrArg (fun b => b.get .r11) k801).trans ((k797 .r11 (by decide)).trans ((k794 .r11 (by decide)).trans ((k791 .r11 (by decide)).trans ((k788 .r11 (by decide)).trans arg2))))),
      ((congrArg (fun b => b.get .rax) k801).trans ((k797 .rax (by decide)).trans v794)),
      ((congrArg (fun b => b.get .r9) k801).trans v797),
      ((congrArg (fun b => b.get .rdx) k801).trans ((k797 .rdx (by decide)).trans ((k794 .rdx (by decide)).trans v791))),
      ((congrArg (fun b => b.get .rbx) k801).trans ((k797 .rbx (by decide)).trans ((k794 .rbx (by decide)).trans ((k791 .rbx (by decide)).trans ((k788 .rbx (by decide)).trans arg6))))),
      ((congrArg (fun b => b.get .rbp) k801).trans ((k797 .rbp (by decide)).trans ((k794 .rbp (by decide)).trans ((k791 .rbp (by decide)).trans ((k788 .rbp (by decide)).trans arg7))))),
      ((congrArg (fun b => b.get .r12) k801).trans ((k797 .r12 (by decide)).trans ((k794 .r12 (by decide)).trans ((k791 .r12 (by decide)).trans ((k788 .r12 (by decide)).trans arg8))))),
      ((congrArg (fun b => b.get .r13) k801).trans ((k797 .r13 (by decide)).trans ((k794 .r13 (by decide)).trans ((k791 .r13 (by decide)).trans ((k788 .r13 (by decide)).trans arg9))))),
      ((congrArg (fun b => b.get .r14) k801).trans ((k797 .r14 (by decide)).trans ((k794 .r14 (by decide)).trans ((k791 .r14 (by decide)).trans ((k788 .r14 (by decide)).trans arg10))))),
      ((congrArg (fun b => b.get .r15) k801).trans ((k797 .r15 (by decide)).trans ((k794 .r15 (by decide)).trans ((k791 .r15 (by decide)).trans ((k788 .r15 (by decide)).trans arg11))))),
      ((congrArg Mem.read m801).trans ((congrArg Mem.read m797).trans ((congrArg Mem.read m794).trans ((congrArg Mem.read m791).trans ((congrArg Mem.read m788).trans mem)))))⟩,
    (p788.join (p791.join (p794.join (p797.join p801))))⟩

end Lantern.X86_64.BlockRoom
