import LanternProofs.X86_64.SrLayout.Support
namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Cpu where
  mem := fun s => s.mem.read
  segment := Prefix e m a
  chain := fun x y => x.join y
  start s :=
    Ready e a 14 s ∧
    s.regs.get .rdi = addr a.validators ∧
    s.regs.get .rsi = addr a.table ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr a.trees ∧
    (∀ q, Writable a q → s.mem.read q = m q)
  row h pos s :=
    Ready e a 38 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest h) ∧
    s.regs.get .r13 = addr pos ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24
  level h pos z n x y s :=
    Ready e a 102 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest h) ∧
    s.regs.get .r13 = addr pos ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24 ∧
    s.regs.get .rdi = addr (z.cap a.count) ∧
    s.regs.get .rsi = addr z.width ∧
    s.regs.get .rcx = addr n ∧
    s.regs.get .rdx = addr x ∧
    s.regs.get .r8 = addr y
  total h pos z s :=
    Ready e a 131 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest h) ∧
    s.regs.get .r13 = addr pos ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24 ∧
    s.regs.get .rdi = addr (z.cap a.count) ∧
    s.regs.get .rsi = addr z.width ∧
    s.regs.get .rdx = addr (levels (z.cap a.count)).1 ∧
    s.regs.get .r8 = addr (levels (z.cap a.count)).2
  mode h pos z s :=
    Ready e a 165 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest h) ∧
    s.regs.get .r13 = addr (z.next a.count pos) ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24 ∧
    s.regs.get .rdi = addr (z.cap a.count) ∧
    s.regs.get .rsi = addr z.width ∧
    s.regs.get .rcx = addr pos ∧
    s.regs.get .rdx = addr (z.dirty a.count pos) ∧
    s.regs.get .r8 = addr (levels (z.cap a.count)).2 ∧
    s.regs.get .rax = addr (z.copies a.count pos)
  bits h pos z i n s :=
    Ready e a 206 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest (h+48)) ∧
    s.regs.get .r13 = addr (z.next a.count pos) ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24 ∧
    s.regs.get .r8 = addr n ∧
    s.regs.get .rax = addr (a.base+z.dirty a.count pos+8*i)
  turnAt h pos s :=
    Ready e a 228 s ∧
    s.regs.get .rbx = addr a.count ∧
    s.regs.get .r12 = addr (a.table+h) ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .rbp = addr (a.dest (h+48)) ∧
    s.regs.get .r13 = addr pos ∧
    s.regs.get .r14 = addr (a.table+header a.rows) ∧
    s.regs.get .r9 = addr a.trees - 24
  reportAt s :=
    Ready e a 241 s ∧
    s.regs.get .r15 = addr a.size ∧
    s.regs.get .r13 = addr a.need
  done s :=
    Ready e a 244 s

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 24 (header a.rows) t ∧
    (∀ q, Writable a q → (backend e m a).mem t q = m q) ∧ (backend e m a).segment s t (opening a .x86_64) := by
  intro s hs
  let s7 := s
  obtain ⟨h7,r0,r1,r2,r3,mem⟩ := hs
  obtain ⟨s8,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have G7 := he.countWord
  have L7 : (s7.regs.get .rdi) = addr a.validators := by rw [r0]
  have A7 : accessOf i7 s7 = [⟨false,addr a.validators,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L7
  have w7 := atom ha h7 (op:=i7) rfl (by change 17 ≤ 261;decide) E7 rfl rfl rfl (.read a.validators) A7
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h8,m7⟩ := h7.same T7
  have v7 : s8.regs.get .rbx = addr a.count := by rw [U7,L7,h7.read ha he G7 he.countEq]
  obtain ⟨s9,E8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have w8 := atom ha h8 (op:=i8) rfl (by change 20 ≤ 261;decide) E8 rfl rfl rfl .none rfl
  obtain ⟨T8,U8,k8⟩ := i8Write h8.atPc E8
  obtain ⟨h9,m8⟩ := h8.same T8
  have v8 : s9.regs.get .rbp = addr a.trees := by rw [U8,((k7 .rcx (by decide)).trans r3)] <;> rfl
  obtain ⟨s10,E9⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  have w9 := atom ha h9 (op:=i9) rfl (by change 23 ≤ 261;decide) E9 rfl rfl rfl .none rfl
  obtain ⟨T9,U9,k9⟩ := i9Write h9.atPc E9
  obtain ⟨h10,m9⟩ := h9.same T9
  have v9 : s10.regs.get .r15 = addr a.size := by rw [U9,((k8 .rdx (by decide)).trans ((k7 .rdx (by decide)).trans r2))] <;> rfl
  obtain ⟨s11,E10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  have G10 := he.fixedWord
  have L10 : (s10.regs.get .rsi) = addr a.table := by rw [((k9 .rsi (by decide)).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans r1)))]
  have A10 : accessOf i10 s10 = [⟨false,addr a.table,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i10,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L10
  have w10 := atom ha h10 (op:=i10) rfl (by change 26 ≤ 261;decide) E10 rfl rfl rfl (.read a.table) A10
  obtain ⟨T10,U10,k10⟩ := i10Write h10.atPc E10
  obtain ⟨h11,m10⟩ := h10.same T10
  have v10 : s11.regs.get .r13 = addr (header a.rows) := by rw [U10,L10,h10.read ha he G10 he.tableEq]
  obtain ⟨s12,E11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have w11 := atom ha h11 (op:=i11) rfl (by change 30 ≤ 261;decide) E11 rfl rfl rfl .none rfl
  obtain ⟨T11,U11,k11⟩ := i11Write h11.atPc E11
  obtain ⟨h12,m11⟩ := h11.same T11
  have v11 : s12.regs.get .r14 = addr (a.table+header a.rows) := by rw [U11,((k10 .rsi (by decide)).trans ((k9 .rsi (by decide)).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans r1)))),v10,addrPlus] <;> rfl
  obtain ⟨s13,E12⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have w12 := atom ha h12 (op:=i12) rfl (by change 34 ≤ 261;decide) E12 rfl rfl rfl .none rfl
  obtain ⟨T12,U12,k12⟩ := i12Write h12.atPc E12
  obtain ⟨h13,m12⟩ := h12.same T12
  have v12 : s13.regs.get .r12 = addr (a.table+24) := by rw [U12,((k11 .rsi (by decide)).trans ((k10 .rsi (by decide)).trans ((k9 .rsi (by decide)).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans r1))))),show (24 : Val) = addr 24 from rfl,addrPlus] <;> rfl
  obtain ⟨s14,E13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have w13 := atom ha h13 (op:=i13) rfl (by change 38 ≤ 261;decide) E13 rfl rfl rfl .none rfl
  obtain ⟨T13,U13,k13⟩ := i13Write h13.atPc E13
  obtain ⟨h14,m13⟩ := h13.same T13
  have v13 : s14.regs.get .r9 = addr a.trees - 24 := by rw [U13,((k12 .rcx (by decide)).trans ((k11 .rcx (by decide)).trans ((k10 .rcx (by decide)).trans ((k9 .rcx (by decide)).trans ((k8 .rcx (by decide)).trans ((k7 .rcx (by decide)).trans r3)))))),← BitVec.sub_eq_add_neg] <;> rfl
  exact ⟨s14,⟨h14,
    ((k13 .rbx (by decide)).trans ((k12 .rbx (by decide)).trans ((k11 .rbx (by decide)).trans ((k10 .rbx (by decide)).trans ((k9 .rbx (by decide)).trans ((k8 .rbx (by decide)).trans v7)))))),
    ((k13 .r12 (by decide)).trans v12),
    ((k13 .r15 (by decide)).trans ((k12 .r15 (by decide)).trans ((k11 .r15 (by decide)).trans ((k10 .r15 (by decide)).trans v9)))),
    (((k13 .rbp (by decide)).trans ((k12 .rbp (by decide)).trans ((k11 .rbp (by decide)).trans ((k10 .rbp (by decide)).trans ((k9 .rbp (by decide)).trans v8)))))).trans (congrArg addr he.dest0),
    ((k13 .r13 (by decide)).trans ((k12 .r13 (by decide)).trans ((k11 .r13 (by decide)).trans v10))),
    ((k13 .r14 (by decide)).trans ((k12 .r14 (by decide)).trans v11)),
    v13⟩,
    fun q hq => (congrFun (congrArg Mem.read ((m13).trans ((m12).trans ((m11).trans ((m10).trans ((m9).trans ((m8).trans m7))))))) q).trans (mem q hq),
    ((w7).join ((w8).join ((w9).join ((w10).join ((w11).join ((w12).join w13))))))⟩

end Lantern.X86_64.SrLayout
