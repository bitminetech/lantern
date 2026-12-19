import LanternProofs.X86_64.BeaconStateCopy.Support
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Reference.StateCopySize (rounded limitTest sumOver allottedLt spaceEq spaceLt)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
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

def backend (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Backend Cpu where
  mem := fun s => s.mem.read
  segment := Prefix e m a
  chain := fun x y => x.join y
  start s :=
    Ready e a 0 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  row b h pos s :=
    Ready e a 60 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  field b h pos z s :=
    Ready e a (if z.row.stride = 0 then 97 else 88) s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rax = addr (a.state+z.row.field) ∧
    s.regs.get .r10 = addr z.count ∧
    s.regs.get .r11 = addr z.row.stride ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  scan b h pos z i n s :=
    Ready e a 106 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rax = addr (a.state+z.offset+ i) ∧
    s.regs.get .r10 = addr n ∧
    s.regs.get .r9 = addr i ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  amount b h pos z s :=
    Ready e a 126 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .r9 = addr z.used ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  ready b h pos z s :=
    Ready e a 187 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .r9 = addr z.used ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  check b h pos z s :=
    Ready e a 206 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .r9 = addr z.used ∧
    s.regs.get .r10 = addr z.extra ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  plus b h pos z s :=
    Ready e a 219 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .r9 = addr (z.used+z.request) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  round b h pos z s :=
    Ready e a 236 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .r9 = addr (z.allotted+7) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  turnAt b h pos s :=
    Ready e a 249 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  failed b s :=
    Ready e a 272 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = b
  done n s :=
    Ready e a (if n = 0 then 265 else if n = 1 then 271 else 277) s ∧
    s.regs.get .rax = addr n ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15

def firstRow (e : Env) (m : Lantern.Reference.Memory) (a : Args) (h pos : Nat) (s : Cpu) :=
    Ready e a 14 s ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rsi = addr a.room ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m

theorem openTable (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, firstRow e m a 8 a.fixed t ∧ (backend e m a).segment s t (beginAt a .x86_64) := by
  intro s0 hs
  obtain ⟨h0,r0,r1,r2,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s1,E0⟩ : ∃ t, t = step (i0 (displacement e a)) s0 := ⟨_,rfl⟩
  have w0 := atom ha h0 (op:=i0 (displacement e a)) rfl (by change 7 ≤ 278;decide) E0 rfl rfl rfl .none rfl
  obtain ⟨T0,U0,k0⟩ := addressWrite _ h0.atPc E0
  obtain ⟨h1,m0⟩ := h0.same T0
  have v0 : s1.regs.get .rcx = addr a.table := by
    rw [U0,h0.atPc.pc,show addr 0 = 0#64 from rfl,BitVec.add_zero,displacement];bv_omega
  obtain ⟨s2,E1⟩ : ∃ t, t = step i1 s1 := ⟨_,rfl⟩
  have G1 := he.layout.fixedWord
  have L1 : (s1.regs.get .rcx) = addr a.table := by rw [v0]
  have A1 : accessOf i1 s1 = [⟨false,addr a.table,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i1,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L1
  have w1 := atom ha h1 (op:=i1) rfl (by change 10 ≤ 278;decide) E1 rfl rfl rfl (.read a.table) A1
  obtain ⟨T1,U1,k1⟩ := i1Write h1.atPc E1
  obtain ⟨h2,m1⟩ := h1.same T1
  have v1 : s2.regs.get .r8 = addr a.fixed := by rw [U1,L1,h1.read ha he G1 he.layout.fixedEq]
  obtain ⟨s3,E2⟩ : ∃ t, t = step i2 s2 := ⟨_,rfl⟩
  have w2 := atom ha h2 (op:=i2) rfl (by change 14 ≤ 278;decide) E2 rfl rfl rfl .none rfl
  obtain ⟨T2,U2,k2⟩ := i2Write h2.atPc E2
  obtain ⟨h3,m2⟩ := h2.same T2
  have v2 : s3.regs.get .rcx = addr (a.table+8) := by rw [U2,((k1 .rcx (by decide)).trans v0),show (8 : Val) = addr 8 from rfl,addrPlus] <;> rfl
  exact ⟨s3,⟨h3,
    ((k2 .rdi (by decide)).trans ((k1 .rdi (by decide)).trans ((k0 .rdi (by decide)).trans r0))),
    ((k2 .rsi (by decide)).trans ((k1 .rsi (by decide)).trans ((k0 .rsi (by decide)).trans r1))),
    ((k2 .rdx (by decide)).trans ((k1 .rdx (by decide)).trans ((k0 .rdx (by decide)).trans r2))),
    v2,
    ((k2 .r8 (by decide)).trans v1),
    ((k2 .rbx (by decide)).trans ((k1 .rbx (by decide)).trans ((k0 .rbx (by decide)).trans r9))),
    ((k2 .rbp (by decide)).trans ((k1 .rbp (by decide)).trans ((k0 .rbp (by decide)).trans r10))),
    ((k2 .r12 (by decide)).trans ((k1 .r12 (by decide)).trans ((k0 .r12 (by decide)).trans r11))),
    ((k2 .r13 (by decide)).trans ((k1 .r13 (by decide)).trans ((k0 .r13 (by decide)).trans r12))),
    ((k2 .r14 (by decide)).trans ((k1 .r14 (by decide)).trans ((k0 .r14 (by decide)).trans r13))),
    ((k2 .r15 (by decide)).trans ((k1 .r15 (by decide)).trans ((k0 .r15 (by decide)).trans r14))),
    (congrArg Mem.read ((m2).trans ((m1).trans m0))).trans mem⟩,
    ((w0).join ((w1).join w2))⟩

theorem blockLoad (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → (backend e m a).row b h pos s →
    ∃ t, (backend e m a).field b h pos z t ∧ (backend e m a).segment s t (Lantern.Proofs.BeaconStateCopy.fetch a h .x86_64 ++ fields a h z .x86_64) := by
  intro b s3 h pos z rs _stable cur hs
  obtain ⟨h3,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s4,E3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  have G3 := cur.firstWord he.layout
  have L3 : (s3.regs.get .rcx) = addr (a.table+h) := by rw [r3]
  have A3 : accessOf i3 s3 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L3
  have w3 := atom ha h3 (op:=i3) rfl (by change 63 ≤ 278;decide) E3 rfl rfl rfl (.read (a.table+h)) A3
  obtain ⟨T3,U3,k3⟩ := i3Write h3.atPc E3
  obtain ⟨h4,m3⟩ := h3.same T3
  have v3 : s4.regs.get .rax = addr z.row.field := by rw [U3,L3,h3.read ha he G3 cur.loaded.field]
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  obtain ⟨s5,E4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  have w4 := atom ha h4 (op:=i4) rfl (by change 66 ≤ 278;decide) E4 rfl rfl rfl .none rfl
  obtain ⟨T4,F4,k4⟩ := i4Write h4.atPc E4
  obtain ⟨h5,m4⟩ := h4.same T4
  obtain ⟨s6,E5⟩ : ∃ t, t = step i5 s5 := ⟨_,rfl⟩
  have w5 := atom ha h5 (op:=i5) rfl (by change 72 ≤ 278;decide) E5 rfl rfl rfl .none rfl
  have flag5 : Cc.eval .e s5.flags = false := by rw [F4,testZero,v3,decide_eq_false ne]
  obtain ⟨T5,k5,_⟩ := jump5 ha h5.atPc h5.guard E5 false flag5
  obtain ⟨h6,m5⟩ := h5.same T5
  obtain ⟨s7,E6⟩ : ∃ t, t = step i6 s6 := ⟨_,rfl⟩
  have w6 := atom ha h6 (op:=i6) rfl (by change 75 ≤ 278;decide) E6 rfl rfl rfl .none rfl
  obtain ⟨T6,U6,k6⟩ := i6Write h6.atPc E6
  obtain ⟨h7,m6⟩ := h6.same T6
  have v6 : s7.regs.get .rax = addr (a.state+z.row.field) := by rw [U6,((congrArg (fun b => b.get .rax) k5).trans ((congrArg (fun b => b.get .rax) k4).trans v3)),((congrArg (fun b => b.get .rdi) k5).trans ((congrArg (fun b => b.get .rdi) k4).trans ((k3 .rdi (by decide)).trans r0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s8,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have G7 := cur.countWord he.layout
  have L7 : (s7.regs.get .rax + 8) = addr (a.state+z.row.field+8) := by rw [v6]; exact addrPlus (a.state+z.row.field) 8
  have A7 : accessOf i7 s7 = [⟨false,addr (a.state+z.row.field+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L7
  have w7 := atom ha h7 (op:=i7) rfl (by change 79 ≤ 278;decide) E7 rfl rfl rfl (.read (a.state+z.row.field+8)) A7
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h8,m7⟩ := h7.same T7
  have v7 : s8.regs.get .r10 = addr z.count := by rw [U7,L7,h7.read ha he G7 cur.valid.countEq]
  obtain ⟨s9,E8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have G8 := cur.tableWord (i:=8) he.layout (by decide) (by decide)
  have L8 : (s8.regs.get .rcx + 8) = addr (a.table+h+8) := by rw [((k7 .rcx (by decide)).trans ((k6 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k5).trans ((congrArg (fun b => b.get .rcx) k4).trans ((k3 .rcx (by decide)).trans r3)))))]; exact addrPlus (a.table+h) 8
  have A8 : accessOf i8 s8 = [⟨false,addr (a.table+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L8
  have w8 := atom ha h8 (op:=i8) rfl (by change 83 ≤ 278;decide) E8 rfl rfl rfl (.read (a.table+h+8)) A8
  obtain ⟨T8,U8,k8⟩ := i8Write h8.atPc E8
  obtain ⟨h9,m8⟩ := h8.same T8
  have v8 : s9.regs.get .r11 = addr z.row.stride := by rw [U8,L8,h8.read ha he G8 cur.loaded.stride]
  by_cases hz : z.row.stride = 0
  · have h0 : addr z.row.stride = 0 := by rw [hz];rfl
    obtain ⟨s10,E9⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
    have w9 := atom ha h9 (op:=i9) rfl (by change 86 ≤ 278;decide) E9 rfl rfl rfl .none rfl
    obtain ⟨T9,F9,k9⟩ := i9Write h9.atPc E9
    obtain ⟨h10,m9⟩ := h9.same T9
    obtain ⟨s14,E10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
    have w10 := atom ha h10 (op:=i10) rfl (by change 88 ≤ 278;decide) E10 rfl rfl rfl .none rfl
    have flag10 : Cc.eval .e s10.flags = true := by rw [F9,testZero,v8,decide_eq_true h0]
    obtain ⟨T10,k10,_⟩ := jump10 ha h10.atPc h10.guard E10 true flag10
    obtain ⟨h14,m10⟩ := h10.same T10
    exact ⟨s14,⟨by rw [ite_eq_left hz];exact h14,
      ((congrArg (fun b => b.get .rdi) k10).trans ((congrArg (fun b => b.get .rdi) k9).trans ((k8 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans ((k6 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k5).trans ((congrArg (fun b => b.get .rdi) k4).trans ((k3 .rdi (by decide)).trans r0)))))))),
      ((congrArg (fun b => b.get .rsi) k10).trans ((congrArg (fun b => b.get .rsi) k9).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans ((k6 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k5).trans ((congrArg (fun b => b.get .rsi) k4).trans ((k3 .rsi (by decide)).trans r1)))))))),
      ((congrArg (fun b => b.get .rdx) k10).trans ((congrArg (fun b => b.get .rdx) k9).trans ((k8 .rdx (by decide)).trans ((k7 .rdx (by decide)).trans ((k6 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k5).trans ((congrArg (fun b => b.get .rdx) k4).trans ((k3 .rdx (by decide)).trans r2)))))))),
      ((congrArg (fun b => b.get .rcx) k10).trans ((congrArg (fun b => b.get .rcx) k9).trans ((k8 .rcx (by decide)).trans ((k7 .rcx (by decide)).trans ((k6 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k5).trans ((congrArg (fun b => b.get .rcx) k4).trans ((k3 .rcx (by decide)).trans r3)))))))),
      ((congrArg (fun b => b.get .r8) k10).trans ((congrArg (fun b => b.get .r8) k9).trans ((k8 .r8 (by decide)).trans ((k7 .r8 (by decide)).trans ((k6 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k5).trans ((congrArg (fun b => b.get .r8) k4).trans ((k3 .r8 (by decide)).trans r4)))))))),
      ((congrArg (fun b => b.get .rax) k10).trans ((congrArg (fun b => b.get .rax) k9).trans ((k8 .rax (by decide)).trans ((k7 .rax (by decide)).trans v6)))),
      ((congrArg (fun b => b.get .r10) k10).trans ((congrArg (fun b => b.get .r10) k9).trans ((k8 .r10 (by decide)).trans v7))),
      ((congrArg (fun b => b.get .r11) k10).trans ((congrArg (fun b => b.get .r11) k9).trans v8)),
      ((congrArg (fun b => b.get .rbx) k10).trans ((congrArg (fun b => b.get .rbx) k9).trans ((k8 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k6 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k5).trans ((congrArg (fun b => b.get .rbx) k4).trans ((k3 .rbx (by decide)).trans r9)))))))),
      ((congrArg (fun b => b.get .rbp) k10).trans ((congrArg (fun b => b.get .rbp) k9).trans ((k8 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k6 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k5).trans ((congrArg (fun b => b.get .rbp) k4).trans ((k3 .rbp (by decide)).trans r10)))))))),
      ((congrArg (fun b => b.get .r12) k10).trans ((congrArg (fun b => b.get .r12) k9).trans ((k8 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k6 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k5).trans ((congrArg (fun b => b.get .r12) k4).trans ((k3 .r12 (by decide)).trans r11)))))))),
      ((congrArg (fun b => b.get .r13) k10).trans ((congrArg (fun b => b.get .r13) k9).trans ((k8 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k6 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k5).trans ((congrArg (fun b => b.get .r13) k4).trans ((k3 .r13 (by decide)).trans r12)))))))),
      ((congrArg (fun b => b.get .r14) k10).trans ((congrArg (fun b => b.get .r14) k9).trans ((k8 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k6 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k5).trans ((congrArg (fun b => b.get .r14) k4).trans ((k3 .r14 (by decide)).trans r13)))))))),
      ((congrArg (fun b => b.get .r15) k10).trans ((congrArg (fun b => b.get .r15) k9).trans ((k8 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k6 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k5).trans ((congrArg (fun b => b.get .r15) k4).trans ((k3 .r15 (by decide)).trans r14)))))))),
      (congrArg Mem.read ((m10).trans ((m9).trans ((m8).trans ((m7).trans ((m6).trans ((m5).trans ((m4).trans m3)))))))).trans mem⟩,
      ((w3).join ((w4).join ((w5).join ((w6).join ((w7).join ((w8).join ((w9).join w10)))))))⟩
  · have hn := notZero (Nat.pos_of_ne_zero hz) (cur.loaded.stride ▸ SaturatingSub.u64At_lt m (a.table+h+8))
    obtain ⟨s10,E9⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
    have w9 := atom ha h9 (op:=i9) rfl (by change 86 ≤ 278;decide) E9 rfl rfl rfl .none rfl
    obtain ⟨T9,F9,k9⟩ := i9Write h9.atPc E9
    obtain ⟨h10,m9⟩ := h9.same T9
    obtain ⟨s11,E10⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
    have w10 := atom ha h10 (op:=i10) rfl (by change 88 ≤ 278;decide) E10 rfl rfl rfl .none rfl
    have flag10 : Cc.eval .e s10.flags = false := by rw [F9,testZero,v8,decide_eq_false hn]
    obtain ⟨T10,k10,_⟩ := jump10 ha h10.atPc h10.guard E10 false flag10
    obtain ⟨h11,m10⟩ := h10.same T10
    exact ⟨s11,⟨by rw [ite_eq_right hz];exact h11,
      ((congrArg (fun b => b.get .rdi) k10).trans ((congrArg (fun b => b.get .rdi) k9).trans ((k8 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans ((k6 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k5).trans ((congrArg (fun b => b.get .rdi) k4).trans ((k3 .rdi (by decide)).trans r0)))))))),
      ((congrArg (fun b => b.get .rsi) k10).trans ((congrArg (fun b => b.get .rsi) k9).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans ((k6 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k5).trans ((congrArg (fun b => b.get .rsi) k4).trans ((k3 .rsi (by decide)).trans r1)))))))),
      ((congrArg (fun b => b.get .rdx) k10).trans ((congrArg (fun b => b.get .rdx) k9).trans ((k8 .rdx (by decide)).trans ((k7 .rdx (by decide)).trans ((k6 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k5).trans ((congrArg (fun b => b.get .rdx) k4).trans ((k3 .rdx (by decide)).trans r2)))))))),
      ((congrArg (fun b => b.get .rcx) k10).trans ((congrArg (fun b => b.get .rcx) k9).trans ((k8 .rcx (by decide)).trans ((k7 .rcx (by decide)).trans ((k6 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k5).trans ((congrArg (fun b => b.get .rcx) k4).trans ((k3 .rcx (by decide)).trans r3)))))))),
      ((congrArg (fun b => b.get .r8) k10).trans ((congrArg (fun b => b.get .r8) k9).trans ((k8 .r8 (by decide)).trans ((k7 .r8 (by decide)).trans ((k6 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k5).trans ((congrArg (fun b => b.get .r8) k4).trans ((k3 .r8 (by decide)).trans r4)))))))),
      ((congrArg (fun b => b.get .rax) k10).trans ((congrArg (fun b => b.get .rax) k9).trans ((k8 .rax (by decide)).trans ((k7 .rax (by decide)).trans v6)))),
      ((congrArg (fun b => b.get .r10) k10).trans ((congrArg (fun b => b.get .r10) k9).trans ((k8 .r10 (by decide)).trans v7))),
      ((congrArg (fun b => b.get .r11) k10).trans ((congrArg (fun b => b.get .r11) k9).trans v8)),
      ((congrArg (fun b => b.get .rbx) k10).trans ((congrArg (fun b => b.get .rbx) k9).trans ((k8 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k6 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k5).trans ((congrArg (fun b => b.get .rbx) k4).trans ((k3 .rbx (by decide)).trans r9)))))))),
      ((congrArg (fun b => b.get .rbp) k10).trans ((congrArg (fun b => b.get .rbp) k9).trans ((k8 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k6 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k5).trans ((congrArg (fun b => b.get .rbp) k4).trans ((k3 .rbp (by decide)).trans r10)))))))),
      ((congrArg (fun b => b.get .r12) k10).trans ((congrArg (fun b => b.get .r12) k9).trans ((k8 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k6 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k5).trans ((congrArg (fun b => b.get .r12) k4).trans ((k3 .r12 (by decide)).trans r11)))))))),
      ((congrArg (fun b => b.get .r13) k10).trans ((congrArg (fun b => b.get .r13) k9).trans ((k8 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k6 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k5).trans ((congrArg (fun b => b.get .r13) k4).trans ((k3 .r13 (by decide)).trans r12)))))))),
      ((congrArg (fun b => b.get .r14) k10).trans ((congrArg (fun b => b.get .r14) k9).trans ((k8 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k6 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k5).trans ((congrArg (fun b => b.get .r14) k4).trans ((k3 .r14 (by decide)).trans r13)))))))),
      ((congrArg (fun b => b.get .r15) k10).trans ((congrArg (fun b => b.get .r15) k9).trans ((k8 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k6 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k5).trans ((congrArg (fun b => b.get .r15) k4).trans ((k3 .r15 (by decide)).trans r14)))))))),
      (congrArg Mem.read ((m10).trans ((m9).trans ((m8).trans ((m7).trans ((m6).trans ((m5).trans ((m4).trans m3)))))))).trans mem⟩,
      ((w3).join ((w4).join ((w5).join ((w6).join ((w7).join ((w8).join ((w9).join w10)))))))⟩

theorem blockSimple (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride ≠ 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (flat .x86_64) := by
  intro b s11 h pos z rs _stable cur nz hs
  obtain ⟨h11,r0,r1,r2,r3,r4,r5,r6,r7,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  rw [ite_eq_right nz] at h11
  obtain ⟨s12,E11⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have w11 := atom ha h11 (op:=i11) rfl (by change 91 ≤ 278;decide) E11 rfl rfl rfl .none rfl
  obtain ⟨T11,U11,k11⟩ := i11Write h11.atPc E11
  obtain ⟨h12,m11⟩ := h11.same T11
  have v11 : s12.regs.get .r9 = addr z.count := by rw [U11,r6] <;> rfl
  obtain ⟨s13,E12⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have w12 := atom ha h12 (op:=i12) rfl (by change 95 ≤ 278;decide) E12 rfl rfl rfl .none rfl
  obtain ⟨T12,U12,k12⟩ := i12Write h12.atPc E12
  obtain ⟨h13,m12⟩ := h12.same T12
  have v12 : s13.regs.get .r9 = addr z.used := by rw [U12,v11,((k11 .r11 (by decide)).trans r7),addrMul,Part.used,ite_eq_right nz] <;> rfl
  obtain ⟨s24,E13⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have w13 := atom ha h13 (op:=i13) rfl (by change 97 ≤ 278;decide) E13 rfl rfl rfl .none rfl
  obtain ⟨T13,k13⟩ := jump13 ha h13.atPc h13.guard E13
  obtain ⟨h24,m13⟩ := h13.same T13
  exact ⟨s24,⟨h24,
    ((congrArg (fun b => b.get .rdi) k13).trans ((k12 .rdi (by decide)).trans ((k11 .rdi (by decide)).trans r0))),
    ((congrArg (fun b => b.get .rsi) k13).trans ((k12 .rsi (by decide)).trans ((k11 .rsi (by decide)).trans r1))),
    ((congrArg (fun b => b.get .rdx) k13).trans ((k12 .rdx (by decide)).trans ((k11 .rdx (by decide)).trans r2))),
    ((congrArg (fun b => b.get .rcx) k13).trans ((k12 .rcx (by decide)).trans ((k11 .rcx (by decide)).trans r3))),
    ((congrArg (fun b => b.get .r8) k13).trans ((k12 .r8 (by decide)).trans ((k11 .r8 (by decide)).trans r4))),
    ((congrArg (fun b => b.get .r9) k13).trans v12),
    ((congrArg (fun b => b.get .rbx) k13).trans ((k12 .rbx (by decide)).trans ((k11 .rbx (by decide)).trans r9))),
    ((congrArg (fun b => b.get .rbp) k13).trans ((k12 .rbp (by decide)).trans ((k11 .rbp (by decide)).trans r10))),
    ((congrArg (fun b => b.get .r12) k13).trans ((k12 .r12 (by decide)).trans ((k11 .r12 (by decide)).trans r11))),
    ((congrArg (fun b => b.get .r13) k13).trans ((k12 .r13 (by decide)).trans ((k11 .r13 (by decide)).trans r12))),
    ((congrArg (fun b => b.get .r14) k13).trans ((k12 .r14 (by decide)).trans ((k11 .r14 (by decide)).trans r13))),
    ((congrArg (fun b => b.get .r15) k13).trans ((k12 .r15 (by decide)).trans ((k11 .r15 (by decide)).trans r14))),
    (congrArg Mem.read ((m13).trans ((m12).trans m11))).trans mem⟩,
    ((w11).join ((w12).join w13))⟩

theorem blockBeginscan (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs}, Stable m a b → Cursor m a.plan h (z::rs) → z.row.stride = 0 → (backend e m a).field b h pos z s →
    ∃ t, (backend e m a).scan b h pos z 0 z.sizes.length t ∧ (backend e m a).segment s t (nested a z .x86_64) := by
  intro b s14 h pos z rs _stable cur zero hs
  obtain ⟨h14,r0,r1,r2,r3,r4,r5,r6,r7,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  rw [ite_eq_left zero] at h14
  obtain ⟨s15,E14⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have G14 := cur.offsetWord he.layout
  have L14 : (s14.regs.get .rax) = addr (a.state+z.row.field) := by rw [r5]
  have A14 : accessOf i14 s14 = [⟨false,addr (a.state+z.row.field),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L14
  have w14 := atom ha h14 (op:=i14) rfl (by change 100 ≤ 278;decide) E14 rfl rfl rfl (.read (a.state+z.row.field)) A14
  obtain ⟨T14,U14,k14⟩ := i14Write h14.atPc E14
  obtain ⟨h15,m14⟩ := h14.same T14
  have v14 : s15.regs.get .rax = addr z.offset := by rw [U14,L14,h14.read ha he G14 cur.valid.offsetEq]
  obtain ⟨s16,E15⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
  have w15 := atom ha h15 (op:=i15) rfl (by change 103 ≤ 278;decide) E15 rfl rfl rfl .none rfl
  obtain ⟨T15,U15,k15⟩ := i15Write h15.atPc E15
  obtain ⟨h16,m15⟩ := h15.same T15
  have v15 : s16.regs.get .rax = addr (a.state+z.offset) := by rw [U15,v14,((k14 .rdi (by decide)).trans r0),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s17,E16⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have w16 := atom ha h16 (op:=i16) rfl (by change 106 ≤ 278;decide) E16 rfl rfl rfl .none rfl
  obtain ⟨T16,U16,k16⟩ := i16Write h16.atPc E16
  obtain ⟨h17,m16⟩ := h16.same T16
  have v16 : s17.regs.get .r9 = addr 0 := by rw [U16] <;> rfl
  exact ⟨s17,⟨h17,
    ((k16 .rdi (by decide)).trans ((k15 .rdi (by decide)).trans ((k14 .rdi (by decide)).trans r0))),
    ((k16 .rsi (by decide)).trans ((k15 .rsi (by decide)).trans ((k14 .rsi (by decide)).trans r1))),
    ((k16 .rdx (by decide)).trans ((k15 .rdx (by decide)).trans ((k14 .rdx (by decide)).trans r2))),
    ((k16 .rcx (by decide)).trans ((k15 .rcx (by decide)).trans ((k14 .rcx (by decide)).trans r3))),
    ((k16 .r8 (by decide)).trans ((k15 .r8 (by decide)).trans ((k14 .r8 (by decide)).trans r4))),
    ((k16 .rax (by decide)).trans v15),
    (((k16 .r10 (by decide)).trans ((k15 .r10 (by decide)).trans ((k14 .r10 (by decide)).trans r6)))).trans (by rw [(cur.valid.nested zero).1]),
    v16,
    ((k16 .rbx (by decide)).trans ((k15 .rbx (by decide)).trans ((k14 .rbx (by decide)).trans r9))),
    ((k16 .rbp (by decide)).trans ((k15 .rbp (by decide)).trans ((k14 .rbp (by decide)).trans r10))),
    ((k16 .r12 (by decide)).trans ((k15 .r12 (by decide)).trans ((k14 .r12 (by decide)).trans r11))),
    ((k16 .r13 (by decide)).trans ((k15 .r13 (by decide)).trans ((k14 .r13 (by decide)).trans r12))),
    ((k16 .r14 (by decide)).trans ((k15 .r14 (by decide)).trans ((k14 .r14 (by decide)).trans r13))),
    ((k16 .r15 (by decide)).trans ((k15 .r15 (by decide)).trans ((k14 .r15 (by decide)).trans r14))),
    (congrArg Mem.read ((m16).trans ((m15).trans m14))).trans mem⟩,
    ((w14).join ((w15).join w16))⟩

theorem blockMore (ha : admitted e m a) (he : Entry m a) :
    ∀ {b s h pos z rs i n ns}, Stable m a b → Cursor m a.plan h (z::rs) → Scan m a.plan z i (n::ns) →
    (backend e m a).scan b h pos z i (ns.length+1) s → ∃ t, (backend e m a).scan b h pos z (i+n) ns.length t ∧
      (backend e m a).segment s t (scanTest .x86_64 ++ scanStep a z i .x86_64) := by
  intro b s17 h pos z rs i n ns _stable cur scan hs
  obtain ⟨h17,r0,r1,r2,r3,r4,r5,r6,r8,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  have ne := notZero (Nat.succ_pos ns.length) (Nat.lt_of_le_of_lt scan.length cur.valid.countLt)
  obtain ⟨s18,E17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  have w17 := atom ha h17 (op:=i17) rfl (by change 109 ≤ 278;decide) E17 rfl rfl rfl .none rfl
  obtain ⟨T17,F17,k17⟩ := i17Write h17.atPc E17
  obtain ⟨h18,m17⟩ := h17.same T17
  obtain ⟨s19,E18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  have w18 := atom ha h18 (op:=i18) rfl (by change 111 ≤ 278;decide) E18 rfl rfl rfl .none rfl
  have flag18 : Cc.eval .e s18.flags = false := by rw [F17,testZero,r6,decide_eq_false ne]
  obtain ⟨T18,k18,_⟩ := jump18 ha h18.atPc h18.guard E18 false flag18
  obtain ⟨h19,m18⟩ := h18.same T18
  obtain ⟨s20,E19⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
  have G19 := scan.word he.layout cur.valid
  have L19 : (s19.regs.get .rax) = addr (a.state+z.offset+ i) := by rw [((congrArg (fun b => b.get .rax) k18).trans ((congrArg (fun b => b.get .rax) k17).trans r5))]
  have A19 : accessOf i19 s19 = [⟨false,addr (a.state+z.offset+ i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i19,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L19
  have w19 := atom ha h19 (op:=i19) rfl (by change 114 ≤ 278;decide) E19 rfl rfl rfl (.read (a.state+z.offset+ i)) A19
  obtain ⟨T19,U19,k19⟩ := i19Write h19.atPc E19
  obtain ⟨h20,m19⟩ := h19.same T19
  have v19 : s20.regs.get .r11 = addr n := by rw [U19,L19,h19.read ha he G19 scan.read]
  obtain ⟨s21,E20⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  have w20 := atom ha h20 (op:=i20) rfl (by change 117 ≤ 278;decide) E20 rfl rfl rfl .none rfl
  obtain ⟨T20,U20,k20⟩ := i20Write h20.atPc E20
  obtain ⟨h21,m20⟩ := h20.same T20
  have v20 : s21.regs.get .r9 = addr (i+n) := by rw [U20,((k19 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k18).trans ((congrArg (fun b => b.get .r9) k17).trans r8))),v19,addrPlus] <;> rfl
  obtain ⟨s22,E21⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have w21 := atom ha h21 (op:=i21) rfl (by change 120 ≤ 278;decide) E21 rfl rfl rfl .none rfl
  obtain ⟨T21,U21,k21⟩ := i21Write h21.atPc E21
  obtain ⟨h22,m21⟩ := h21.same T21
  have v21 : s22.regs.get .rax = addr (a.state+z.offset+(i+n)) := by rw [U21,((k20 .rax (by decide)).trans ((k19 .rax (by decide)).trans ((congrArg (fun b => b.get .rax) k18).trans ((congrArg (fun b => b.get .rax) k17).trans r5)))),((k20 .r11 (by decide)).trans v19),addrPlus,Nat.add_assoc (a.state+z.offset)] <;> rfl
  obtain ⟨s23,E22⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have w22 := atom ha h22 (op:=i22) rfl (by change 124 ≤ 278;decide) E22 rfl rfl rfl .none rfl
  obtain ⟨T22,U22,k22⟩ := i22Write h22.atPc E22
  obtain ⟨h23,m22⟩ := h22.same T22
  have v22 : s23.regs.get .r10 = addr ns.length := by rw [U22,((k21 .r10 (by decide)).trans ((k20 .r10 (by decide)).trans ((k19 .r10 (by decide)).trans ((congrArg (fun b => b.get .r10) k18).trans ((congrArg (fun b => b.get .r10) k17).trans r6))))),show (1 : Val) = addr 1 from rfl,addrMinus (by omega),Nat.add_sub_cancel] <;> rfl
  obtain ⟨s17,E23⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have w23 := atom ha h23 (op:=i23) rfl (by change 126 ≤ 278;decide) E23 rfl rfl rfl .none rfl
  obtain ⟨T23,k23⟩ := jump23 ha h23.atPc h23.guard E23
  obtain ⟨h17,m23⟩ := h23.same T23
  exact ⟨s17,⟨h17,
    ((congrArg (fun b => b.get .rdi) k23).trans ((k22 .rdi (by decide)).trans ((k21 .rdi (by decide)).trans ((k20 .rdi (by decide)).trans ((k19 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k18).trans ((congrArg (fun b => b.get .rdi) k17).trans r0))))))),
    ((congrArg (fun b => b.get .rsi) k23).trans ((k22 .rsi (by decide)).trans ((k21 .rsi (by decide)).trans ((k20 .rsi (by decide)).trans ((k19 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k18).trans ((congrArg (fun b => b.get .rsi) k17).trans r1))))))),
    ((congrArg (fun b => b.get .rdx) k23).trans ((k22 .rdx (by decide)).trans ((k21 .rdx (by decide)).trans ((k20 .rdx (by decide)).trans ((k19 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k18).trans ((congrArg (fun b => b.get .rdx) k17).trans r2))))))),
    ((congrArg (fun b => b.get .rcx) k23).trans ((k22 .rcx (by decide)).trans ((k21 .rcx (by decide)).trans ((k20 .rcx (by decide)).trans ((k19 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k18).trans ((congrArg (fun b => b.get .rcx) k17).trans r3))))))),
    ((congrArg (fun b => b.get .r8) k23).trans ((k22 .r8 (by decide)).trans ((k21 .r8 (by decide)).trans ((k20 .r8 (by decide)).trans ((k19 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k18).trans ((congrArg (fun b => b.get .r8) k17).trans r4))))))),
    ((congrArg (fun b => b.get .rax) k23).trans ((k22 .rax (by decide)).trans v21)),
    ((congrArg (fun b => b.get .r10) k23).trans v22),
    ((congrArg (fun b => b.get .r9) k23).trans ((k22 .r9 (by decide)).trans ((k21 .r9 (by decide)).trans v20))),
    ((congrArg (fun b => b.get .rbx) k23).trans ((k22 .rbx (by decide)).trans ((k21 .rbx (by decide)).trans ((k20 .rbx (by decide)).trans ((k19 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k18).trans ((congrArg (fun b => b.get .rbx) k17).trans r9))))))),
    ((congrArg (fun b => b.get .rbp) k23).trans ((k22 .rbp (by decide)).trans ((k21 .rbp (by decide)).trans ((k20 .rbp (by decide)).trans ((k19 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k18).trans ((congrArg (fun b => b.get .rbp) k17).trans r10))))))),
    ((congrArg (fun b => b.get .r12) k23).trans ((k22 .r12 (by decide)).trans ((k21 .r12 (by decide)).trans ((k20 .r12 (by decide)).trans ((k19 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k18).trans ((congrArg (fun b => b.get .r12) k17).trans r11))))))),
    ((congrArg (fun b => b.get .r13) k23).trans ((k22 .r13 (by decide)).trans ((k21 .r13 (by decide)).trans ((k20 .r13 (by decide)).trans ((k19 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k18).trans ((congrArg (fun b => b.get .r13) k17).trans r12))))))),
    ((congrArg (fun b => b.get .r14) k23).trans ((k22 .r14 (by decide)).trans ((k21 .r14 (by decide)).trans ((k20 .r14 (by decide)).trans ((k19 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k18).trans ((congrArg (fun b => b.get .r14) k17).trans r13))))))),
    ((congrArg (fun b => b.get .r15) k23).trans ((k22 .r15 (by decide)).trans ((k21 .r15 (by decide)).trans ((k20 .r15 (by decide)).trans ((k19 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k18).trans ((congrArg (fun b => b.get .r15) k17).trans r14))))))),
    (congrArg Mem.read ((m23).trans ((m22).trans ((m21).trans ((m20).trans ((m19).trans ((m18).trans m17))))))).trans mem⟩,
    ((w17).join ((w18).join ((w19).join ((w20).join ((w21).join ((w22).join w23))))))⟩

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {b s h pos} {z : Part} {i}, Stable m a b → i = z.used → (backend e m a).scan b h pos z i 0 s →
    ∃ t, (backend e m a).amount b h pos z t ∧ (backend e m a).segment s t (scanTest .x86_64) := by
  intro b s17 h pos z i _stable hi hs
  obtain ⟨h17,r0,r1,r2,r3,r4,r5,r6,r8,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s18,E17⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  have w17 := atom ha h17 (op:=i17) rfl (by change 109 ≤ 278;decide) E17 rfl rfl rfl .none rfl
  obtain ⟨T17,F17,k17⟩ := i17Write h17.atPc E17
  obtain ⟨h18,m17⟩ := h17.same T17
  obtain ⟨s24,E18⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
  have w18 := atom ha h18 (op:=i18) rfl (by change 111 ≤ 278;decide) E18 rfl rfl rfl .none rfl
  have flag18 : Cc.eval .e s18.flags = true := by rw [F17,testZero,r6,decide_eq_true (show addr 0 = 0 from rfl)]
  obtain ⟨T18,k18,_⟩ := jump18 ha h18.atPc h18.guard E18 true flag18
  obtain ⟨h24,m18⟩ := h18.same T18
  exact ⟨s24,⟨h24,
    ((congrArg (fun b => b.get .rdi) k18).trans ((congrArg (fun b => b.get .rdi) k17).trans r0)),
    ((congrArg (fun b => b.get .rsi) k18).trans ((congrArg (fun b => b.get .rsi) k17).trans r1)),
    ((congrArg (fun b => b.get .rdx) k18).trans ((congrArg (fun b => b.get .rdx) k17).trans r2)),
    ((congrArg (fun b => b.get .rcx) k18).trans ((congrArg (fun b => b.get .rcx) k17).trans r3)),
    ((congrArg (fun b => b.get .r8) k18).trans ((congrArg (fun b => b.get .r8) k17).trans r4)),
    (((congrArg (fun b => b.get .r9) k18).trans ((congrArg (fun b => b.get .r9) k17).trans r8))).trans (congrArg addr hi),
    ((congrArg (fun b => b.get .rbx) k18).trans ((congrArg (fun b => b.get .rbx) k17).trans r9)),
    ((congrArg (fun b => b.get .rbp) k18).trans ((congrArg (fun b => b.get .rbp) k17).trans r10)),
    ((congrArg (fun b => b.get .r12) k18).trans ((congrArg (fun b => b.get .r12) k17).trans r11)),
    ((congrArg (fun b => b.get .r13) k18).trans ((congrArg (fun b => b.get .r13) k17).trans r12)),
    ((congrArg (fun b => b.get .r14) k18).trans ((congrArg (fun b => b.get .r14) k17).trans r13)),
    ((congrArg (fun b => b.get .r15) k18).trans ((congrArg (fun b => b.get .r15) k17).trans r14)),
    (congrArg Mem.read ((m18).trans m17)).trans mem⟩,
    ((w17).join w18)⟩

end Lantern.X86_64.BeaconStateCopy
