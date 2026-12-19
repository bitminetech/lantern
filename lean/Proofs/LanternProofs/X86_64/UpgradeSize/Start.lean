import LanternProofs.X86_64.UpgradeSize.Support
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
  row h pos s :=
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
  choose h pos s :=
    Ready e a 133 s ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rdi = addr a.state ∧
    s.regs.get .rcx = addr (a.table+h) ∧
    s.regs.get .rax = addr a.field ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  publishAt pos s :=
    Ready e a 247 s ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  scan pos i n s :=
    Ready e a (if a.other = 0 then 217 else 168) s ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rsi = addr (a.item i) ∧
    s.regs.get .r10 = addr n ∧
    (a.other ≠ 0 → s.regs.get .rdi = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.regs.get .r11 = addr a.threshold) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  advanceAt pos i n s :=
    Ready e a (if a.other = 0 then 234 else 200) s ∧
    s.regs.get .rdx = addr a.size ∧
    s.regs.get .r8 = addr pos ∧
    s.regs.get .rsi = addr (a.item i) ∧
    s.regs.get .r10 = addr n ∧
    (a.other ≠ 0 → s.regs.get .rdi = addr (a.pay i)) ∧
    (a.other ≠ 0 → s.regs.get .r11 = addr a.threshold) ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  amount h pos z s :=
    Ready e a 40 s ∧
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
    s.mem.read = m
  check h pos z s :=
    Ready e a 63 s ∧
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
    s.mem.read = m
  plus h pos z s :=
    Ready e a 80 s ∧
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
    s.mem.read = m
  round h pos z s :=
    Ready e a 101 s ∧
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
    s.mem.read = m
  turnAt h pos s :=
    Ready e a 118 s ∧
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
  failed s :=
    Ready e a 253 s ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15 ∧
    s.mem.read = m
  done n s :=
    Ready e a (if n = 0 then 252 else 258) s ∧
    s.regs.get .rax = addr n ∧
    s.regs.get .rbx = e.cpu.regs.get .rbx ∧
    s.regs.get .rbp = e.cpu.regs.get .rbp ∧
    s.regs.get .r12 = e.cpu.regs.get .r12 ∧
    s.regs.get .r13 = e.cpu.regs.get .r13 ∧
    s.regs.get .r14 = e.cpu.regs.get .r14 ∧
    s.regs.get .r15 = e.cpu.regs.get .r15

theorem blockInit (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).start s → ∃ t, (backend e m a).row 8 a.fixed t ∧ (backend e m a).segment s t (opening a .x86_64) := by
  intro s0 hs
  obtain ⟨h0,r0,r1,r2,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s1,E0⟩ : ∃ t, t = step (i0 (displacement e a)) s0 := ⟨_,rfl⟩
  have w0 := atom ha h0 (op:=i0 (displacement e a)) rfl (by change 7 ≤ 259;decide) E0 rfl rfl rfl .none rfl
  obtain ⟨T0,U0,k0⟩ := addressWrite _ h0.atPc E0
  obtain ⟨h1,m0⟩ := h0.same T0
  have v0 : s1.regs.get .rcx = addr a.table := by
    rw [U0,h0.atPc.pc,show addr 0 = 0#64 from rfl,BitVec.add_zero,displacement];bv_omega
  obtain ⟨s2,E1⟩ : ∃ t, t = step i1 s1 := ⟨_,rfl⟩
  have G1 := he.fixedWord
  have L1 : (s1.regs.get .rcx) = addr a.table := by rw [v0]
  have A1 : accessOf i1 s1 = [⟨false,addr a.table,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i1,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L1
  have w1 := atom ha h1 (op:=i1) rfl (by change 10 ≤ 259;decide) E1 rfl rfl rfl (.read a.table) A1
  obtain ⟨T1,U1,k1⟩ := i1Write h1.atPc E1
  obtain ⟨h2,m1⟩ := h1.same T1
  have v1 : s2.regs.get .r8 = addr a.fixed := by rw [U1,L1,h1.read ha he G1 he.fixedEq]
  obtain ⟨s3,E2⟩ : ∃ t, t = step i2 s2 := ⟨_,rfl⟩
  have w2 := atom ha h2 (op:=i2) rfl (by change 14 ≤ 259;decide) E2 rfl rfl rfl .none rfl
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
    ∀ {s h pos z rs}, Cursor m a h (z::rs) → (backend e m a).row h pos s →
    ∃ t, (backend e m a).amount h pos z t ∧ (backend e m a).segment s t (Lantern.Reference.UpgradeSize.fetch a h .x86_64 ++ fields a h z .x86_64) := by
  intro s3 h pos z rs cur hs
  obtain ⟨h3,r0,r1,r2,r3,r4,r9,r10,r11,r12,r13,r14,mem⟩ := hs
  obtain ⟨s4,E3⟩ : ∃ t, t = step i3 s3 := ⟨_,rfl⟩
  have G3 := cur.firstWord he
  have L3 : (s3.regs.get .rcx) = addr (a.table+h) := by rw [r3]
  have A3 : accessOf i3 s3 = [⟨false,addr (a.table+h),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i3,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L3
  have w3 := atom ha h3 (op:=i3) rfl (by change 17 ≤ 259;decide) E3 rfl rfl rfl (.read (a.table+h)) A3
  obtain ⟨T3,U3,k3⟩ := i3Write h3.atPc E3
  obtain ⟨h4,m3⟩ := h3.same T3
  have v3 : s4.regs.get .rax = addr z.row.field := by rw [U3,L3,h3.read ha he G3 cur.loaded.field]
  have ne := notZero (Nat.pos_of_ne_zero cur.valid.nonzero) (cur.loaded.field ▸ SaturatingSub.u64At_lt m (a.table+h))
  obtain ⟨s5,E4⟩ : ∃ t, t = step i4 s4 := ⟨_,rfl⟩
  have w4 := atom ha h4 (op:=i4) rfl (by change 20 ≤ 259;decide) E4 rfl rfl rfl .none rfl
  obtain ⟨T4,F4,k4⟩ := i4Write h4.atPc E4
  obtain ⟨h5,m4⟩ := h4.same T4
  obtain ⟨s6,E5⟩ : ∃ t, t = step i5 s5 := ⟨_,rfl⟩
  have w5 := atom ha h5 (op:=i5) rfl (by change 22 ≤ 259;decide) E5 rfl rfl rfl .none rfl
  have flag5 : Cc.eval .e s5.flags = false := by rw [F4,testZero,v3,decide_eq_false ne]
  obtain ⟨T5,k5,_⟩ := jump5 ha h5.atPc h5.guard E5 false flag5
  obtain ⟨h6,m5⟩ := h5.same T5
  obtain ⟨s7,E6⟩ : ∃ t, t = step i6 s6 := ⟨_,rfl⟩
  have w6 := atom ha h6 (op:=i6) rfl (by change 25 ≤ 259;decide) E6 rfl rfl rfl .none rfl
  obtain ⟨T6,U6,k6⟩ := i6Write h6.atPc E6
  obtain ⟨h7,m6⟩ := h6.same T6
  have v6 : s7.regs.get .rax = addr (a.state+z.row.field) := by rw [U6,((congrArg (fun b => b.get .rax) k5).trans ((congrArg (fun b => b.get .rax) k4).trans v3)),((congrArg (fun b => b.get .rdi) k5).trans ((congrArg (fun b => b.get .rdi) k4).trans ((k3 .rdi (by decide)).trans r0))),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s8,E7⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have G7 := cur.countWord he
  have L7 : (s7.regs.get .rax + 8) = addr (a.state+z.row.field+8) := by rw [v6]; exact addrPlus (a.state+z.row.field) 8
  have A7 : accessOf i7 s7 = [⟨false,addr (a.state+z.row.field+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i7,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L7
  have w7 := atom ha h7 (op:=i7) rfl (by change 29 ≤ 259;decide) E7 rfl rfl rfl (.read (a.state+z.row.field+8)) A7
  obtain ⟨T7,U7,k7⟩ := i7Write h7.atPc E7
  obtain ⟨h8,m7⟩ := h7.same T7
  have v7 : s8.regs.get .r10 = addr z.count := by rw [U7,L7,h7.read ha he G7 cur.valid.countEq]
  obtain ⟨s9,E8⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have G8 := cur.tableWord (i:=8) he (by decide) (by decide)
  have L8 : (s8.regs.get .rcx + 8) = addr (a.table+h+8) := by rw [((k7 .rcx (by decide)).trans ((k6 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k5).trans ((congrArg (fun b => b.get .rcx) k4).trans ((k3 .rcx (by decide)).trans r3)))))]; exact addrPlus (a.table+h) 8
  have A8 : accessOf i8 s8 = [⟨false,addr (a.table+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i8,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L8
  have w8 := atom ha h8 (op:=i8) rfl (by change 33 ≤ 259;decide) E8 rfl rfl rfl (.read (a.table+h+8)) A8
  obtain ⟨T8,U8,k8⟩ := i8Write h8.atPc E8
  obtain ⟨h9,m8⟩ := h8.same T8
  have v8 : s9.regs.get .r11 = addr z.row.stride := by rw [U8,L8,h8.read ha he G8 cur.loaded.stride]
  obtain ⟨s12,E11⟩ : ∃ t, t = step i11 s9 := ⟨_,rfl⟩
  have w11 := atom ha h9 (op:=i11) rfl (by change 36 ≤ 259;decide) E11 rfl rfl rfl .none rfl
  obtain ⟨T11,U11,k11⟩ := i11Write h9.atPc E11
  obtain ⟨h12,m11⟩ := h9.same T11
  have v11 : s12.regs.get .r9 = addr z.count := by rw [U11,((k8 .r10 (by decide)).trans v7)] <;> rfl
  obtain ⟨s13,E12⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have w12 := atom ha h12 (op:=i12) rfl (by change 40 ≤ 259;decide) E12 rfl rfl rfl .none rfl
  obtain ⟨T12,U12,k12⟩ := i12Write h12.atPc E12
  obtain ⟨h13,m12⟩ := h12.same T12
  have v12 : s13.regs.get .r9 = addr z.used := by rw [U12,v11,((k11 .r11 (by decide)).trans v8),addrMul,Part.used] <;> rfl
  exact ⟨s13,⟨h13,
    ((k12 .rdi (by decide)).trans ((k11 .rdi (by decide)).trans ((k8 .rdi (by decide)).trans ((k7 .rdi (by decide)).trans ((k6 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k5).trans ((congrArg (fun b => b.get .rdi) k4).trans ((k3 .rdi (by decide)).trans r0)))))))),
    ((k12 .rsi (by decide)).trans ((k11 .rsi (by decide)).trans ((k8 .rsi (by decide)).trans ((k7 .rsi (by decide)).trans ((k6 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k5).trans ((congrArg (fun b => b.get .rsi) k4).trans ((k3 .rsi (by decide)).trans r1)))))))),
    ((k12 .rdx (by decide)).trans ((k11 .rdx (by decide)).trans ((k8 .rdx (by decide)).trans ((k7 .rdx (by decide)).trans ((k6 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k5).trans ((congrArg (fun b => b.get .rdx) k4).trans ((k3 .rdx (by decide)).trans r2)))))))),
    ((k12 .rcx (by decide)).trans ((k11 .rcx (by decide)).trans ((k8 .rcx (by decide)).trans ((k7 .rcx (by decide)).trans ((k6 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k5).trans ((congrArg (fun b => b.get .rcx) k4).trans ((k3 .rcx (by decide)).trans r3)))))))),
    ((k12 .r8 (by decide)).trans ((k11 .r8 (by decide)).trans ((k8 .r8 (by decide)).trans ((k7 .r8 (by decide)).trans ((k6 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k5).trans ((congrArg (fun b => b.get .r8) k4).trans ((k3 .r8 (by decide)).trans r4)))))))),
    v12,
    ((k12 .rbx (by decide)).trans ((k11 .rbx (by decide)).trans ((k8 .rbx (by decide)).trans ((k7 .rbx (by decide)).trans ((k6 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k5).trans ((congrArg (fun b => b.get .rbx) k4).trans ((k3 .rbx (by decide)).trans r9)))))))),
    ((k12 .rbp (by decide)).trans ((k11 .rbp (by decide)).trans ((k8 .rbp (by decide)).trans ((k7 .rbp (by decide)).trans ((k6 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k5).trans ((congrArg (fun b => b.get .rbp) k4).trans ((k3 .rbp (by decide)).trans r10)))))))),
    ((k12 .r12 (by decide)).trans ((k11 .r12 (by decide)).trans ((k8 .r12 (by decide)).trans ((k7 .r12 (by decide)).trans ((k6 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k5).trans ((congrArg (fun b => b.get .r12) k4).trans ((k3 .r12 (by decide)).trans r11)))))))),
    ((k12 .r13 (by decide)).trans ((k11 .r13 (by decide)).trans ((k8 .r13 (by decide)).trans ((k7 .r13 (by decide)).trans ((k6 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k5).trans ((congrArg (fun b => b.get .r13) k4).trans ((k3 .r13 (by decide)).trans r12)))))))),
    ((k12 .r14 (by decide)).trans ((k11 .r14 (by decide)).trans ((k8 .r14 (by decide)).trans ((k7 .r14 (by decide)).trans ((k6 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k5).trans ((congrArg (fun b => b.get .r14) k4).trans ((k3 .r14 (by decide)).trans r13)))))))),
    ((k12 .r15 (by decide)).trans ((k11 .r15 (by decide)).trans ((k8 .r15 (by decide)).trans ((k7 .r15 (by decide)).trans ((k6 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k5).trans ((congrArg (fun b => b.get .r15) k4).trans ((k3 .r15 (by decide)).trans r14)))))))),
    (congrArg Mem.read (m12.trans (m11.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans m3)))))))).trans mem⟩,w3.join (w4.join (w5.join (w6.join (w7.join (w8.join (w11.join w12))))))⟩

end Lantern.X86_64.UpgradeSize
