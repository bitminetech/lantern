import LanternProofs.X86_64.SrLayout.Prepare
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

variable {z : Row} {rs : List Row} {h pos n x y : Nat}

theorem blockLast (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).total h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (levelSum .x86_64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s32 := s
  obtain ⟨h32,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨s33,E32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have w32 := atom ha h32 (op:=i32) rfl (by change 105 ≤ 261;decide) E32 rfl rfl rfl .none rfl
  obtain ⟨T32,U32,k32⟩ := i32Write h32.atPc E32
  obtain ⟨h33,m32⟩ := h32.same T32
  have v32 : s33.regs.get .rdx = addr (x+n) := by rw [U32,r10,r9,addrPlus] <;> rfl
  obtain ⟨s34,E33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have w33 := atom ha h33 (op:=i33) rfl (by change 109 ≤ 261;decide) E33 rfl rfl rfl .none rfl
  obtain ⟨T33,U33,k33⟩ := i33Write h33.atPc E33
  obtain ⟨h34,m33⟩ := h33.same T33
  have v33 : s34.regs.get .rax = addr (n+63) := by rw [U33,((k32 .rcx (by decide)).trans r9),show (63 : Val) = addr 63 from rfl,addrPlus] <;> rfl
  obtain ⟨s35,E34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have w34 := atom ha h34 (op:=i34) rfl (by change 113 ≤ 261;decide) E34 rfl rfl rfl .none rfl
  obtain ⟨T34,U34,k34⟩ := i34Write h34.atPc E34
  obtain ⟨h35,m34⟩ := h34.same T34
  have v34 : s35.regs.get .rax = addr ((n+63)/64) := by rw [U34,v33,rightShift _ _ (by omega)] <;> rfl
  obtain ⟨s36,E35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have w35 := atom ha h35 (op:=i35) rfl (by change 116 ≤ 261;decide) E35 rfl rfl rfl .none rfl
  obtain ⟨T35,U35,k35⟩ := i35Write h35.atPc E35
  obtain ⟨h36,m35⟩ := h35.same T35
  have v35 : s36.regs.get .r8 = addr (y+(n+63)/64) := by rw [U35,((k34 .r8 (by decide)).trans ((k33 .r8 (by decide)).trans ((k32 .r8 (by decide)).trans r11))),v34,addrPlus] <;> rfl
  obtain ⟨s37,E36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have w36 := atom ha h36 (op:=i36) rfl (by change 120 ≤ 261;decide) E36 rfl rfl rfl .none rfl
  obtain ⟨T36,F36,k36⟩ := i36Write h36.atPc E36
  obtain ⟨h37,m36⟩ := h36.same T36
  obtain ⟨s41,E37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have w37 := atom ha h37 (op:=i37) rfl (by change 122 ≤ 261;decide) E37 rfl rfl rfl .none rfl
  have flag37 : Cc.eval .be s37.flags = true := by rw [F36,atMost,((k35 .rcx (by decide)).trans ((k34 .rcx (by decide)).trans ((k33 .rcx (by decide)).trans ((k32 .rcx (by decide)).trans r9)))),addrNat (by omega),show (1 : Val).toNat = 1 from rfl,decide_eq_true hn]
  obtain ⟨T37,k37,_⟩ := jump37 ha h37.atPc h37.guard E37 true flag37
  obtain ⟨h41,m37⟩ := h37.same T37
  exact ⟨s41,⟨h41,
    ((congrArg (fun b => b.get .rbx) k37).trans ((congrArg (fun b => b.get .rbx) k36).trans ((k35 .rbx (by decide)).trans ((k34 .rbx (by decide)).trans ((k33 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans r0)))))),
    ((congrArg (fun b => b.get .r12) k37).trans ((congrArg (fun b => b.get .r12) k36).trans ((k35 .r12 (by decide)).trans ((k34 .r12 (by decide)).trans ((k33 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans r1)))))),
    ((congrArg (fun b => b.get .r15) k37).trans ((congrArg (fun b => b.get .r15) k36).trans ((k35 .r15 (by decide)).trans ((k34 .r15 (by decide)).trans ((k33 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans r2)))))),
    ((congrArg (fun b => b.get .rbp) k37).trans ((congrArg (fun b => b.get .rbp) k36).trans ((k35 .rbp (by decide)).trans ((k34 .rbp (by decide)).trans ((k33 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans r3)))))),
    ((congrArg (fun b => b.get .r13) k37).trans ((congrArg (fun b => b.get .r13) k36).trans ((k35 .r13 (by decide)).trans ((k34 .r13 (by decide)).trans ((k33 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans r4)))))),
    ((congrArg (fun b => b.get .r14) k37).trans ((congrArg (fun b => b.get .r14) k36).trans ((k35 .r14 (by decide)).trans ((k34 .r14 (by decide)).trans ((k33 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans r5)))))),
    ((congrArg (fun b => b.get .r9) k37).trans ((congrArg (fun b => b.get .r9) k36).trans ((k35 .r9 (by decide)).trans ((k34 .r9 (by decide)).trans ((k33 .r9 (by decide)).trans ((k32 .r9 (by decide)).trans r6)))))),
    ((congrArg (fun b => b.get .rdi) k37).trans ((congrArg (fun b => b.get .rdi) k36).trans ((k35 .rdi (by decide)).trans ((k34 .rdi (by decide)).trans ((k33 .rdi (by decide)).trans ((k32 .rdi (by decide)).trans r7)))))),
    ((congrArg (fun b => b.get .rsi) k37).trans ((congrArg (fun b => b.get .rsi) k36).trans ((k35 .rsi (by decide)).trans ((k34 .rsi (by decide)).trans ((k33 .rsi (by decide)).trans ((k32 .rsi (by decide)).trans r8)))))),
    (((congrArg (fun b => b.get .rdx) k37).trans ((congrArg (fun b => b.get .rdx) k36).trans ((k35 .rdx (by decide)).trans ((k34 .rdx (by decide)).trans ((k33 .rdx (by decide)).trans v32)))))).trans (congrArg addr (acc.last hn).1),
    (((congrArg (fun b => b.get .r8) k37).trans ((congrArg (fun b => b.get .r8) k36).trans v35))).trans (congrArg addr (acc.last hn).2)⟩,
    congrArg Mem.read ((m37).trans ((m36).trans ((m35).trans ((m34).trans ((m33).trans m32))))),
    ((w32).join ((w33).join ((w34).join ((w35).join ((w36).join w37)))))⟩

theorem blockMore (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs n x y}, Cursor m a h pos (z::rs) →
    Acc (z.cap a.count) n x y → ¬n ≤ 1 → (backend e m a).level h pos z n x y s →
    ∃ t, (backend e m a).level h pos z ((n+1)/2) (x+n) (y+(n+63)/64) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧
      (backend e m a).segment s t (levelSum .x86_64 ++ halve .x86_64) := by
  intro s h pos z rs n x y cur acc hn hs
  let s32 := s
  obtain ⟨h32,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := hs
  have bound := Nat.le_trans acc.small (cur.good.cap a.count)
  obtain ⟨s33,E32⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have w32 := atom ha h32 (op:=i32) rfl (by change 105 ≤ 261;decide) E32 rfl rfl rfl .none rfl
  obtain ⟨T32,U32,k32⟩ := i32Write h32.atPc E32
  obtain ⟨h33,m32⟩ := h32.same T32
  have v32 : s33.regs.get .rdx = addr (x+n) := by rw [U32,r10,r9,addrPlus] <;> rfl
  obtain ⟨s34,E33⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have w33 := atom ha h33 (op:=i33) rfl (by change 109 ≤ 261;decide) E33 rfl rfl rfl .none rfl
  obtain ⟨T33,U33,k33⟩ := i33Write h33.atPc E33
  obtain ⟨h34,m33⟩ := h33.same T33
  have v33 : s34.regs.get .rax = addr (n+63) := by rw [U33,((k32 .rcx (by decide)).trans r9),show (63 : Val) = addr 63 from rfl,addrPlus] <;> rfl
  obtain ⟨s35,E34⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have w34 := atom ha h34 (op:=i34) rfl (by change 113 ≤ 261;decide) E34 rfl rfl rfl .none rfl
  obtain ⟨T34,U34,k34⟩ := i34Write h34.atPc E34
  obtain ⟨h35,m34⟩ := h34.same T34
  have v34 : s35.regs.get .rax = addr ((n+63)/64) := by rw [U34,v33,rightShift _ _ (by omega)] <;> rfl
  obtain ⟨s36,E35⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have w35 := atom ha h35 (op:=i35) rfl (by change 116 ≤ 261;decide) E35 rfl rfl rfl .none rfl
  obtain ⟨T35,U35,k35⟩ := i35Write h35.atPc E35
  obtain ⟨h36,m35⟩ := h35.same T35
  have v35 : s36.regs.get .r8 = addr (y+(n+63)/64) := by rw [U35,((k34 .r8 (by decide)).trans ((k33 .r8 (by decide)).trans ((k32 .r8 (by decide)).trans r11))),v34,addrPlus] <;> rfl
  obtain ⟨s37,E36⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have w36 := atom ha h36 (op:=i36) rfl (by change 120 ≤ 261;decide) E36 rfl rfl rfl .none rfl
  obtain ⟨T36,F36,k36⟩ := i36Write h36.atPc E36
  obtain ⟨h37,m36⟩ := h36.same T36
  obtain ⟨s38,E37⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have w37 := atom ha h37 (op:=i37) rfl (by change 122 ≤ 261;decide) E37 rfl rfl rfl .none rfl
  have flag37 : Cc.eval .be s37.flags = false := by rw [F36,atMost,((k35 .rcx (by decide)).trans ((k34 .rcx (by decide)).trans ((k33 .rcx (by decide)).trans ((k32 .rcx (by decide)).trans r9)))),addrNat (by omega),show (1 : Val).toNat = 1 from rfl,decide_eq_false hn]
  obtain ⟨T37,k37,_⟩ := jump37 ha h37.atPc h37.guard E37 false flag37
  obtain ⟨h38,m37⟩ := h37.same T37
  obtain ⟨s39,E38⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have w38 := atom ha h38 (op:=i38) rfl (by change 126 ≤ 261;decide) E38 rfl rfl rfl .none rfl
  obtain ⟨T38,U38,k38⟩ := i38Write h38.atPc E38
  obtain ⟨h39,m38⟩ := h38.same T38
  have v38 : s39.regs.get .rcx = addr (n+1) := by rw [U38,((congrArg (fun b => b.get .rcx) k37).trans ((congrArg (fun b => b.get .rcx) k36).trans ((k35 .rcx (by decide)).trans ((k34 .rcx (by decide)).trans ((k33 .rcx (by decide)).trans ((k32 .rcx (by decide)).trans r9)))))),show (1 : Val) = addr 1 from rfl,addrPlus] <;> rfl
  obtain ⟨s40,E39⟩ : ∃ t, t = step i39 s39 := ⟨_,rfl⟩
  have w39 := atom ha h39 (op:=i39) rfl (by change 129 ≤ 261;decide) E39 rfl rfl rfl .none rfl
  obtain ⟨T39,U39,k39⟩ := i39Write h39.atPc E39
  obtain ⟨h40,m39⟩ := h39.same T39
  have v39 : s40.regs.get .rcx = addr ((n+1)/2) := by rw [U39,v38,rightShift _ _ (by omega)] <;> rfl
  obtain ⟨s32,E40⟩ : ∃ t, t = step i40 s40 := ⟨_,rfl⟩
  have w40 := atom ha h40 (op:=i40) rfl (by change 131 ≤ 261;decide) E40 rfl rfl rfl .none rfl
  obtain ⟨T40,k40⟩ := jump40 ha h40.atPc h40.guard E40
  obtain ⟨h32,m40⟩ := h40.same T40
  exact ⟨s32,⟨h32,
    ((congrArg (fun b => b.get .rbx) k40).trans ((k39 .rbx (by decide)).trans ((k38 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k37).trans ((congrArg (fun b => b.get .rbx) k36).trans ((k35 .rbx (by decide)).trans ((k34 .rbx (by decide)).trans ((k33 .rbx (by decide)).trans ((k32 .rbx (by decide)).trans r0))))))))),
    ((congrArg (fun b => b.get .r12) k40).trans ((k39 .r12 (by decide)).trans ((k38 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k37).trans ((congrArg (fun b => b.get .r12) k36).trans ((k35 .r12 (by decide)).trans ((k34 .r12 (by decide)).trans ((k33 .r12 (by decide)).trans ((k32 .r12 (by decide)).trans r1))))))))),
    ((congrArg (fun b => b.get .r15) k40).trans ((k39 .r15 (by decide)).trans ((k38 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k37).trans ((congrArg (fun b => b.get .r15) k36).trans ((k35 .r15 (by decide)).trans ((k34 .r15 (by decide)).trans ((k33 .r15 (by decide)).trans ((k32 .r15 (by decide)).trans r2))))))))),
    ((congrArg (fun b => b.get .rbp) k40).trans ((k39 .rbp (by decide)).trans ((k38 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k37).trans ((congrArg (fun b => b.get .rbp) k36).trans ((k35 .rbp (by decide)).trans ((k34 .rbp (by decide)).trans ((k33 .rbp (by decide)).trans ((k32 .rbp (by decide)).trans r3))))))))),
    ((congrArg (fun b => b.get .r13) k40).trans ((k39 .r13 (by decide)).trans ((k38 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k37).trans ((congrArg (fun b => b.get .r13) k36).trans ((k35 .r13 (by decide)).trans ((k34 .r13 (by decide)).trans ((k33 .r13 (by decide)).trans ((k32 .r13 (by decide)).trans r4))))))))),
    ((congrArg (fun b => b.get .r14) k40).trans ((k39 .r14 (by decide)).trans ((k38 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k37).trans ((congrArg (fun b => b.get .r14) k36).trans ((k35 .r14 (by decide)).trans ((k34 .r14 (by decide)).trans ((k33 .r14 (by decide)).trans ((k32 .r14 (by decide)).trans r5))))))))),
    ((congrArg (fun b => b.get .r9) k40).trans ((k39 .r9 (by decide)).trans ((k38 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k37).trans ((congrArg (fun b => b.get .r9) k36).trans ((k35 .r9 (by decide)).trans ((k34 .r9 (by decide)).trans ((k33 .r9 (by decide)).trans ((k32 .r9 (by decide)).trans r6))))))))),
    ((congrArg (fun b => b.get .rdi) k40).trans ((k39 .rdi (by decide)).trans ((k38 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k37).trans ((congrArg (fun b => b.get .rdi) k36).trans ((k35 .rdi (by decide)).trans ((k34 .rdi (by decide)).trans ((k33 .rdi (by decide)).trans ((k32 .rdi (by decide)).trans r7))))))))),
    ((congrArg (fun b => b.get .rsi) k40).trans ((k39 .rsi (by decide)).trans ((k38 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k37).trans ((congrArg (fun b => b.get .rsi) k36).trans ((k35 .rsi (by decide)).trans ((k34 .rsi (by decide)).trans ((k33 .rsi (by decide)).trans ((k32 .rsi (by decide)).trans r8))))))))),
    ((congrArg (fun b => b.get .rcx) k40).trans v39),
    ((congrArg (fun b => b.get .rdx) k40).trans ((k39 .rdx (by decide)).trans ((k38 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k37).trans ((congrArg (fun b => b.get .rdx) k36).trans ((k35 .rdx (by decide)).trans ((k34 .rdx (by decide)).trans ((k33 .rdx (by decide)).trans v32)))))))),
    ((congrArg (fun b => b.get .r8) k40).trans ((k39 .r8 (by decide)).trans ((k38 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k37).trans ((congrArg (fun b => b.get .r8) k36).trans v35)))))⟩,
    congrArg Mem.read ((m40).trans ((m39).trans ((m38).trans ((m37).trans ((m36).trans ((m35).trans ((m34).trans ((m33).trans m32)))))))),
    ((w32).join ((w33).join ((w34).join ((w35).join ((w36).join ((w37).join ((w38).join ((w39).join w40))))))))⟩

theorem blockPosition (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).total h pos z s →
    ∃ t, (backend e m a).mode h pos z t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (position z .x86_64) := by
  intro s h pos z rs cur hs
  let s41 := s
  obtain ⟨h41,r0,r1,r2,r3,r4,r5,r6,r7,r8,r10,r11⟩ := hs
  obtain ⟨s42,E41⟩ : ∃ t, t = step i41 s41 := ⟨_,rfl⟩
  have w41 := atom ha h41 (op:=i41) rfl (by change 134 ≤ 261;decide) E41 rfl rfl rfl .none rfl
  obtain ⟨T41,U41,k41⟩ := i41Write h41.atPc E41
  obtain ⟨h42,m41⟩ := h41.same T41
  have v41 : s42.regs.get .rcx = addr pos := by rw [U41,r4] <;> rfl
  obtain ⟨s43,E42⟩ : ∃ t, t = step i42 s42 := ⟨_,rfl⟩
  have w42 := atom ha h42 (op:=i42) rfl (by change 138 ≤ 261;decide) E42 rfl rfl rfl .none rfl
  obtain ⟨T42,U42,k42⟩ := i42Write h42.atPc E42
  obtain ⟨h43,m42⟩ := h42.same T42
  have v42 : s43.regs.get .rdx = addr (32*(levels (z.cap a.count)).1) := by rw [U42,((k41 .rdx (by decide)).trans r10),leftShift] <;> rfl
  obtain ⟨s44,E43⟩ : ∃ t, t = step i43 s43 := ⟨_,rfl⟩
  have w43 := atom ha h43 (op:=i43) rfl (by change 141 ≤ 261;decide) E43 rfl rfl rfl .none rfl
  obtain ⟨T43,U43,k43⟩ := i43Write h43.atPc E43
  obtain ⟨h44,m43⟩ := h43.same T43
  have v43 : s44.regs.get .rdx = addr (z.dirty a.count pos) := by rw [U43,v42,((k42 .r13 (by decide)).trans ((k41 .r13 (by decide)).trans r4)),BitVec.add_comm,addrPlus] <;> rfl
  obtain ⟨s45,E44⟩ : ∃ t, t = step i44 s44 := ⟨_,rfl⟩
  have w44 := atom ha h44 (op:=i44) rfl (by change 145 ≤ 261;decide) E44 rfl rfl rfl .none rfl
  obtain ⟨T44,U44,k44⟩ := i44Write h44.atPc E44
  obtain ⟨h45,m44⟩ := h44.same T44
  have v44 : s45.regs.get .r13 = addr (z.afterBits a.count pos) := by rw [U44,v43,((k43 .r8 (by decide)).trans ((k42 .r8 (by decide)).trans ((k41 .r8 (by decide)).trans r11))),show (8 : Val) = addr 8 from rfl,BitVec.mul_comm _ (addr 8),addrMul,addrPlus] <;> rfl
  obtain ⟨s46,E45⟩ : ∃ t, t = step i45 s45 := ⟨_,rfl⟩
  have w45 := atom ha h45 (op:=i45) rfl (by change 147 ≤ 261;decide) E45 rfl rfl rfl .none rfl
  obtain ⟨T45,U45,k45⟩ := i45Write h45.atPc E45
  obtain ⟨h46,m45⟩ := h45.same T45
  have v45 : s46.regs.get .rax = addr 0 := by rw [U45] <;> rfl
  obtain ⟨s47,E46⟩ : ∃ t, t = step i46 s46 := ⟨_,rfl⟩
  have w46 := atom ha h46 (op:=i46) rfl (by change 150 ≤ 261;decide) E46 rfl rfl rfl .none rfl
  obtain ⟨T46,F46,k46⟩ := i46Write h46.atPc E46
  obtain ⟨h47,m46⟩ := h46.same T46
  rw [position]
  by_cases hz : z.width = 0
  · rw [ite_eq_left hz]
    obtain ⟨s52,E47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
    have w47 := atom ha h47 (op:=i47) rfl (by change 152 ≤ 261;decide) E47 rfl rfl rfl .none rfl
    have flag47 : Cc.eval .e s47.flags = true := by rw [F46,testZero,((k45 .rsi (by decide)).trans ((k44 .rsi (by decide)).trans ((k43 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans r8))))),hz];decide
    obtain ⟨T47,k47,_⟩ := jump47 ha h47.atPc h47.guard E47 true flag47
    obtain ⟨h52,m47⟩ := h47.same T47
    exact ⟨s52,⟨h52,
      ((congrArg (fun b => b.get .rbx) k47).trans ((congrArg (fun b => b.get .rbx) k46).trans ((k45 .rbx (by decide)).trans ((k44 .rbx (by decide)).trans ((k43 .rbx (by decide)).trans ((k42 .rbx (by decide)).trans ((k41 .rbx (by decide)).trans r0))))))),
      ((congrArg (fun b => b.get .r12) k47).trans ((congrArg (fun b => b.get .r12) k46).trans ((k45 .r12 (by decide)).trans ((k44 .r12 (by decide)).trans ((k43 .r12 (by decide)).trans ((k42 .r12 (by decide)).trans ((k41 .r12 (by decide)).trans r1))))))),
      ((congrArg (fun b => b.get .r15) k47).trans ((congrArg (fun b => b.get .r15) k46).trans ((k45 .r15 (by decide)).trans ((k44 .r15 (by decide)).trans ((k43 .r15 (by decide)).trans ((k42 .r15 (by decide)).trans ((k41 .r15 (by decide)).trans r2))))))),
      ((congrArg (fun b => b.get .rbp) k47).trans ((congrArg (fun b => b.get .rbp) k46).trans ((k45 .rbp (by decide)).trans ((k44 .rbp (by decide)).trans ((k43 .rbp (by decide)).trans ((k42 .rbp (by decide)).trans ((k41 .rbp (by decide)).trans r3))))))),
      (((congrArg (fun b => b.get .r13) k47).trans ((congrArg (fun b => b.get .r13) k46).trans ((k45 .r13 (by decide)).trans v44)))).trans (by rw [Row.next,hz,Nat.mul_zero,Nat.add_zero]),
      ((congrArg (fun b => b.get .r14) k47).trans ((congrArg (fun b => b.get .r14) k46).trans ((k45 .r14 (by decide)).trans ((k44 .r14 (by decide)).trans ((k43 .r14 (by decide)).trans ((k42 .r14 (by decide)).trans ((k41 .r14 (by decide)).trans r5))))))),
      ((congrArg (fun b => b.get .r9) k47).trans ((congrArg (fun b => b.get .r9) k46).trans ((k45 .r9 (by decide)).trans ((k44 .r9 (by decide)).trans ((k43 .r9 (by decide)).trans ((k42 .r9 (by decide)).trans ((k41 .r9 (by decide)).trans r6))))))),
      ((congrArg (fun b => b.get .rdi) k47).trans ((congrArg (fun b => b.get .rdi) k46).trans ((k45 .rdi (by decide)).trans ((k44 .rdi (by decide)).trans ((k43 .rdi (by decide)).trans ((k42 .rdi (by decide)).trans ((k41 .rdi (by decide)).trans r7))))))),
      ((congrArg (fun b => b.get .rsi) k47).trans ((congrArg (fun b => b.get .rsi) k46).trans ((k45 .rsi (by decide)).trans ((k44 .rsi (by decide)).trans ((k43 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans r8))))))),
      ((congrArg (fun b => b.get .rcx) k47).trans ((congrArg (fun b => b.get .rcx) k46).trans ((k45 .rcx (by decide)).trans ((k44 .rcx (by decide)).trans ((k43 .rcx (by decide)).trans ((k42 .rcx (by decide)).trans v41)))))),
      ((congrArg (fun b => b.get .rdx) k47).trans ((congrArg (fun b => b.get .rdx) k46).trans ((k45 .rdx (by decide)).trans ((k44 .rdx (by decide)).trans v43)))),
      ((congrArg (fun b => b.get .r8) k47).trans ((congrArg (fun b => b.get .r8) k46).trans ((k45 .r8 (by decide)).trans ((k44 .r8 (by decide)).trans ((k43 .r8 (by decide)).trans ((k42 .r8 (by decide)).trans ((k41 .r8 (by decide)).trans r11))))))),
      (((congrArg (fun b => b.get .rax) k47).trans ((congrArg (fun b => b.get .rax) k46).trans v45))).trans (by rw [Row.copies,ite_eq_left hz])⟩,
      congrArg Mem.read ((m47).trans ((m46).trans ((m45).trans ((m44).trans ((m43).trans ((m42).trans m41)))))),
      ((w41).join ((w42).join ((w43).join ((w44).join ((w45).join ((w46).join w47))))))⟩
  · rw [ite_eq_right hz]
    have nz : addr z.width ≠ 0 := notZero (by omega) (Nat.lt_of_le_of_lt cur.good.2.2.1 (by decide))
    obtain ⟨s48,E47⟩ : ∃ t, t = step i47 s47 := ⟨_,rfl⟩
    have w47 := atom ha h47 (op:=i47) rfl (by change 152 ≤ 261;decide) E47 rfl rfl rfl .none rfl
    have flag47 : Cc.eval .e s47.flags = false := by rw [F46,testZero,((k45 .rsi (by decide)).trans ((k44 .rsi (by decide)).trans ((k43 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans r8))))),decide_eq_false nz]
    obtain ⟨T47,k47,_⟩ := jump47 ha h47.atPc h47.guard E47 false flag47
    obtain ⟨h48,m47⟩ := h47.same T47
    obtain ⟨s49,E48⟩ : ∃ t, t = step i48 s48 := ⟨_,rfl⟩
    have w48 := atom ha h48 (op:=i48) rfl (by change 155 ≤ 261;decide) E48 rfl rfl rfl .none rfl
    obtain ⟨T48,U48,k48⟩ := i48Write h48.atPc E48
    obtain ⟨h49,m48⟩ := h48.same T48
    have v48 : s49.regs.get .rax = addr (z.afterBits a.count pos) := by rw [U48,((congrArg (fun b => b.get .r13) k47).trans ((congrArg (fun b => b.get .r13) k46).trans ((k45 .r13 (by decide)).trans v44)))] <;> rfl
    obtain ⟨s50,E49⟩ : ∃ t, t = step i49 s49 := ⟨_,rfl⟩
    have w49 := atom ha h49 (op:=i49) rfl (by change 158 ≤ 261;decide) E49 rfl rfl rfl .none rfl
    obtain ⟨T49,U49,k49⟩ := i49Write h49.atPc E49
    obtain ⟨h50,m49⟩ := h49.same T49
    have v49 : s50.regs.get .r10 = addr (z.cap a.count) := by rw [U49,((k48 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k47).trans ((congrArg (fun b => b.get .rdi) k46).trans ((k45 .rdi (by decide)).trans ((k44 .rdi (by decide)).trans ((k43 .rdi (by decide)).trans ((k42 .rdi (by decide)).trans ((k41 .rdi (by decide)).trans r7))))))))] <;> rfl
    obtain ⟨s51,E50⟩ : ∃ t, t = step i50 s50 := ⟨_,rfl⟩
    have w50 := atom ha h50 (op:=i50) rfl (by change 162 ≤ 261;decide) E50 rfl rfl rfl .none rfl
    obtain ⟨T50,U50,k50⟩ := i50Write h50.atPc E50
    obtain ⟨h51,m50⟩ := h50.same T50
    have v50 : s51.regs.get .r10 = addr (z.cap a.count*z.width) := by rw [U50,v49,((k49 .rsi (by decide)).trans ((k48 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k47).trans ((congrArg (fun b => b.get .rsi) k46).trans ((k45 .rsi (by decide)).trans ((k44 .rsi (by decide)).trans ((k43 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans r8))))))))),addrMul] <;> rfl
    obtain ⟨s52,E51⟩ : ∃ t, t = step i51 s51 := ⟨_,rfl⟩
    have w51 := atom ha h51 (op:=i51) rfl (by change 165 ≤ 261;decide) E51 rfl rfl rfl .none rfl
    obtain ⟨T51,U51,k51⟩ := i51Write h51.atPc E51
    obtain ⟨h52,m51⟩ := h51.same T51
    have v51 : s52.regs.get .r13 = addr (z.next a.count pos) := by rw [U51,((k50 .r13 (by decide)).trans ((k49 .r13 (by decide)).trans ((k48 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k47).trans ((congrArg (fun b => b.get .r13) k46).trans ((k45 .r13 (by decide)).trans v44)))))),v50,addrPlus] <;> rfl
    exact ⟨s52,⟨h52,
      ((k51 .rbx (by decide)).trans ((k50 .rbx (by decide)).trans ((k49 .rbx (by decide)).trans ((k48 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k47).trans ((congrArg (fun b => b.get .rbx) k46).trans ((k45 .rbx (by decide)).trans ((k44 .rbx (by decide)).trans ((k43 .rbx (by decide)).trans ((k42 .rbx (by decide)).trans ((k41 .rbx (by decide)).trans r0))))))))))),
      ((k51 .r12 (by decide)).trans ((k50 .r12 (by decide)).trans ((k49 .r12 (by decide)).trans ((k48 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k47).trans ((congrArg (fun b => b.get .r12) k46).trans ((k45 .r12 (by decide)).trans ((k44 .r12 (by decide)).trans ((k43 .r12 (by decide)).trans ((k42 .r12 (by decide)).trans ((k41 .r12 (by decide)).trans r1))))))))))),
      ((k51 .r15 (by decide)).trans ((k50 .r15 (by decide)).trans ((k49 .r15 (by decide)).trans ((k48 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k47).trans ((congrArg (fun b => b.get .r15) k46).trans ((k45 .r15 (by decide)).trans ((k44 .r15 (by decide)).trans ((k43 .r15 (by decide)).trans ((k42 .r15 (by decide)).trans ((k41 .r15 (by decide)).trans r2))))))))))),
      ((k51 .rbp (by decide)).trans ((k50 .rbp (by decide)).trans ((k49 .rbp (by decide)).trans ((k48 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k47).trans ((congrArg (fun b => b.get .rbp) k46).trans ((k45 .rbp (by decide)).trans ((k44 .rbp (by decide)).trans ((k43 .rbp (by decide)).trans ((k42 .rbp (by decide)).trans ((k41 .rbp (by decide)).trans r3))))))))))),
      v51,
      ((k51 .r14 (by decide)).trans ((k50 .r14 (by decide)).trans ((k49 .r14 (by decide)).trans ((k48 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k47).trans ((congrArg (fun b => b.get .r14) k46).trans ((k45 .r14 (by decide)).trans ((k44 .r14 (by decide)).trans ((k43 .r14 (by decide)).trans ((k42 .r14 (by decide)).trans ((k41 .r14 (by decide)).trans r5))))))))))),
      ((k51 .r9 (by decide)).trans ((k50 .r9 (by decide)).trans ((k49 .r9 (by decide)).trans ((k48 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k47).trans ((congrArg (fun b => b.get .r9) k46).trans ((k45 .r9 (by decide)).trans ((k44 .r9 (by decide)).trans ((k43 .r9 (by decide)).trans ((k42 .r9 (by decide)).trans ((k41 .r9 (by decide)).trans r6))))))))))),
      ((k51 .rdi (by decide)).trans ((k50 .rdi (by decide)).trans ((k49 .rdi (by decide)).trans ((k48 .rdi (by decide)).trans ((congrArg (fun b => b.get .rdi) k47).trans ((congrArg (fun b => b.get .rdi) k46).trans ((k45 .rdi (by decide)).trans ((k44 .rdi (by decide)).trans ((k43 .rdi (by decide)).trans ((k42 .rdi (by decide)).trans ((k41 .rdi (by decide)).trans r7))))))))))),
      ((k51 .rsi (by decide)).trans ((k50 .rsi (by decide)).trans ((k49 .rsi (by decide)).trans ((k48 .rsi (by decide)).trans ((congrArg (fun b => b.get .rsi) k47).trans ((congrArg (fun b => b.get .rsi) k46).trans ((k45 .rsi (by decide)).trans ((k44 .rsi (by decide)).trans ((k43 .rsi (by decide)).trans ((k42 .rsi (by decide)).trans ((k41 .rsi (by decide)).trans r8))))))))))),
      ((k51 .rcx (by decide)).trans ((k50 .rcx (by decide)).trans ((k49 .rcx (by decide)).trans ((k48 .rcx (by decide)).trans ((congrArg (fun b => b.get .rcx) k47).trans ((congrArg (fun b => b.get .rcx) k46).trans ((k45 .rcx (by decide)).trans ((k44 .rcx (by decide)).trans ((k43 .rcx (by decide)).trans ((k42 .rcx (by decide)).trans v41)))))))))),
      ((k51 .rdx (by decide)).trans ((k50 .rdx (by decide)).trans ((k49 .rdx (by decide)).trans ((k48 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k47).trans ((congrArg (fun b => b.get .rdx) k46).trans ((k45 .rdx (by decide)).trans ((k44 .rdx (by decide)).trans v43)))))))),
      ((k51 .r8 (by decide)).trans ((k50 .r8 (by decide)).trans ((k49 .r8 (by decide)).trans ((k48 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k47).trans ((congrArg (fun b => b.get .r8) k46).trans ((k45 .r8 (by decide)).trans ((k44 .r8 (by decide)).trans ((k43 .r8 (by decide)).trans ((k42 .r8 (by decide)).trans ((k41 .r8 (by decide)).trans r11))))))))))),
      (((k51 .rax (by decide)).trans ((k50 .rax (by decide)).trans ((k49 .rax (by decide)).trans v48)))).trans (by rw [Row.copies,ite_eq_right hz])⟩,
      congrArg Mem.read ((m51).trans ((m50).trans ((m49).trans ((m48).trans ((m47).trans ((m46).trans ((m45).trans ((m44).trans ((m43).trans ((m42).trans m41)))))))))),
      ((w41).join ((w42).join ((w43).join ((w44).join ((w45).join ((w46).join ((w47).join ((w48).join ((w49).join ((w50).join w51))))))))))⟩

end Lantern.X86_64.SrLayout
