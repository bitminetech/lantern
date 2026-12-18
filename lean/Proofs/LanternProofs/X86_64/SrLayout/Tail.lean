import LanternProofs.X86_64.SrLayout.Level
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

theorem blockSkip (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees = 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (selectOut .x86_64) := by
  intro s h pos z rs cur nz hs
  let s52 := s
  obtain ⟨h52,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  obtain ⟨s53,E52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have w52 := atom ha h52 (op:=i52) rfl (by change 168 ≤ 261;decide) E52 rfl rfl rfl .none rfl
  obtain ⟨T52,F52,k52⟩ := i52Write h52.atPc E52
  obtain ⟨h53,m52⟩ := h52.same T52
  obtain ⟨s68,E53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have w53 := atom ha h53 (op:=i53) rfl (by change 170 ≤ 261;decide) E53 rfl rfl rfl .none rfl
  have flag53 : Cc.eval .e s53.flags = true := by rw [F52,testZero,r3,Args.dest,ite_eq_left nz];decide
  obtain ⟨T53,k53,_⟩ := jump53 ha h53.atPc h53.guard E53 true flag53
  obtain ⟨h68,m53⟩ := h53.same T53
  exact ⟨s68,⟨h68,
    ((congrArg (fun b => b.get .rbx) k53).trans ((congrArg (fun b => b.get .rbx) k52).trans r0)),
    ((congrArg (fun b => b.get .r12) k53).trans ((congrArg (fun b => b.get .r12) k52).trans r1)),
    ((congrArg (fun b => b.get .r15) k53).trans ((congrArg (fun b => b.get .r15) k52).trans r2)),
    (((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3))).trans (by rw [Args.dest,Args.dest,ite_eq_left nz,ite_eq_left nz]),
    ((congrArg (fun b => b.get .r13) k53).trans ((congrArg (fun b => b.get .r13) k52).trans r4)),
    ((congrArg (fun b => b.get .r14) k53).trans ((congrArg (fun b => b.get .r14) k52).trans r5)),
    ((congrArg (fun b => b.get .r9) k53).trans ((congrArg (fun b => b.get .r9) k52).trans r6))⟩,
    congrArg Mem.read ((m53).trans m52),
    ((w52).join w53)⟩

theorem blockHeader (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → a.trees ≠ 0 → (backend e m a).mode h pos z s →
    ∃ t, (backend e m a).bits h pos z 0 (levels (z.cap a.count)).2 t ∧
      Fill a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+h) (z.fields a.count pos) ∧
      (backend e m a).segment s t (selectOut .x86_64 ++ writeRow a h .x86_64) := by
  intro s h pos z rs cur nz hs
  let s52 := s
  obtain ⟨h52,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12⟩ := hs
  have small := (needBounds a).2
  obtain ⟨_,p1,p2,p3⟩ := cur.bitsBounds
  have hcap := cur.good.cap a.count
  have hw := cur.good.2.2.1
  have hc : z.copies a.count pos < 2^64 := by
    unfold Row.copies Row.afterBits;split <;> omega
  obtain ⟨s53,E52⟩ : ∃ t, t = step i52 s52 := ⟨_,rfl⟩
  have w52 := atom ha h52 (op:=i52) rfl (by change 168 ≤ 261;decide) E52 rfl rfl rfl .none rfl
  obtain ⟨T52,F52,k52⟩ := i52Write h52.atPc E52
  obtain ⟨h53,m52⟩ := h52.same T52
  obtain ⟨s54,E53⟩ : ∃ t, t = step i53 s53 := ⟨_,rfl⟩
  have w53 := atom ha h53 (op:=i53) rfl (by change 170 ≤ 261;decide) E53 rfl rfl rfl .none rfl
  have flag53 : Cc.eval .e s53.flags = false := by rw [F52,testZero,r3,decide_eq_false (cur.destNe he nz)]
  obtain ⟨T53,k53,_⟩ := jump53 ha h53.atPc h53.guard E53 false flag53
  obtain ⟨h54,m53⟩ := h53.same T53
  obtain ⟨s55,E54⟩ : ∃ t, t = step i54 s54 := ⟨_,rfl⟩
  have G54 := cur.headerWord (i:=0) he nz (by decide) (by decide)
  have L54 : (s54.regs.get .rbp) = addr (a.base+h+0) := by rw [((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3))]; rw [Args.dest,ite_eq_right nz,Nat.add_zero]
  have A54 : accessOf i54 s54 = [⟨true,addr (a.base+h+0),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L54
  have w54 := atom ha h54 (op:=i54) rfl (by change 174 ≤ 261;decide) E54 rfl rfl rfl (.write (a.base+h+0)) A54
  obtain ⟨T54,k54⟩ := i54Write h54.atPc E54
  have S54 : s54.regs.get .rdi = addr (z.cap a.count) := ((congrArg (fun b => b.get .rdi) k53).trans ((congrArg (fun b => b.get .rdi) k52).trans r7))
  rw [L54,S54] at T54
  obtain ⟨h55,put54⟩ := h54.store G54 (by omega) T54
  obtain ⟨s56,E55⟩ : ∃ t, t = step i55 s55 := ⟨_,rfl⟩
  have G55 := cur.headerWord (i:=8) he nz (by decide) (by decide)
  have L55 : (s55.regs.get .rbp + 8) = addr (a.base+h+8) := by rw [((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3)))]; exact destCell h nz 8
  have A55 : accessOf i55 s55 = [⟨true,addr (a.base+h+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i55,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L55
  have w55 := atom ha h55 (op:=i55) rfl (by change 182 ≤ 261;decide) E55 rfl rfl rfl (.write (a.base+h+8)) A55
  obtain ⟨T55,k55⟩ := i55Write h55.atPc E55
  have S55 : (0 : Val) = addr 0 := rfl
  rw [L55,S55] at T55
  obtain ⟨h56,put55⟩ := h55.store G55 (by omega) T55
  obtain ⟨s57,E56⟩ : ∃ t, t = step i56 s56 := ⟨_,rfl⟩
  have G56 := cur.headerWord (i:=16) he nz (by decide) (by decide)
  have L56 : (s56.regs.get .rbp + 16) = addr (a.base+h+16) := by rw [((congrArg (fun b => b.get .rbp) k55).trans ((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3))))]; exact destCell h nz 16
  have A56 : accessOf i56 s56 = [⟨true,addr (a.base+h+16),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L56
  have w56 := atom ha h56 (op:=i56) rfl (by change 186 ≤ 261;decide) E56 rfl rfl rfl (.write (a.base+h+16)) A56
  obtain ⟨T56,k56⟩ := i56Write h56.atPc E56
  have S56 : s56.regs.get .rcx = addr pos := ((congrArg (fun b => b.get .rcx) k55).trans ((congrArg (fun b => b.get .rcx) k54).trans ((congrArg (fun b => b.get .rcx) k53).trans ((congrArg (fun b => b.get .rcx) k52).trans r9))))
  rw [L56,S56] at T56
  obtain ⟨h57,put56⟩ := h56.store G56 (by omega) T56
  obtain ⟨s58,E57⟩ : ∃ t, t = step i57 s57 := ⟨_,rfl⟩
  have G57 := cur.headerWord (i:=24) he nz (by decide) (by decide)
  have L57 : (s57.regs.get .rbp + 24) = addr (a.base+h+24) := by rw [((congrArg (fun b => b.get .rbp) k56).trans ((congrArg (fun b => b.get .rbp) k55).trans ((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3)))))]; exact destCell h nz 24
  have A57 : accessOf i57 s57 = [⟨true,addr (a.base+h+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i57,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L57
  have w57 := atom ha h57 (op:=i57) rfl (by change 190 ≤ 261;decide) E57 rfl rfl rfl (.write (a.base+h+24)) A57
  obtain ⟨T57,k57⟩ := i57Write h57.atPc E57
  have S57 : s57.regs.get .rdx = addr (z.dirty a.count pos) := ((congrArg (fun b => b.get .rdx) k56).trans ((congrArg (fun b => b.get .rdx) k55).trans ((congrArg (fun b => b.get .rdx) k54).trans ((congrArg (fun b => b.get .rdx) k53).trans ((congrArg (fun b => b.get .rdx) k52).trans r10)))))
  rw [L57,S57] at T57
  obtain ⟨h58,put57⟩ := h57.store G57 (by omega) T57
  obtain ⟨s59,E58⟩ : ∃ t, t = step i58 s58 := ⟨_,rfl⟩
  have G58 := cur.headerWord (i:=32) he nz (by decide) (by decide)
  have L58 : (s58.regs.get .rbp + 32) = addr (a.base+h+32) := by rw [((congrArg (fun b => b.get .rbp) k57).trans ((congrArg (fun b => b.get .rbp) k56).trans ((congrArg (fun b => b.get .rbp) k55).trans ((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3))))))]; exact destCell h nz 32
  have A58 : accessOf i58 s58 = [⟨true,addr (a.base+h+32),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L58
  have w58 := atom ha h58 (op:=i58) rfl (by change 194 ≤ 261;decide) E58 rfl rfl rfl (.write (a.base+h+32)) A58
  obtain ⟨T58,k58⟩ := i58Write h58.atPc E58
  have S58 : s58.regs.get .rax = addr (z.copies a.count pos) := ((congrArg (fun b => b.get .rax) k57).trans ((congrArg (fun b => b.get .rax) k56).trans ((congrArg (fun b => b.get .rax) k55).trans ((congrArg (fun b => b.get .rax) k54).trans ((congrArg (fun b => b.get .rax) k53).trans ((congrArg (fun b => b.get .rax) k52).trans r12))))))
  rw [L58,S58] at T58
  obtain ⟨h59,put58⟩ := h58.store G58 (by omega) T58
  obtain ⟨s60,E59⟩ : ∃ t, t = step i59 s59 := ⟨_,rfl⟩
  have G59 := cur.headerWord (i:=40) he nz (by decide) (by decide)
  have L59 : (s59.regs.get .rbp + 40) = addr (a.base+h+40) := by rw [((congrArg (fun b => b.get .rbp) k58).trans ((congrArg (fun b => b.get .rbp) k57).trans ((congrArg (fun b => b.get .rbp) k56).trans ((congrArg (fun b => b.get .rbp) k55).trans ((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3)))))))]; exact destCell h nz 40
  have A59 : accessOf i59 s59 = [⟨true,addr (a.base+h+40),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L59
  have w59 := atom ha h59 (op:=i59) rfl (by change 198 ≤ 261;decide) E59 rfl rfl rfl (.write (a.base+h+40)) A59
  obtain ⟨T59,k59⟩ := i59Write h59.atPc E59
  have S59 : s59.regs.get .rsi = addr z.width := ((congrArg (fun b => b.get .rsi) k58).trans ((congrArg (fun b => b.get .rsi) k57).trans ((congrArg (fun b => b.get .rsi) k56).trans ((congrArg (fun b => b.get .rsi) k55).trans ((congrArg (fun b => b.get .rsi) k54).trans ((congrArg (fun b => b.get .rsi) k53).trans ((congrArg (fun b => b.get .rsi) k52).trans r8)))))))
  rw [L59,S59] at T59
  obtain ⟨h60,put59⟩ := h59.store G59 (by omega) T59
  obtain ⟨s61,E60⟩ : ∃ t, t = step i60 s60 := ⟨_,rfl⟩
  have w60 := atom ha h60 (op:=i60) rfl (by change 202 ≤ 261;decide) E60 rfl rfl rfl .none rfl
  obtain ⟨T60,U60,k60⟩ := i60Write h60.atPc E60
  obtain ⟨h61,m60⟩ := h60.same T60
  have v60 : s61.regs.get .rbp = addr (a.dest (h+48)) := by rw [U60,((congrArg (fun b => b.get .rbp) k59).trans ((congrArg (fun b => b.get .rbp) k58).trans ((congrArg (fun b => b.get .rbp) k57).trans ((congrArg (fun b => b.get .rbp) k56).trans ((congrArg (fun b => b.get .rbp) k55).trans ((congrArg (fun b => b.get .rbp) k54).trans ((congrArg (fun b => b.get .rbp) k53).trans ((congrArg (fun b => b.get .rbp) k52).trans r3)))))))),show (48 : Val) = addr 48 from rfl,destCell h nz,Args.dest,ite_eq_right nz,Nat.add_assoc] <;> rfl
  obtain ⟨s62,E61⟩ : ∃ t, t = step i61 s61 := ⟨_,rfl⟩
  have w61 := atom ha h61 (op:=i61) rfl (by change 206 ≤ 261;decide) E61 rfl rfl rfl .none rfl
  obtain ⟨T61,U61,k61⟩ := i61Write h61.atPc E61
  obtain ⟨h62,m61⟩ := h61.same T61
  have v61 : s62.regs.get .rax = addr (a.base+z.dirty a.count pos+8*0) := by rw [U61,((k60 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k59).trans ((congrArg (fun b => b.get .r9) k58).trans ((congrArg (fun b => b.get .r9) k57).trans ((congrArg (fun b => b.get .r9) k56).trans ((congrArg (fun b => b.get .r9) k55).trans ((congrArg (fun b => b.get .r9) k54).trans ((congrArg (fun b => b.get .r9) k53).trans ((congrArg (fun b => b.get .r9) k52).trans r6))))))))),((k60 .rdx (by decide)).trans ((congrArg (fun b => b.get .rdx) k59).trans ((congrArg (fun b => b.get .rdx) k58).trans ((congrArg (fun b => b.get .rdx) k57).trans ((congrArg (fun b => b.get .rdx) k56).trans ((congrArg (fun b => b.get .rdx) k55).trans ((congrArg (fun b => b.get .rdx) k54).trans ((congrArg (fun b => b.get .rdx) k53).trans ((congrArg (fun b => b.get .rdx) k52).trans r10))))))))),he.baseWord nz,addrPlus,Nat.mul_zero,Nat.add_zero] <;> rfl
  have filled : Fill a s52.mem.read s62.mem.read (a.base+h) (z.fields a.count pos) := by
    rw [m61,m60,← m52,← m53]
    exact put54.cons (put55.cons (put56.cons (put57.cons (put58.cons (put59.cons (Fill.nil ..))))))
  exact ⟨s62,⟨h62,
    ((k61 .rbx (by decide)).trans ((k60 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k59).trans ((congrArg (fun b => b.get .rbx) k58).trans ((congrArg (fun b => b.get .rbx) k57).trans ((congrArg (fun b => b.get .rbx) k56).trans ((congrArg (fun b => b.get .rbx) k55).trans ((congrArg (fun b => b.get .rbx) k54).trans ((congrArg (fun b => b.get .rbx) k53).trans ((congrArg (fun b => b.get .rbx) k52).trans r0)))))))))),
    ((k61 .r12 (by decide)).trans ((k60 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k59).trans ((congrArg (fun b => b.get .r12) k58).trans ((congrArg (fun b => b.get .r12) k57).trans ((congrArg (fun b => b.get .r12) k56).trans ((congrArg (fun b => b.get .r12) k55).trans ((congrArg (fun b => b.get .r12) k54).trans ((congrArg (fun b => b.get .r12) k53).trans ((congrArg (fun b => b.get .r12) k52).trans r1)))))))))),
    ((k61 .r15 (by decide)).trans ((k60 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k59).trans ((congrArg (fun b => b.get .r15) k58).trans ((congrArg (fun b => b.get .r15) k57).trans ((congrArg (fun b => b.get .r15) k56).trans ((congrArg (fun b => b.get .r15) k55).trans ((congrArg (fun b => b.get .r15) k54).trans ((congrArg (fun b => b.get .r15) k53).trans ((congrArg (fun b => b.get .r15) k52).trans r2)))))))))),
    ((k61 .rbp (by decide)).trans v60),
    ((k61 .r13 (by decide)).trans ((k60 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k59).trans ((congrArg (fun b => b.get .r13) k58).trans ((congrArg (fun b => b.get .r13) k57).trans ((congrArg (fun b => b.get .r13) k56).trans ((congrArg (fun b => b.get .r13) k55).trans ((congrArg (fun b => b.get .r13) k54).trans ((congrArg (fun b => b.get .r13) k53).trans ((congrArg (fun b => b.get .r13) k52).trans r4)))))))))),
    ((k61 .r14 (by decide)).trans ((k60 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k59).trans ((congrArg (fun b => b.get .r14) k58).trans ((congrArg (fun b => b.get .r14) k57).trans ((congrArg (fun b => b.get .r14) k56).trans ((congrArg (fun b => b.get .r14) k55).trans ((congrArg (fun b => b.get .r14) k54).trans ((congrArg (fun b => b.get .r14) k53).trans ((congrArg (fun b => b.get .r14) k52).trans r5)))))))))),
    ((k61 .r9 (by decide)).trans ((k60 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k59).trans ((congrArg (fun b => b.get .r9) k58).trans ((congrArg (fun b => b.get .r9) k57).trans ((congrArg (fun b => b.get .r9) k56).trans ((congrArg (fun b => b.get .r9) k55).trans ((congrArg (fun b => b.get .r9) k54).trans ((congrArg (fun b => b.get .r9) k53).trans ((congrArg (fun b => b.get .r9) k52).trans r6)))))))))),
    ((k61 .r8 (by decide)).trans ((k60 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k59).trans ((congrArg (fun b => b.get .r8) k58).trans ((congrArg (fun b => b.get .r8) k57).trans ((congrArg (fun b => b.get .r8) k56).trans ((congrArg (fun b => b.get .r8) k55).trans ((congrArg (fun b => b.get .r8) k54).trans ((congrArg (fun b => b.get .r8) k53).trans ((congrArg (fun b => b.get .r8) k52).trans r11)))))))))),
    v61⟩,
    filled,
    ((w52).join ((w53).join ((w54).join ((w55).join ((w56).join ((w57).join ((w58).join ((w59).join ((w60).join w61)))))))))⟩

theorem blockCleared (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs i}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i 0 s →
    ∃ t, (backend e m a).turnAt h (z.next a.count pos) t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (clearTest .x86_64) := by
  intro s h pos z rs i cur nz eq hs
  let s62 := s
  obtain ⟨h62,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  obtain ⟨s63,E62⟩ : ∃ t, t = step i62 s62 := ⟨_,rfl⟩
  have w62 := atom ha h62 (op:=i62) rfl (by change 209 ≤ 261;decide) E62 rfl rfl rfl .none rfl
  obtain ⟨T62,F62,k62⟩ := i62Write h62.atPc E62
  obtain ⟨h63,m62⟩ := h62.same T62
  obtain ⟨s68,E63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  have w63 := atom ha h63 (op:=i63) rfl (by change 211 ≤ 261;decide) E63 rfl rfl rfl .none rfl
  have flag63 : Cc.eval .e s63.flags = true := by rw [F62,testZero,r11];decide
  obtain ⟨T63,k63,_⟩ := jump63 ha h63.atPc h63.guard E63 true flag63
  obtain ⟨h68,m63⟩ := h63.same T63
  exact ⟨s68,⟨h68,
    ((congrArg (fun b => b.get .rbx) k63).trans ((congrArg (fun b => b.get .rbx) k62).trans r0)),
    ((congrArg (fun b => b.get .r12) k63).trans ((congrArg (fun b => b.get .r12) k62).trans r1)),
    ((congrArg (fun b => b.get .r15) k63).trans ((congrArg (fun b => b.get .r15) k62).trans r2)),
    ((congrArg (fun b => b.get .rbp) k63).trans ((congrArg (fun b => b.get .rbp) k62).trans r3)),
    ((congrArg (fun b => b.get .r13) k63).trans ((congrArg (fun b => b.get .r13) k62).trans r4)),
    ((congrArg (fun b => b.get .r14) k63).trans ((congrArg (fun b => b.get .r14) k62).trans r5)),
    ((congrArg (fun b => b.get .r9) k63).trans ((congrArg (fun b => b.get .r9) k62).trans r6))⟩,
    congrArg Mem.read ((m63).trans m62),
    ((w62).join w63)⟩

theorem blockClear (ha : admitted e m a) (he : Entry m a) :
    ∀ {s h pos z rs i n}, Cursor m a h pos (z::rs) → a.trees ≠ 0 →
    i+(n+1) = (levels (z.cap a.count)).2 → (backend e m a).bits h pos z i (n+1) s →
    ∃ t, (backend e m a).bits h pos z (i+1) n t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) (a.base+z.dirty a.count pos+8*i) 0 ∧
      (backend e m a).segment s t (clearTest .x86_64 ++ clearWord (a.base+z.dirty a.count pos+8*i) .x86_64) := by
  intro s h pos z rs i n cur nz eq hs
  let s62 := s
  obtain ⟨h62,r0,r1,r2,r3,r4,r5,r6,r11,r12⟩ := hs
  have b := levelBounds (z.cap a.count)
  have c := cur.good.cap a.count
  have ne : addr (n+1) ≠ 0 := notZero (by omega) (by omega)
  obtain ⟨s63,E62⟩ : ∃ t, t = step i62 s62 := ⟨_,rfl⟩
  have w62 := atom ha h62 (op:=i62) rfl (by change 209 ≤ 261;decide) E62 rfl rfl rfl .none rfl
  obtain ⟨T62,F62,k62⟩ := i62Write h62.atPc E62
  obtain ⟨h63,m62⟩ := h62.same T62
  obtain ⟨s64,E63⟩ : ∃ t, t = step i63 s63 := ⟨_,rfl⟩
  have w63 := atom ha h63 (op:=i63) rfl (by change 211 ≤ 261;decide) E63 rfl rfl rfl .none rfl
  have flag63 : Cc.eval .e s63.flags = false := by rw [F62,testZero,r11,decide_eq_false ne]
  obtain ⟨T63,k63,_⟩ := jump63 ha h63.atPc h63.guard E63 false flag63
  obtain ⟨h64,m63⟩ := h63.same T63
  obtain ⟨s65,E64⟩ : ∃ t, t = step i64 s64 := ⟨_,rfl⟩
  have G64 := cur.dirtyWord (i:=i) he nz (by omega)
  have L64 : (s64.regs.get .rax) = addr (a.base+z.dirty a.count pos+8*i) := by exact ((congrArg (fun b => b.get .rax) k63).trans ((congrArg (fun b => b.get .rax) k62).trans r12))
  have A64 : accessOf i64 s64 = [⟨true,addr (a.base+z.dirty a.count pos+8*i),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i64,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L64
  have w64 := atom ha h64 (op:=i64) rfl (by change 218 ≤ 261;decide) E64 rfl rfl rfl (.write (a.base+z.dirty a.count pos+8*i)) A64
  obtain ⟨T64,k64⟩ := i64Write h64.atPc E64
  have S64 : (0 : Val) = addr 0 := rfl
  rw [L64,S64] at T64
  obtain ⟨h65,put64⟩ := h64.store G64 (by decide) T64
  obtain ⟨s66,E65⟩ : ∃ t, t = step i65 s65 := ⟨_,rfl⟩
  have w65 := atom ha h65 (op:=i65) rfl (by change 222 ≤ 261;decide) E65 rfl rfl rfl .none rfl
  obtain ⟨T65,U65,k65⟩ := i65Write h65.atPc E65
  obtain ⟨h66,m65⟩ := h65.same T65
  have v65 : s66.regs.get .rax = addr (a.base+z.dirty a.count pos+8*(i+1)) := by rw [U65,((congrArg (fun b => b.get .rax) k64).trans ((congrArg (fun b => b.get .rax) k63).trans ((congrArg (fun b => b.get .rax) k62).trans r12))),show (8 : Val) = addr 8 from rfl,addrPlus,show a.base+z.dirty a.count pos+8*i+8 = a.base+z.dirty a.count pos+8*(i+1) by omega] <;> rfl
  obtain ⟨s67,E66⟩ : ∃ t, t = step i66 s66 := ⟨_,rfl⟩
  have w66 := atom ha h66 (op:=i66) rfl (by change 226 ≤ 261;decide) E66 rfl rfl rfl .none rfl
  obtain ⟨T66,U66,k66⟩ := i66Write h66.atPc E66
  obtain ⟨h67,m66⟩ := h66.same T66
  have v66 : s67.regs.get .r8 = addr n := by rw [U66,((k65 .r8 (by decide)).trans ((congrArg (fun b => b.get .r8) k64).trans ((congrArg (fun b => b.get .r8) k63).trans ((congrArg (fun b => b.get .r8) k62).trans r11)))),show (1 : Val) = addr 1 from rfl,addrMinus (by omega),Nat.add_sub_cancel] <;> rfl
  obtain ⟨s62,E67⟩ : ∃ t, t = step i67 s67 := ⟨_,rfl⟩
  have w67 := atom ha h67 (op:=i67) rfl (by change 228 ≤ 261;decide) E67 rfl rfl rfl .none rfl
  obtain ⟨T67,k67⟩ := jump67 ha h67.atPc h67.guard E67
  obtain ⟨h62,m67⟩ := h67.same T67
  have cleared : Put a s.mem.read s62.mem.read (a.base+z.dirty a.count pos+8*i) 0 := by rw [m67,m66,m65,← m62,← m63];exact put64
  exact ⟨s62,⟨h62,
    ((congrArg (fun b => b.get .rbx) k67).trans ((k66 .rbx (by decide)).trans ((k65 .rbx (by decide)).trans ((congrArg (fun b => b.get .rbx) k64).trans ((congrArg (fun b => b.get .rbx) k63).trans ((congrArg (fun b => b.get .rbx) k62).trans r0)))))),
    ((congrArg (fun b => b.get .r12) k67).trans ((k66 .r12 (by decide)).trans ((k65 .r12 (by decide)).trans ((congrArg (fun b => b.get .r12) k64).trans ((congrArg (fun b => b.get .r12) k63).trans ((congrArg (fun b => b.get .r12) k62).trans r1)))))),
    ((congrArg (fun b => b.get .r15) k67).trans ((k66 .r15 (by decide)).trans ((k65 .r15 (by decide)).trans ((congrArg (fun b => b.get .r15) k64).trans ((congrArg (fun b => b.get .r15) k63).trans ((congrArg (fun b => b.get .r15) k62).trans r2)))))),
    ((congrArg (fun b => b.get .rbp) k67).trans ((k66 .rbp (by decide)).trans ((k65 .rbp (by decide)).trans ((congrArg (fun b => b.get .rbp) k64).trans ((congrArg (fun b => b.get .rbp) k63).trans ((congrArg (fun b => b.get .rbp) k62).trans r3)))))),
    ((congrArg (fun b => b.get .r13) k67).trans ((k66 .r13 (by decide)).trans ((k65 .r13 (by decide)).trans ((congrArg (fun b => b.get .r13) k64).trans ((congrArg (fun b => b.get .r13) k63).trans ((congrArg (fun b => b.get .r13) k62).trans r4)))))),
    ((congrArg (fun b => b.get .r14) k67).trans ((k66 .r14 (by decide)).trans ((k65 .r14 (by decide)).trans ((congrArg (fun b => b.get .r14) k64).trans ((congrArg (fun b => b.get .r14) k63).trans ((congrArg (fun b => b.get .r14) k62).trans r5)))))),
    ((congrArg (fun b => b.get .r9) k67).trans ((k66 .r9 (by decide)).trans ((k65 .r9 (by decide)).trans ((congrArg (fun b => b.get .r9) k64).trans ((congrArg (fun b => b.get .r9) k63).trans ((congrArg (fun b => b.get .r9) k62).trans r6)))))),
    ((congrArg (fun b => b.get .r8) k67).trans v66),
    ((congrArg (fun b => b.get .rax) k67).trans ((k66 .rax (by decide)).trans v65))⟩,
    cleared,
    ((w62).join ((w63).join ((w64).join ((w65).join ((w66).join w67)))))⟩

theorem blockTurn (ha : admitted e m a) (_he : Entry m a) :
    ∀ {s h pos z rs}, Cursor m a h pos (z::rs) → (backend e m a).turnAt h (z.next a.count pos) s →
    ∃ t, (backend e m a).atRows (h+48) (z.next a.count pos) rs t ∧ (backend e m a).mem t = (backend e m a).mem s ∧ (backend e m a).segment s t (turn .x86_64) := by
  intro s h pos z rs cur hs
  let s68 := s
  obtain ⟨h68,r0,r1,r2,r3,r4,r5,r6⟩ := hs
  obtain ⟨s69,E68⟩ : ∃ t, t = step i68 s68 := ⟨_,rfl⟩
  have w68 := atom ha h68 (op:=i68) rfl (by change 232 ≤ 261;decide) E68 rfl rfl rfl .none rfl
  obtain ⟨T68,U68,k68⟩ := i68Write h68.atPc E68
  obtain ⟨h69,m68⟩ := h68.same T68
  have v68 : s69.regs.get .r12 = addr (a.table+h+48) := by rw [U68,r1,show (48 : Val) = addr 48 from rfl,addrPlus] <;> rfl
  obtain ⟨s70,E69⟩ : ∃ t, t = step i69 s69 := ⟨_,rfl⟩
  have w69 := atom ha h69 (op:=i69) rfl (by change 235 ≤ 261;decide) E69 rfl rfl rfl .none rfl
  obtain ⟨T69,F69,k69⟩ := i69Write h69.atPc E69
  obtain ⟨h70,m69⟩ := h69.same T69
  unfold Backend.atRows
  by_cases hz : rs = []
  · simp only [ite_eq_left hz]
    have need : z.next a.count pos = a.need := by have t := cur.next.endEq;rw [hz,finish] at t;exact t
    obtain ⟨s71,E70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
    have w70 := atom ha h70 (op:=i70) rfl (by change 241 ≤ 261;decide) E70 rfl rfl rfl .none rfl
    have flag70 : Cc.eval .ne s70.flags = false := by rw [F69,cmpNe,v68,((k68 .r14 (by decide)).trans r5),cur.last.mpr hz];simp
    obtain ⟨T70,k70,_⟩ := jump70 ha h70.atPc h70.guard E70 false flag70
    obtain ⟨h71,m70⟩ := h70.same T70
    exact ⟨s71,⟨h71,
      ((congrArg (fun b => b.get .r15) k70).trans ((congrArg (fun b => b.get .r15) k69).trans ((k68 .r15 (by decide)).trans r2))),
      (((congrArg (fun b => b.get .r13) k70).trans ((congrArg (fun b => b.get .r13) k69).trans ((k68 .r13 (by decide)).trans r4)))).trans (congrArg addr need)⟩,
      congrArg Mem.read ((m70).trans ((m69).trans m68)),
      ((w68).join ((w69).join w70))⟩
  · simp only [ite_eq_right hz]
    obtain ⟨s14,E70⟩ : ∃ t, t = step i70 s70 := ⟨_,rfl⟩
    have w70 := atom ha h70 (op:=i70) rfl (by change 241 ≤ 261;decide) E70 rfl rfl rfl .none rfl
    have flag70 : Cc.eval .ne s70.flags = true := by rw [F69,cmpNe,v68,((k68 .r14 (by decide)).trans r5)];exact decide_eq_true (mt cur.last.mp hz)
    obtain ⟨T70,k70,_⟩ := jump70 ha h70.atPc h70.guard E70 true flag70
    obtain ⟨h14,m70⟩ := h70.same T70
    exact ⟨s14,⟨h14,
      ((congrArg (fun b => b.get .rbx) k70).trans ((congrArg (fun b => b.get .rbx) k69).trans ((k68 .rbx (by decide)).trans r0))),
      (((congrArg (fun b => b.get .r12) k70).trans ((congrArg (fun b => b.get .r12) k69).trans v68))).trans (congrArg addr (Nat.add_assoc ..)),
      ((congrArg (fun b => b.get .r15) k70).trans ((congrArg (fun b => b.get .r15) k69).trans ((k68 .r15 (by decide)).trans r2))),
      ((congrArg (fun b => b.get .rbp) k70).trans ((congrArg (fun b => b.get .rbp) k69).trans ((k68 .rbp (by decide)).trans r3))),
      ((congrArg (fun b => b.get .r13) k70).trans ((congrArg (fun b => b.get .r13) k69).trans ((k68 .r13 (by decide)).trans r4))),
      ((congrArg (fun b => b.get .r14) k70).trans ((congrArg (fun b => b.get .r14) k69).trans ((k68 .r14 (by decide)).trans r5))),
      ((congrArg (fun b => b.get .r9) k70).trans ((congrArg (fun b => b.get .r9) k69).trans ((k68 .r9 (by decide)).trans r6)))⟩,
      congrArg Mem.read ((m70).trans ((m69).trans m68)),
      ((w68).join ((w69).join w70))⟩

theorem blockFinal (ha : admitted e m a) (he : Entry m a) :
    ∀ {s}, (backend e m a).reportAt s →
    ∃ t, (backend e m a).done t ∧ Put a ((backend e m a).mem s) ((backend e m a).mem t) a.size a.need ∧ (backend e m a).segment s t (report a .x86_64) := by
  intro s hs
  let s71 := s
  obtain ⟨h71,r2,r4⟩ := hs
  obtain ⟨s72,E71⟩ : ∃ t, t = step i71 s71 := ⟨_,rfl⟩
  have G71 := he.sizeWord
  have L71 : (s71.regs.get .r15) = addr a.size := by exact r2
  have A71 : accessOf i71 s71 = [⟨true,addr a.size,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i71,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L71
  have w71 := atom ha h71 (op:=i71) rfl (by change 244 ≤ 261;decide) E71 rfl rfl rfl (.write a.size) A71
  obtain ⟨T71,k71⟩ := i71Write h71.atPc E71
  have S71 : s71.regs.get .r13 = addr a.need := r4
  rw [L71,S71] at T71
  obtain ⟨h72,put71⟩ := h71.store G71 (Nat.lt_trans (needBounds a).2 (by decide)) T71
  exact ⟨s72,h72,
    put71,
    w71⟩

theorem blocks (ha : admitted e m a) (he : Entry m a) :
    Steps m a .x86_64 (backend e m a) :=
  ⟨blockInit ha he,
    blockPrepare ha he,
    blockMore ha he,
    blockLast ha he,
    blockPosition ha he,
    blockSkip ha he,
    blockHeader ha he,
    blockClear ha he,
    blockCleared ha he,
    blockTurn ha he,
    blockFinal ha he⟩

end Lantern.X86_64.SrLayout
