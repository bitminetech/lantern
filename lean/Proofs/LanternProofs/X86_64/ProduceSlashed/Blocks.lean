import LanternProofs.X86_64.ProduceSlashed.Invoke
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

variable {p : Nat} {z : Record} {rs : List Record} {mem : Mem}

theorem cc_eq (a b : Val) (f : Flags) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult, trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  bv_omega

theorem unequal (a b : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) :=
  congrArg Bool.not (cc_eq a b f)

theorem testZero (a : Val) (bit : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q a bit f) = decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

structure Path where
  ops : Log
  data : List DataAccess
  names : List String

def Path.join (l r : Path) : Path := ⟨l.ops++r.ops,l.data++r.data,l.names++r.names⟩

def Travel (e : Env) (m : Memory) (a : Args) (s t : Cpu) (l : Path) :=
  ∀ ⦃tr xs names⦄, Runs e m a t tr xs names →
    Runs e m a s (l.ops++tr) (l.data++xs) (l.names++names)

theorem Travel.join {t : Cpu} {l r : Path} (x : Travel e m a s b l) (y : Travel e m a b t r) :
    Travel e m a s t (l.join r) := by
  intro tr xs names tail
  simpa only [Path.join,List.append_assoc] using x (y tail)

structure Core (e : Env) (a : Args) (s : Cpu) (off p : Nat) (rs : List Record) : Prop where
  atPC : At e s off s.mem
  frame : Frame e a s.mem
  idx : s.regs.get .rbx = addr a.index
  ptr : s.regs.get .rbp = addr p
  rem : s.regs.get .r12 = addr (used rs)
  out : s.regs.get .r13 = addr a.out

theorem At.current (h : At e s i mem) : At e s i s.mem := h.memory.symm ▸ h

def pushData (e : Env) : List DataAccess :=
  [⟨true,slot e 8,8⟩,⟨true,slot e 16,8⟩,⟨true,slot e 24,8⟩,⟨true,slot e 32,8⟩,⟨true,slot e 40,8⟩,⟨true,slot e 48,8⟩]

def initPath (e : Env) (a : Args) : Path :=
  ⟨[(e.base+addr 0,i0), (e.base+addr 1,i1), (e.base+addr 2,i2), (e.base+addr 4,i3), (e.base+addr 6,i4), (e.base+addr 8,i5), (e.base+addr 10,i6), (e.base+addr 14,i7), (e.base+addr 17,i8), (e.base+addr 20,i9), (e.base+addr 23,i10)],pushData e ++ [⟨false,addr a.length,8⟩],[]⟩

theorem start (ha : admitted e m a) (he : Entry m a) :
    ∃ t, Core e a t 26 a.records a.draft ∧ Travel e m a e.cpu t (initPath e a) := by
  have start : SaveCursor e e.cpu 0 0 e.cpu.mem :=
    ⟨by simpa using pcStart ha, by simp [slot], ha.2.live,
      fun _ _ => rfl, rfl, rfl, rfl, loadBytes ha⟩
  obtain ⟨s1, h1, w1⟩ := saveOne ha start .rbx 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s2, h2, w2⟩ := saveOne ha h1 .rbp 1 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s3, h3, w3⟩ := saveOne ha h2 .r12 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s4, h4, w4⟩ := saveOne ha h3 .r13 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s5, h5, w5⟩ := saveOne ha h4 .r14 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s6, h6, w6⟩ := saveOne ha h5 .r15 2 (by decide) (by decide)
    rfl (by decide)
  obtain ⟨s7, saved, w7⟩ := reserve ha h6
  have H7 : At e s7 14 (frameMemory e) :=
    ⟨saved.pc,saved.sp,saved.live,saved.mem,saved.fp,saved.df⟩
  have R7_rdi : s7.regs.get .rdi = addr a.index :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 0 (by change 0 < 4;decide))
  have R7_rsi : s7.regs.get .rsi = addr a.records :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 1 (by change 1 < 4;decide))
  have R7_rdx : s7.regs.get .rdx = addr a.length :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 2 (by change 2 < 4;decide))
  have R7_rcx : s7.regs.get .rcx = addr a.out :=
    (saved.regs _ (by decide)).trans (ha.2.argValues 3 (by change 3 < 4;decide))
  have M := untouched e a
  obtain ⟨s8,E8⟩ : ∃ t, t = step i7 s7 := ⟨_,rfl⟩
  have F8 := prepend ha H7.live H7.pc (loaded ha H7 M) (op := i7) rfl (by decide)
    E8 rfl rfl rfl (items := []) rfl (heightAt H7.sp (by decide))
  obtain ⟨H8,V8,K8⟩ := i7Write H7 E8
  rw [R7_rdi] at V8
  obtain ⟨s9,E9⟩ : ∃ t, t = step i8 s8 := ⟨_,rfl⟩
  have F9 := prepend ha H8.live H8.pc (loaded ha H8 M) (op := i8) rfl (by decide)
    E9 rfl rfl rfl (items := []) rfl (heightAt H8.sp (by decide))
  obtain ⟨H9,V9,K9⟩ := i8Write H8 E9
  rw [K8 .rsi (by decide),R7_rsi] at V9
  obtain ⟨s10,E10⟩ : ∃ t, t = step i9 s9 := ⟨_,rfl⟩
  have L9 : (s9.regs.get .rdx) = addr a.length := by
    rw [K9 .rdx (by decide),K8 .rdx (by decide),R7_rdx] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A9 : accessOf i9 s9 = [⟨false,addr a.length,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i9,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L9
  have Q9 : s9.mem.readSize .q (s9.regs.get .rdx) = addr (used a.draft) := by
    rw [L9,H9.memory,M.word ha he (he.length),he.lengthEq]
  have F10 := prepend ha H9.live H9.pc (loaded ha H9 M) (op := i9) rfl (by decide)
    E10 rfl rfl rfl A9 (heightAt H9.sp (by decide))
  obtain ⟨H10,V10,K10⟩ := i9Write H9 E10
  rw [Q9] at V10
  obtain ⟨s11,E11⟩ : ∃ t, t = step i10 s10 := ⟨_,rfl⟩
  have F11 := prepend ha H10.live H10.pc (loaded ha H10 M) (op := i10) rfl (by decide)
    E11 rfl rfl rfl (items := []) rfl (heightAt H10.sp (by decide))
  obtain ⟨H11,V11,K11⟩ := i10Write H10 E11
  rw [K10 .rcx (by decide),K9 .rcx (by decide),K8 .rcx (by decide),R7_rcx] at V11
  refine ⟨s11,⟨H11.current,H11.memory.symm ▸ M,?_,?_,?_,?_⟩,?_⟩
  · rw [K11 .rbx (by decide),K10 .rbx (by decide),K9 .rbx (by decide),V8]
  · rw [K11 .rbp (by decide),K10 .rbp (by decide),V9]
  · rw [K11 .r12 (by decide),V10]
  · rw [V11]
  intro tr xs names tail
  exact w1 (w2 (w3 (w4 (w5 (w6 (w7 (F8 (F9 (F10 (F11 tail))))))))))

def advancePath (e : Env) (p : Nat) : Path :=
  ⟨[(e.base+addr 79,i28), (e.base+addr 83,i29), (e.base+addr 87,i30), (e.base+addr 91,i31), (e.base+addr 94,i32), (e.base+addr 97,i33)],[⟨false,addr (p+8),8⟩],[]⟩

theorem advance (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Core e a s 79 p (z::rs)) :
    ∃ t, Core e a t 26 (p+stride z) rs ∧ Travel e m a s t (advancePath e p) := by
  obtain ⟨H28,M,R28_rbx,R28_rbp,R28_r12,R28_r13⟩ := h
  let s28 := s
  obtain ⟨s29,E29⟩ : ∃ t, t = step i28 s28 := ⟨_,rfl⟩
  have L28 : (s28.regs.get .rbp + 8) = addr (p+8) := by
    rw [R28_rbp] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A28 : accessOf i28 s28 = [⟨false,addr (p+8),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i28,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L28
  have Q28 : s28.mem.readSize .q (s28.regs.get .rbp + 8) = addr z.size := by
    rw [L28,H28.memory,M.word ha he (cur.size he),cur.head.size]
  have F29 := prepend ha H28.live H28.pc (loaded ha H28 M) (op := i28) rfl (by decide)
    E29 rfl rfl rfl A28 (heightAt H28.sp (by decide))
  obtain ⟨H29,V29,K29⟩ := i28Write H28 E29
  rw [Q28] at V29
  obtain ⟨s30,E30⟩ : ∃ t, t = step i29 s29 := ⟨_,rfl⟩
  have F30 := prepend ha H29.live H29.pc (loaded ha H29 M) (op := i29) rfl (by decide)
    E30 rfl rfl rfl (items := []) rfl (heightAt H29.sp (by decide))
  obtain ⟨H30,V30,K30⟩ := i29Write H29 E30
  obtain ⟨s31,E31⟩ : ∃ t, t = step i30 s30 := ⟨_,rfl⟩
  have F31 := prepend ha H30.live H30.pc (loaded ha H30 M) (op := i30) rfl (by decide)
    E31 rfl rfl rfl (items := []) rfl (heightAt H30.sp (by decide))
  obtain ⟨H31,V31,K31⟩ := i30Write H30 E31
  obtain ⟨s32,E32⟩ : ∃ t, t = step i31 s31 := ⟨_,rfl⟩
  have F32 := prepend ha H31.live H31.pc (loaded ha H31 M) (op := i31) rfl (by decide)
    E32 rfl rfl rfl (items := []) rfl (heightAt H31.sp (by decide))
  obtain ⟨H32,V32,K32⟩ := i31Write H31 E32
  obtain ⟨s33,E33⟩ : ∃ t, t = step i32 s32 := ⟨_,rfl⟩
  have F33 := prepend ha H32.live H32.pc (loaded ha H32 M) (op := i32) rfl (by decide)
    E33 rfl rfl rfl (items := []) rfl (heightAt H32.sp (by decide))
  obtain ⟨H33,V33,K33⟩ := i32Write H32 E33
  obtain ⟨s34,E34⟩ : ∃ t, t = step i33 s33 := ⟨_,rfl⟩
  have F34 := prepend ha H33.live H33.pc (loaded ha H33 M) (op := i33) rfl (by decide)
    E34 rfl rfl rfl (items := []) rfl (heightAt H33.sp (by decide))
  obtain ⟨H34,K34⟩ := jump33 ha H33 M E34
  rw [V29] at V30
  rw [V30,stepSize] at V31
  rw [K31 .r12 (by decide),K30 .r12 (by decide),K29 .r12 (by decide),R28_r12,V31,remaining] at V32
  rw [K32 .rax (by decide),V31,K32 .rbp (by decide),K31 .rbp (by decide),K30 .rbp (by decide),
    K29 .rbp (by decide),R28_rbp,← BitVec.ofNat_add] at V33
  refine ⟨s34,⟨H34.current,H34.memory.symm ▸ M,?_,?_,?_,?_⟩,?_⟩
  · rw [K34,K33 .rbx (by decide),K32 .rbx (by decide),K31 .rbx (by decide),K30 .rbx (by decide),K29 .rbx (by decide),R28_rbx]
  · rw [K34,V33]
  · rw [K34,K33 .r12 (by decide),V32]
  · rw [K34,K33 .r13 (by decide),K32 .r13 (by decide),K31 .r13 (by decide),K30 .r13 (by decide),K29 .r13 (by decide),R28_r13]
  intro tr xs names tail
  exact (F29 (F30 (F31 (F32 (F33 (F34 tail))))))

end Lantern.X86_64.ProduceSlashed
