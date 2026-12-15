import LanternProofs.RlpUintStores
import LanternProofs.X86_64.lantern_rlp_uint.Spread

namespace Lantern.Proofs.X86_64.lantern_rlp_uint

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpUint Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.RlpUint
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def initialRows (v : Nat) := [0,3,8,14,17,21,27] ++
  if v < 128 then (if v = 0 then [29,33] else [29,33,35,38]) else []
def stemAccess (a : Args) := [readAt a 0]

@[simp] theorem readPC (s : Cpu) (pc : Word) (g : GPR) : get {s with rip := pc} g = get s g := rfl

theorem At.compare {i : Nat} (p : At e s i) (x : Word) (n : Nat) :
    At e (lantern_rlp_uint.next {s with flags := Flags.sub .q (get s .rax) x s.flags} n) (i+n) :=
  (p.flags (f := Flags.sub .q (get s .rax) x s.flags) rfl).next n

@[simp] theorem memNext (s : Cpu) (n : Nat) : (next s n).mem = s.mem := rfl
@[simp] theorem memPut (s : Cpu) (g : GPR) (v : Word) : (put s g v).mem = s.mem := rfl
@[simp] theorem memAdd (s : Cpu) (g : GPR) (v : Word) (n : Nat) : (addResult s g v n).mem = s.mem := rfl

private theorem finishSetup (ha : admitted e m a) (s27 : Cpu) (p27 : At e s27 27)
    (check : Cc.ae.eval s27.flags = !decide (value m a < 128))
    (walked : Fragment e e.cpu s27 [0,3,8,14,17,21] (stemAccess a))
    (val : get s27 .rax = addr (value m a))
    (tag0 : get s27 .rdx = 128)
    (cur : get s27 .r8 = addr (cursor 0))
    (port0 : get s27 .rcx = addr (port a 0))
    (frame : Framed m a s27.mem.read) :
    ∃ t, At e t (if value m a < 128 then 60 else 40) ∧
      get t .rax = addr (value m a) ∧
      get t .rdx = addr (if value m a < 128 then lowTag (value m a) else 128) ∧
      get t .r8 = addr (cursor 0) ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧
      Fragment e e.cpu t (initialRows (value m a)) (stemAccess a) := by
  have ev := branchTo (c := .ae) (target := 40) ha p27 11 (by decide) (by decide)
  unfold initialRows
  by_cases h : value m a < 128
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    let s29 := next s27 2
    have p29 : At e s29 29 := p27.next 2
    have w27 := single (acs := []) (i := branch .ae 11) ha p27 rfl (by decide)
      (show step (branch .ae 11) s27 = s29 from by rw [ev,check,decide_eq_true h];rfl) rfl ⟨rfl,rfl⟩
    let s33 := next {s29 with flags := Flags.sub .q (get s29 .rax) 0 s29.flags} 4
    have p33 : At e s33 33 := p29.compare 0 4
    have w29 := single (acs := []) (i := binImm .cmp .rax 0) ha p29 rfl (by decide)
      (show step (binImm .cmp .rax 0) s29 = s33 from by rw [step_cmp_reg_imm _ _ _ p29.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
    have eq : Cc.e.eval s33.flags = true ↔ value m a = 0 := by
      change Cc.e.eval (Flags.sub .q (get s27 .rax) 0 s29.flags) = true ↔ _
      rw [val]
      have hz : addr (value m a) = 0 ↔ value m a = 0 := by
        rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt m a)];rfl
      simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,trunc_q]
      exact hz
    have je := branchTo (c := .e) (target := 60) ha p33 25 (by decide) (by decide)
    unfold lowTag
    by_cases z : value m a = 0
    · rw [ite_eq_left z,ite_eq_left z]
      rw [ite_eq_left (eq.mpr z)] at je
      have w33 := single (acs := []) (i := branch .e 25) ha p33 rfl (by decide) je rfl ⟨rfl,rfl⟩
      have all := ((walked.append w27).append w29).append w33
      exact ⟨_,p33.jump 60,val,tag0,cur,port0,frame,all⟩
    · rw [ite_eq_right z,ite_eq_right z]
      rw [ite_eq_right (mt eq.mp z)] at je
      let s35 := next s33 2
      have p35 : At e s35 35 := p33.next 2
      have w33 := single (acs := []) (i := branch .e 25) ha p33 rfl (by decide)
        (show step (branch .e 25) s33 = s35 from je) rfl ⟨rfl,rfl⟩
      let s38 := next (put s35 .rdx (get s35 .rax)) 3
      have p38 : At e s38 38 := (p35.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 3
      have w35 := single (acs := []) (i := copyReg .rdx .rax) ha p35 rfl (by decide)
        (show step (copyReg .rdx .rax) s35 = s38 from movStep _ _ _ p35.frame.live) rfl ⟨rfl,rfl⟩
      let s60 := {s38 with rip := e.base + addr 60}
      have loc : s38.rip + addr 2 + 20 = e.base + addr 60 := by
        rw [p38.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
      have loaded : bytesLoaded bytes e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
      have canon := bytesLoaded_canonical_at loaded 60 (by rw [size];decide)
      have w38 := single (acs := []) (i := skip) ha p38 rfl (by decide)
        (show step skip s38 = s60 from by rw [skip,step_jmp_rel 20 p38.frame.live (by rw [loc];exact canon),loc]) rfl ⟨rfl,rfl⟩
      have all := ((((walked.append w27).append w29).append w33).append w35).append w38
      exact ⟨s60,p38.jump 60,val,val,cur,port0,frame,all⟩
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    let s40 := {s27 with rip := e.base + addr 40}
    have w27 := single (acs := []) (i := branch .ae 11) ha p27 rfl (by decide)
      (show step (branch .ae 11) s27 = s40 from by rw [ev,check,decide_eq_false h];rfl) rfl ⟨rfl,rfl⟩
    have all := walked.append w27
    exact ⟨s40,p27.jump 40,val,tag0,cur,port0,frame,all⟩

theorem setup (he : Entry m a) (ha : admitted e m a) :
    ∃ t, At e t (if value m a < 128 then 60 else 40) ∧
      get t .rax = addr (value m a) ∧
      get t .rdx = addr (if value m a < 128 then lowTag (value m a) else 128) ∧
      get t .r8 = addr (cursor 0) ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧
      Fragment e e.cpu t (initialRows (value m a)) (stemAccess a) := by
  have p0 : At e e.cpu 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put e.cpu .rax (addr (value m a))) 3
  obtain ⟨p3,w0⟩ := loadField he ha p0 rfl 0 .rax 3 rfl (by decide) (by decide)
    (by simp [kept,sysvCalleeSaved])
  have p3 : At e s3 3 := p3
  let s8 := next (put s3 .rdx 128) 5
  have p8 : At e s8 8 := (p3.write (d := .rdx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w3 := single (acs := []) (i := tagInit) ha p3 rfl (by decide)
    (show step tagInit s3 = s8 from by rw [tagInit,step_mov_reg_imm .d .rdx _ p3.frame.live];rfl) rfl ⟨rfl,rfl⟩
  let s14 := next (put s8 .r8 (addr (cursor 0))) 6
  have p14 : At e s14 14 := (p8.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w8 := single (acs := []) (i := initial) ha p8 rfl (by change 8+6 ≤ 68;decide)
    (show step (initial) s8 = s14 from by rw [initial,step_mov_reg_imm .d .r8 _ p8.frame.live];rfl) rfl ⟨rfl,rfl⟩
  let s17 := next (put s14 .rcx (get s14 .rsi)) 3
  have p17 : At e s17 17 := (p14.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w14 := single (acs := []) (i := copyReg .rcx .rsi) ha p14 rfl (by decide)
    (show step (copyReg .rcx .rsi) s14 = s17 from movStep _ _ _ p14.frame.live) rfl ⟨rfl,rfl⟩
  let s21 := addResult s17 .rcx 23 4
  have p21 : At e s21 21 := p17.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 23 4
  have w17 := single (acs := []) (i := binImm .add .rcx 23) ha p17 rfl (by decide)
    (show step (binImm .add .rcx 23) s17 = s21 from addImmStep _ _ _ p17.frame.live) rfl ⟨rfl,rfl⟩
  have port21 : get s21 .rcx = addr (port a 0) := by
    change get e.cpu .rsi + 23 = _
    rw [show get e.cpu .rsi = addr a.out from ha.2.argValues 1 (by simp [argsList,RlpHeader.argsList])]
    exact (BitVec.ofNat_add ..).symm
  let s27 := next {s21 with flags := Flags.sub .q (get s21 .rax) 128 s21.flags} 6
  have p27 : At e s27 27 := p21.compare 128 6
  have w21 := single (acs := []) (i := checkHigh) ha p21 rfl (by decide)
    (show step (checkHigh) s21 = s27 from by rw [checkHigh,step_cmp_reg_imm _ _ _ p21.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have check : Cc.ae.eval s27.flags = !decide (value m a < 128) := by
    change (!Cc.b.eval (Flags.sub .q (addr (value m a)) 128 s21.flags)) = _
    rw [carryFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (valueLt m a)];rfl
  have walked := (((((w0.append w3).append w8).append w14).append w17).append w21)
  have val : get s27 .rax = addr (value m a) := by
    simp (config := {decide := true}) only [s27,s21,s17,s14,s8,s3,readNext,readFlags,readAdd,readPutOther,readPutSame]
  have tag0 : get s27 .rdx = 128 := by
    simp (config := {decide := true}) only [s27,s21,s17,s14,s8,s3,readNext,readFlags,readAdd,readPutOther,readPutSame]
  have cur : get s27 .r8 = addr (cursor 0) := by
    simp (config := {decide := true}) only [s27,s21,s17,s14,readNext,readFlags,readAdd,readPutOther,readPutSame]
  have port0 : get s27 .rcx = addr (port a 0) := port21
  have frame : Framed m a s27.mem.read := fun q _ => ha.2.memory q
  exact finishSetup ha s27 p27 check walked val tag0 cur port0 frame

end Lantern.Proofs.X86_64.lantern_rlp_uint
