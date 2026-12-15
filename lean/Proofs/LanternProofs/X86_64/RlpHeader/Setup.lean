import LanternProofs.RlpHeaderStores
import LanternProofs.X86_64.RlpHeader.Spread

namespace Lantern.Proofs.X86_64.RlpHeader

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.RlpHeader Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 480000
set_option linter.unusedSimpArgs false

variable {forward : Bool}


open Lantern.Proofs.RlpHeader
variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

open EthLib.Base.ByteOrder

def initialRows (v : Nat) := [0,3,7,13,16,20,24] ++ if v < 56 then [26,29] else [31]
def stemAccess (a : Args) := [readAt a 0,readAt a 8]

@[simp] theorem readPC (s : Cpu) (pc : Word) (g : GPR) : get {s with rip := pc} g = get s g := rfl

theorem At.cmp56 {i : Nat} (p : At e s i) :
    At e (RlpHeader.next {s with flags := Flags.sub .q (get s .rax) 56 s.flags} 4) (i+4) :=
  (p.flags (f := Flags.sub .q (get s .rax) 56 s.flags) rfl).next 4

@[simp] theorem memNext (s : Cpu) (n : Nat) : (next s n).mem = s.mem := rfl
@[simp] theorem memPut (s : Cpu) (g : GPR) (v : Word) : (put s g v).mem = s.mem := rfl
@[simp] theorem memAdd (s : Cpu) (g : GPR) (v : Word) (n : Nat) : (addResult s g v n).mem = s.mem := rfl

theorem setup (he : Entry m a) (ha : admitted forward e m a) :
    ∃ t, At e t (if len m a < 56 then 55 else 35) ∧
      get t .rax = addr (len m a) ∧
      get t .rdx = addr (base m a + (if len m a < 56 then len m a else 55)) ∧
      get t .r8 = addr (cursor forward 0) ∧ get t .rcx = addr (port a 0) ∧
      Framed m a t.mem.read ∧
      Fragment forward e e.cpu t (initialRows (len m a)) (stemAccess a) := by
  have p0 : At e e.cpu 0 := ⟨⟨ha.2.loaded,ha.2.live,rfl,fun _ _ => rfl,rfl⟩,
    by simpa only [ha.1.offset] using ha.2.pc⟩
  let s3 := next (put e.cpu .rax (addr (len m a))) 3
  obtain ⟨p3,w0⟩ := loadField he ha p0 rfl 0 .rax 3 rfl (by decide) (by decide)
    (by simp [kept,sysvCalleeSaved])
  have p3 : At e s3 3 := p3
  let s7 := next (put s3 .rdx (addr (base m a))) 4
  obtain ⟨p7,w3⟩ := loadField he ha p3 rfl 8 .rdx 4 rfl (by decide) (by decide)
    (by simp [kept,sysvCalleeSaved])
  have p7 : At e s7 7 := p7
  let s13 := next (put s7 .r8 (addr (cursor forward 0))) 6
  have p13 : At e s13 13 := (p7.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w7 := single (acs := []) (i := initial forward) ha p7 rfl (by change 7+6 ≤ 63;decide)
    (show step (initial forward) s7 = s13 from by rw [initial,step_mov_reg_imm .d .r8 _ p7.frame.live];cases forward <;> rfl) rfl ⟨rfl,rfl⟩
  let s16 := next (put s13 .rcx (get s13 .rsi)) 3
  have p16 : At e s16 16 := (p13.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w13 := single (acs := []) (i := copyReg .rcx .rsi) ha p13 rfl (by decide)
    (show step (copyReg .rcx .rsi) s13 = s16 from movStep _ _ _ p13.frame.live) rfl ⟨rfl,rfl⟩
  let s20 := addResult s16 .rcx 23 4
  have p20 : At e s20 20 := p16.add (d := .rcx) (by simp [kept,sysvCalleeSaved]) 23 4
  have w16 := single (acs := []) (i := binImm .add .rcx 23) ha p16 rfl (by decide)
    (show step (binImm .add .rcx 23) s16 = s20 from addImmStep _ _ _ p16.frame.live) rfl ⟨rfl,rfl⟩
  have port20 : get s20 .rcx = addr (port a 0) := by
    change get e.cpu .rsi + 23 = _
    rw [show get e.cpu .rsi = addr a.out from ha.2.argValues 1 (by simp [argsList])]
    exact (BitVec.ofNat_add ..).symm
  let s24 := next {s20 with flags := Flags.sub .q (get s20 .rax) 56 s20.flags} 4
  have p24 : At e s24 24 := p20.cmp56
  have w20 := single (acs := []) (i := binImm .cmp .rax 56) ha p20 rfl (by decide)
    (show step (binImm .cmp .rax 56) s20 = s24 from by rw [step_cmp_reg_imm _ _ _ p20.frame.live,getReg_q];rfl) rfl ⟨rfl,rfl⟩
  have check : Cc.ae.eval s24.flags = !decide (len m a < 56) := by
    change (!Cc.b.eval (Flags.sub .q (addr (len m a)) 56 s20.flags)) = _
    rw [carryFlag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (lenLt m a)];rfl
  have ev := branchTo (c := .ae) (target := 31) ha p24 5 (by decide) (by decide)
  unfold initialRows
  by_cases h : len m a < 56
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    let s26 := next s24 2
    have p26 : At e s26 26 := p24.next 2
    let s29 := addResult s26 .rdx (get s26 .rax) 3
    have p29 : At e s29 29 := p26.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ 3
    let s55 := {s29 with rip := e.base + addr 55}
    have loc : s29.rip + addr 2 + 24 = e.base + addr 55 := by
      rw [p29.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
    have loaded : bytesLoaded (bytes forward) e.base e.cpu.mem := ha.1.loaded ▸ ha.2.loaded
    have canon := bytesLoaded_canonical_at loaded 55 (by rw [size];decide)
    have w24 := single (acs := []) (i := branch .ae 5) ha p24 rfl (by decide)
      (show step (branch .ae 5) s24 = s26 from by rw [ev,check,decide_eq_true h];rfl) rfl ⟨rfl,rfl⟩
    have w26 := single (acs := []) (i := binReg .add .rdx .rax) ha p26 rfl (by decide)
      (show step (binReg .add .rdx .rax) s26 = s29 from addStep _ _ _ p26.frame.live) rfl ⟨rfl,rfl⟩
    have w29 := single (acs := []) (i := skip) ha p29 rfl (by decide)
      (show step (skip) s29 = s55 from by rw [skip,step_jmp_rel 24 p29.frame.live (by rw [loc];exact canon),loc]) rfl ⟨rfl,rfl⟩
    have walked := ((((((((w0).append w3).append w7).append w13).append w16).append w20).append w24).append w26).append w29
    refine ⟨s55,p29.jump 55,?_,?_,?_,?_,
      ?_,walked⟩
    · simp (config := {decide := true}) only [s55,s29,s26,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
    · simp (config := {decide := true}) only [s55,s29,s26,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
      exact (BitVec.ofNat_add ..).symm
    · simp (config := {decide := true}) only [s55,s29,s26,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
    · simpa (config := {decide := true}) only [s55,s29,s26,s24,readNext,readFlags,readPC,readAdd,readPutOther] using port20
    · simp only [s55,s29,s26,s24,s20,s16,s13,s7,s3,memNext,memAdd,memPut]
      exact fun q _ => ha.2.memory q
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    let s31 := {s24 with rip := e.base + addr 31}
    have p31 : At e s31 31 := p24.jump 31
    have read31 (g : GPR) : get s31 g = get s24 g := rfl
    let s35 := addResult s31 .rdx 55 4
    have p35 : At e s35 35 := p31.add (d := .rdx) (by simp [kept,sysvCalleeSaved]) _ 4
    have w24 := single (acs := []) (i := branch .ae 5) ha p24 rfl (by decide)
      (show step (branch .ae 5) s24 = s31 from by rw [ev,check,decide_eq_false h];rfl) rfl ⟨rfl,rfl⟩
    have w31 := single (acs := []) (i := binImm .add .rdx 55) ha p31 rfl (by decide)
      (show step (binImm .add .rdx 55) s31 = s35 from addImmStep _ _ _ p31.frame.live) rfl ⟨rfl,rfl⟩
    have walked := (((((((w0).append w3).append w7).append w13).append w16).append w20).append w24).append w31
    refine ⟨s35,p35,?_,?_,?_,?_,
      ?_,walked⟩
    · simp (config := {decide := true}) only [s35,read31,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
    · simp (config := {decide := true}) only [s35,read31,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
      exact (BitVec.ofNat_add ..).symm
    · simp (config := {decide := true}) only [s35,read31,s24,s20,s16,s13,s7,s3,readNext,readFlags,readPC,readAdd,readPutOther,readPutSame]
    · simpa (config := {decide := true}) only [s35,read31,s24,readNext,readFlags,readPC,readAdd,readPutOther] using port20
    · simp only [s35,s31,s24,s20,s16,s13,s7,s3,memNext,memAdd,memPut]
      exact fun q _ => ha.2.memory q

end Lantern.Proofs.X86_64.RlpHeader
