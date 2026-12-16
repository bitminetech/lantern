import LanternProofs.X86_64.SeenSuperset.Words

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}
theorem jumpFar {e : Env} {s t : Cpu} {i j : Nat} {p : Preset}
    (h : At e s i s.mem) (code : bytesLoaded (imageBytes p) e.base s.mem)
    (cc : Cc) (off : Val) (ht : t = step ⟨.jcc cc off,6⟩ s)
    (P : Prop) [Decidable P] (flag : Cc.eval cc s.flags = decide P)
    (dist : addr (i+6) + off = addr j) (bound : j < length p) :
    At e t (if P then j else i+6) s.mem ∧ t.regs = s.regs := by
  have fall : s.rip + addr 6 = e.base + addr (i+6) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have dest : s.rip + addr 6 + off = e.base + addr j := by rw [fall,BitVec.add_assoc,dist]
  have canon : canonical (s.rip + addr 6 + off) = true := by
    rw [dest]
    exact (code.2 ⟨j,by rw [bodySize];exact bound⟩).1
  have eq : t = {s with rip := if P then e.base+addr j else e.base+addr (i+6)} := by
    rw [ht,step_jcc cc _ h.live (fun _ => canon)]
    simp only [flag,decide_eq_true_eq,show BitVec.ofNat 64 6 = addr 6 from rfl]
    rw [dest,fall]
  rw [eq]
  refine ⟨⟨h.live,?_,h.memory,h.regs,h.direction,?_⟩,rfl⟩
  · split <;> rfl
  · rw [show ∀ (x : Cpu) (p : Val), floatingState {x with rip := p} = floatingState x from fun _ _ => rfl]
    exact h.fp


theorem flags11 (h : At e s 11 s.mem) (eq : t = step op11 s)
    (hn : n < 2^64) (v : s.regs.get .r10 = addr n) :
    At e t 14 s.mem ∧ t.regs = s.regs ∧ Cc.eval .e t.flags = decide (n = 0) := by
  rw [eq,op11,step_test_reg_reg .q .r10 .r10 h.live]
  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_⟩
  apply Bool.eq_iff_iff.mpr
  simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,trunc_q,v]
  rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn];rfl

theorem test (he : Entry m a) (ha : admitted e m a) (hi : i ≤ count m a)
    {s11 : Cpu} (b : Row e a m i s11 11) :
    ∃ u, Row e a m i u (if i = count m a then 151 else 20) ∧
      Path e m a s11 u [(e.base+addr 11,op11),(e.base+addr 14,op14)] [] := by
  have H11 := b.live
  obtain ⟨s14,e11⟩ : ∃ t, t = step op11 s11 := ⟨_,rfl⟩
  obtain ⟨H14,r14,fl⟩ := flags11 H11.self e11 (by have := he.bounds;omega : count m a-i < 2^64) b.rem
  rw [H11.memory] at H14
  obtain ⟨s20,e14⟩ : ∃ t, t = step op14 s14 := ⟨_,rfl⟩
  have flag : Cc.eval .e s14.flags = decide (i = count m a) := by
    rw [fl]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq];omega
  obtain ⟨H20,r20⟩ := jumpFar (j := 151) H14.self (loaded ha H14) .e 131 e14 _ flag (by decide)
    (by cases a.preset <;> decide)
  rw [H14.memory] at H20
  refine ⟨s20,⟨H20,?_,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp only [r20,r14,b.ptr,b.rem,b.root,b.sel,b.bits,b.out]
  intro _ _ run
  have run := prepend ha H14 (loaded ha H14) (enc14 _).1 (enc14 _).2 e14 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H11 (loaded ha H11) (enc11 _).1 (enc11 _).2 e11 rfl rfl rfl (items := []) rfl run
  exact run

structure ByteRow (e : Env) (a : Args) (m : Memory) (i j : Nat) (s : Cpu) (k : Nat) :
    Prop extends Row e a m i s k where
  lim : s.regs.get .rdi = addr (span a)
  num : s.regs.get .r11 = addr j

def spanLog (e : Env) := [(e.base+addr 97,op97),(e.base+addr 101,op101),(e.base+addr 105,op105),(e.base+addr 109,op109)]
def spanData (a : Args) : List DataAccess := [⟨false,addr (a.selector+24),8⟩]

theorem prepareSpan (he : Entry m a) (ha : admitted e m a)
    (hi : i < count m a) (hm : Matches m a i) {s97 : Cpu}
    (b : Row e a m i s97 97) :
    ∃ u, ByteRow e a m i 0 u 112 ∧ Path e m a s97 u (spanLog e) (spanData a) := by
  have H97 := b.live
  obtain ⟨s101,e97⟩ : ∃ t, t = step op97 s97 := ⟨_,rfl⟩
  have p : s97.regs.get .rsi + addr 24 = addr (a.selector+24) := by rw [b.sel,← BitVec.ofNat_add]
  obtain ⟨H101,v101,r101⟩ := read97 H97 e97 _ (u64At m (a.selector+24)) p
    (by have := he.selFit;unfold Fits at *;omega) (by rw [show e.cpu.mem.read = m from funext ha.2.2.memory])
  have acc97 : accessOf op97 s97 = spanData a := by
    unfold spanData
    rw [← p];simp [accessOf,dataAccesses,operandAccess,op97,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s105,e101⟩ : ∃ t, t = step op101 s101 := ⟨_,rfl⟩
  obtain ⟨H105,v105,r105⟩ := step101 H101 e101
  obtain ⟨s109,e105⟩ : ∃ t, t = step op105 s105 := ⟨_,rfl⟩
  obtain ⟨H109,v109,r109⟩ := step105 H105 e105
  obtain ⟨s112,e109⟩ : ∃ t, t = step op109 s109 := ⟨_,rfl⟩
  obtain ⟨H112,v112,r112⟩ := step109 H109 e109
  refine ⟨s112,⟨⟨H112,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [v112,r112,v109,r109,v105,r105,v101,r101,
    he.spanEq hi hm,b.ptr,b.rem,b.root,b.sel,b.bits,b.out] <;> rfl
  intro _ _ run
  have run := prepend ha H109 (loaded ha H109) (enc109 _).1 (enc109 _).2 e109 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H105 (loaded ha H105) (enc105 _).1 (enc105 _).2 e105 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H101 (loaded ha H101) (enc101 _).1 (enc101 _).2 e101 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H97 (loaded ha H97) (enc97 _).1 (enc97 _).2 e97 rfl rfl rfl acc97 run
  exact run
theorem compareSize {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op112 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .r11 = addr n) (y : s.regs.get .rdi = addr m) :
    At e b (i+(3)) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .ae b.flags = decide (m ≤ n) := by
  have hh : step op112 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r11) (s.regs.get .rdi) s.flags)).setRip (s.rip+addr (3)) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op112,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q] <;> rfl
  rw [hb,hh]

  refine ⟨h.same (len := 3) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  all_goals
    simp only [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subCF,uval_q,x,y,
      Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,
      beq_eq_false_iff_ne,beq_iff_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
  all_goals
    have hz : addr n - addr m = (0 : Val) ↔ n = m := by
      rw [show addr n - addr m = (0 : Val) ↔ addr n = addr m by bv_omega,← BitVec.toNat_inj,
        BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt hm]
    try simp only [ne_eq,hz]
    omega

end Lantern.X86_64.SeenSuperset
