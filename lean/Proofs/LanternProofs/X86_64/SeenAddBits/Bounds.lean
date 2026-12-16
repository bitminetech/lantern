import LanternProofs.X86_64.SeenAddBits.Copy

namespace Lantern.X86_64.SeenAddBits

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenAddBits Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

structure Cursor (e : Env) (m : Memory) (a : Args) (i : Nat) (s : Cpu) (k : Nat) : Prop where
  live : At e s k s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  progress : Filled m a s.mem.read i
  ptr : s.regs.get .r9 = addr (dest m a)
  num : s.regs.get .r10 = addr i
  lim : s.regs.get .r11 = addr (span a)
  bits : s.regs.get .rcx = addr a.bits

def spanLog (e : Env) := [(e.base+addr 89,op89),(e.base+addr 93,op93),(e.base+addr 97,op97)]

theorem prepareSpan (he : Entry m a) (ha : admitted e m a) {s89 : Cpu}
    (b : Moving e m a s89 89 64) (v : s89.regs.get .r11 = addr (u64At m (a.selector+24))) :
    ∃ u, Cursor e m a 0 u 100 ∧ Path e m a s89 u (spanLog e) [] := by
  have H89 := b.live
  obtain ⟨s93,e89⟩ : ∃ t, t = step op89 s89 := ⟨_,rfl⟩
  obtain ⟨H93,v93,r93⟩ := step89 H89 e89
  obtain ⟨s97,e93⟩ : ∃ t, t = step op93 s93 := ⟨_,rfl⟩
  obtain ⟨H97,v97,r97⟩ := step93 H93 e93
  obtain ⟨s100,e97⟩ : ∃ t, t = step op97 s97 := ⟨_,rfl⟩
  obtain ⟨H100,v100,r100⟩ := step97 H97 e97

  refine ⟨s100,⟨H100.self,by rw [H100.memory];exact b.code,by rw [H100.memory];exact ⟨b.copy,by intros;omega⟩,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [v100,r100,v97,r97,v93,r93,
    v,he.spanEq,b.ptr,b.bits] <;> rfl
  intro _ _ run
  have run := prepend ha H97 (by rw [H97.memory];exact b.code) (enc97 _).1 (enc97 _).2 e97 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H93 (by rw [H93.memory];exact b.code) (enc93 _).1 (enc93 _).2 e93 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H89 b.code (enc89 _).1 (enc89 _).2 e89 rfl rfl rfl (items := []) rfl run
  exact run
theorem compareSize {e : Env} {s b : Cpu} {mem : Mem} {i : Nat}
    (h : At e s i mem) (hb : b = step op102 s) {n m : Nat} (hn : n < 2^64) (hm : m < 2^64)
    (x : s.regs.get .r10 = addr n) (y : s.regs.get .r11 = addr m) :
    At e b (i+(3)) mem ∧ b.regs = s.regs ∧
    Cc.eval .a b.flags = decide (m < n) ∧ Cc.eval .ae b.flags = decide (m ≤ n) := by
  have hh : step op102 s =
      (s.setFlags (Flags.sub .q (s.regs.get .r10) (s.regs.get .r11) s.flags)).setRip (s.rip+addr (3)) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op102,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,trunc_q] <;> rfl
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


def testLog (e : Env) := [(e.base+addr 100,op100),(e.base+addr 102,op102),(e.base+addr 105,op105)]
theorem testByte (he : Entry m a) (ha : admitted e m a) (hi : i < 256)
    {s100 : Cpu} (b : Cursor e m a i s100 100) :
    ∃ t, Cursor e m a i t (if i < span a then 107 else 112) ∧ t.regs.get .rax = 0 ∧
      Path e m a s100 t (testLog e) [] := by
  have H100 := b.live
  have lim : span a < 2^64 := by have := he.limit;unfold span;omega
  obtain ⟨s102,e100⟩ : ∃ t, t = step op100 s100 := ⟨_,rfl⟩
  obtain ⟨H102,v102,r102⟩ := step100 H100 e100
  obtain ⟨s105,e102⟩ : ∃ t, t = step op102 s102 := ⟨_,rfl⟩
  obtain ⟨H105,r105,_,flag⟩ := compareSize H102 e102 (by omega : i < 2^64) lim
    ((r102 _ (by decide)).trans b.num) ((r102 _ (by decide)).trans b.lim)
  obtain ⟨s107,e105⟩ : ∃ t, t = step op105 s105 := ⟨_,rfl⟩
  obtain ⟨H107,r107⟩ := jump (j := 112) H105.self (by rw [H105.memory];exact b.code) .ae 5 e105 _ flag
    (by decide) (by cases a.preset <;> decide)
  rw [H105.memory] at H107
  simp only [← Nat.not_lt,ite_not] at H107
  refine ⟨s107,⟨H107.self,by rw [H107.memory];exact b.code,by rw [H107.memory];exact b.progress,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r107,r105,r102,v102,b.ptr,b.num,b.lim,b.bits]
  intro _ _ run
  have run := prepend ha H105 (by rw [H105.memory];exact b.code) (enc105 _).1 (enc105 _).2 e105 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H102 (by rw [H102.memory];exact b.code) (enc102 _).1 (enc102 _).2 e102 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H100 b.code (enc100 _).1 (enc100 _).2 e100 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenAddBits
