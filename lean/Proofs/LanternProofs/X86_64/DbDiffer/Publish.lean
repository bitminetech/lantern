import LanternProofs.X86_64.DbDiffer.Ops

namespace Lantern.X86_64.DbDiffer

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.DbDiffer Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s : Cpu}

def resultLog (e : Env) := (e.base+67,i67)::(e.base+70,i70)::(e.base+73,i73)::endLog e

theorem normalize (v : Val) :
    Value.writeView .d v (Value.zext .b (Value.trunc .b
      (Value.writeView .b v (if v = 0 then 0 else 1)))) = addr (flag v) := by
  by_cases eq : v = 0
  · subst v; rfl
  rw [ite_eq_right eq,flag,ite_eq_right eq]
  have low : Value.trunc .b (Value.writeView .b v 1) = 1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (Value.trunc .b ((v &&& ~~~Size.mask .b) ||| Value.trunc .b 1)).getLsbD i = _
    by_cases h : i < 8
    · have f : ∀ j : Fin 8, Size.b.mask[j.val]'(Nat.lt_trans j.isLt (by decide : 8 < 64)) = true := by decide
      simp [Value.trunc,hi,f ⟨i,h⟩]
    · have f : ∀ j : Fin 64, 8 ≤ j.val → Size.b.mask[j.val]'j.isLt = false ∧ (1#64)[j.val]'j.isLt = false := by decide
      obtain ⟨x,y⟩ := f ⟨i,hi⟩ (Nat.le_of_not_gt h)
      simp [Value.trunc,hi,x,y]
  rw [low]
  rfl

theorem publishFlag (he : Entry m a) (ha : admitted e m a)
    (h : At e s 67 e.cpu.mem) (v : Val) (val : s.regs.get .rax = v)
    (eq : flag v = ref m a) : Runs e a s (ref m a) (resultLog e) (exitData e a) := by
  obtain ⟨b,hb⟩ : ∃ b, b = step i67 s := ⟨_,rfl⟩
  have B : At e b 70 e.cpu.mem := by
    rw [hb,op67 h.live]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ => rfl) rfl rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step i70 b := ⟨_,rfl⟩
  have C : At e c 73 e.cpu.mem := by
    rw [hc,op70 B.live]
    refine B.same (len := 3) B.live rfl rfl ?_ rfl rfl
    intro g hg
    cases g <;> first | rfl | simp at hg
  obtain ⟨d,hd⟩ : ∃ d, d = step i73 c := ⟨_,rfl⟩
  have D : At e d 76 e.cpu.mem := by
    rw [hd,op73 C.live]
    refine C.same (len := 3) C.live rfl rfl ?_ rfl rfl
    intro g hg
    cases g <;> first | rfl | simp at hg
  have test : (if Cc.ne.eval b.flags then 1#64 else 0#64) = if v = 0 then 0 else 1 := by
    rw [hb,op67 h.live,val]
    change (if Cc.ne.eval (Flags.logic .q v _ s.flags) then _ else _) = _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q,Bool.not_eq_true,beq_eq_false_iff_ne]
    by_cases hz : v = 0#64 <;> simp [hz] <;> rfl
  have result : d.regs.get .rax = addr (ref m a) := by
    rw [hd,op73 C.live,hc,op70 B.live,test,← eq]
    have bv : b.regs.get .rax = v := by rw [hb,op67 h.live];exact val
    change Value.writeView .d (Value.writeView .b (b.regs.get .rax) (if v = 0 then 0 else 1)) (Value.zext .b
      (Value.trunc .b (Value.writeView .b (b.regs.get .rax) (if v = 0 then 0 else 1)))) = _
    rw [bv]
    exact normalize v
  have last := finish he ha _ D _ result
  have t2 := prepend ha C (loaded ha C) rfl (by decide) hd rfl rfl rfl (items := []) rfl last
  have t1 := prepend ha B (loaded ha B) rfl (by decide) hc rfl rfl rfl (items := []) rfl t2
  exact prepend ha h (loaded ha h) rfl (by decide) hb rfl rfl rfl (items := []) rfl t1

theorem cmpBranch (ha : admitted e m a) {i : Nat} (h : At e s i e.cpu.mem)
    (op : Instr) (dec : instrAt i = some op) (lim : i + op.len ≤ 82)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    (empty : accessOf op s = []) (x y : Nat)
    (stepEq : step op s =
      (s.setFlags (Flags.sub .q (addr x) (addr y) s.flags)).setRip (s.rip+3))
    (cc : Cc) (disp : Val) (off j : Nat) (bound : off < 82)
    (toOff : addr (i+3) + addr 2 + disp = addr off)
    (dec' : instrAt (i+3) = some ⟨.jcc cc disp,2⟩) (lim' : i+3+2 ≤ 82)
    (cond : j = if cc.eval (Flags.sub .q (addr x) (addr y) s.flags) then off else i+5)
    (log : Log) (acc : List DataAccess)
    (next : ∀ t, At e t j e.cpu.mem → t.regs = s.regs → Runs e a t (ref m a) log acc) :
    Runs e a s (ref m a) ((e.base+addr i,op)::(e.base+addr (i+3),⟨.jcc cc disp,2⟩)::log) acc := by
  obtain ⟨b,hb⟩ : ∃ b, b = step op s := ⟨_,rfl⟩
  have B : At e b (i+3) e.cpu.mem := by
    rw [hb,stepEq]
    exact h.same (len := 3) h.live rfl rfl (fun _ _ => rfl) rfl rfl
  obtain ⟨c,hc⟩ : ∃ c, c = step ⟨.jcc cc disp,2⟩ b := ⟨_,rfl⟩
  obtain ⟨C,regs⟩ := jump ha B cc disp off bound toOff hc
  have flags : b.flags = Flags.sub .q (addr x) (addr y) s.flags := by rw [hb,stepEq];rfl
  rw [flags,← cond] at C
  have last := next c C (regs.trans (by rw [hb,stepEq];rfl))
  have tail := prepend ha B (loaded ha B) dec' lim' hc rfl rfl rfl (items := []) rfl last
  exact prepend ha h (loaded ha h) dec lim hb nr nc nm empty tail

theorem below (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .b (Flags.sub .q (addr x) (addr y) f) = decide (x < y) := by
  simp only [ccBelow, BitVec.lt_def,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy]

theorem aboveEq (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) (f : Flags) :
    Cc.eval .ae (Flags.sub .q (addr x) (addr y) f) = decide (y ≤ x) := by
  change (!Cc.eval .b _) = _
  rw [below _ _ hx hy]
  by_cases h : x < y <;> simp [h] <;> omega

end Lantern.X86_64.DbDiffer
