import LanternProofs.X86_64.lantern_base64url.Steps
import LanternProofs.X86_64.SeenSuperset.Bounds

namespace Lantern.X86_64.SeenSuperset

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenSuperset Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def testLog (e : Env) := [(e.base+addr 112,op112),(e.base+addr 115,op115)]
theorem testByte (he : Entry m a) (ha : admitted e m a) (hi : i < count m a)
    (hm : Matches m a i) (hj : j ≤ span a)
    {s112 : Cpu} (b : ByteRow e a m i j s112 112) :
    ∃ t, ByteRow e a m i j t (if j < span a then 117 else 161) ∧ Path e m a s112 t (testLog e) [] := by
  have H112 := b.live
  have lim := he.limit hi hm
  obtain ⟨s115,e112⟩ : ∃ t, t = step op112 s112 := ⟨_,rfl⟩
  obtain ⟨H115,r115,_,flag⟩ := compareSize H112 e112 (by omega : j < 2^64)
    (by omega : span a < 2^64) b.num b.lim
  obtain ⟨s117,e115⟩ : ∃ t, t = step op115 s115 := ⟨_,rfl⟩
  obtain ⟨H117,r117⟩ := jumpTo (j := 161) ha H115 .ae 44 e115 _ flag
    (by decide) (by cases a.preset <;> decide)
  simp only [← Nat.not_lt,ite_not] at H117
  refine ⟨s117,⟨⟨H117,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩,?_⟩
  all_goals try solve | simp only [r117,r115,b.ptr,b.rem,b.sel,b.root,b.bits,b.out,b.num,b.lim]
  intro _ _ run
  have run := prepend ha H115 (loaded ha H115) (enc115 _).1 (enc115 _).2 e115 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H112 (loaded ha H112) (enc112 _).1 (enc112 _).2 e112 rfl rfl rfl (items := []) rfl run
  exact run

theorem read117 {s : Cpu} (h : s.ms = none) :
    X86.step op117 s =
      (s.setReg .q .rax ((s.mem.read (s.regs.get .r9 + s.regs.get .r11 + 64)).setWidth 64)).setRip (s.rip + 6) := by
  have h' := Lantern.Proofs.X86_64.lantern_base64url.step_movzx_d_b s h .rax { base := some .r9, index := some .r11, disp := 64 } 6 rfl
  rw [op117,h']
  simp [Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,BitVec.mul_one,Cpu.setReg,Cpu.setRip,Value.writeView_q]

theorem invert123 {s : Cpu} (h : s.ms = none) :
    X86.step op123 s =
      (s.setReg .d .rax (Value.trunc .d (~~~(s.getReg .d .rax)))).setRip (s.rip + 2) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op123,hlive,Op.lockIllegal,Cpu.readOperand,Cpu.writeOperand]
  <;> rfl

theorem test125 {s : Cpu} (h : s.ms = none) :
    X86.step op125 s =
      (s.undefBit.2.setFlags (Flags.logic .b (Value.trunc .b
        (s.mem.readSize .b (s.regs.get .rcx + s.regs.get .r11) &&& s.getReg .b .rax))
          s.undefBit.1 s.flags)).setRip (s.rip + 4) := by
  have hlive : s.stopped = false := by simp [Cpu.stopped,h]
  simp [X86.step,op125,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,
    Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,show Scale.s1.toVal = (1 : Val) from rfl,
    BitVec.mul_one,trunc_q] <;> rfl

theorem testZero (x y : BitVec 8) (f : Flags) (u : Bool) :
    Cc.eval .ne (Flags.logic .b (Value.trunc .b
      (x.setWidth 64 &&& (~~~(y.setWidth 64) &&& 255#64))) u f) = decide (x &&& ~~~y ≠ 0) := by
  have eq : (x.setWidth 64 &&& (~~~(y.setWidth 64) &&& 255#64)) =
      (x &&& ~~~y).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    by_cases h : k < 8
    · have ok : (255#64).getLsbD k = true := by
        exact (show ∀ i : Fin 8, (255#64).getLsbD i.val = true by decide) ⟨k,h⟩
      have ok' : (255#64)[k] = true := by simpa [hk] using ok
      simp [ok',h,hk]
    · simp [h,BitVec.getLsbD_of_ge x k (by omega)]
  rw [eq]
  generalize x &&& ~~~y = b
  have check : ∀ b : BitVec 8, (Value.trunc .b (Value.trunc .b (b.setWidth 64)) == 0) = decide (b = 0) := by decide
  change (!(Value.trunc .b (Value.trunc .b (b.setWidth 64)) == 0)) = _
  simp only [check,ne_eq,decide_not]

end Lantern.X86_64.SeenSuperset
