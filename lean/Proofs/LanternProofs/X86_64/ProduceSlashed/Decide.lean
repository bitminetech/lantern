import LanternProofs.X86_64.ProduceSlashed.Tests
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

def firstPath (e : Env) (p : Nat) : Path :=
  ⟨[(e.base+addr 26,i11), (e.base+addr 29,i12), (e.base+addr 31,i13), (e.base+addr 35,i14), (e.base+addr 39,i15)],[⟨false,addr p,8⟩],[]⟩

def secondPath (e : Env) : Path := ⟨[(e.base+addr 52,i20), (e.base+addr 56,i21)],[],[]⟩

def testPath (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) : Path :=
  (firstPath e p).join (if z.kind = 5 then propPath e a p z else
    if z.kind = 6 then (secondPath e).join (attPath e m a p z) else secondPath e)

theorem second (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Core e a s 52 p (z::rs)) (hk : z.kind ≠ 5) (kind : s.regs.get .rax = addr z.kind) :
    Decided e m a s p z rs
      (if z.kind = 6 then (secondPath e).join (attPath e m a p z) else secondPath e) := by
  obtain ⟨H20,M,R20_rbx,R20_rbp,R20_r12,R20_r13⟩ := h
  let s20 := s
  obtain ⟨s21,E21⟩ : ∃ t, t = step i20 s20 := ⟨_,rfl⟩
  have F21 := prepend ha H20.live H20.pc (loaded ha H20 M) (op := i20) rfl (by decide)
    E21 rfl rfl rfl (items := []) rfl (heightAt H20.sp (by decide))
  obtain ⟨H21,D21,K21⟩ := i20Write H20 E21
  have six : addr z.kind = 6#64 ↔ z.kind = 6 := wordEq cur.valueBound.1 (by decide)
  by_cases h6 : z.kind = 6
  · rw [ite_eq_left h6]
    obtain ⟨s22,E22⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
    have F22 := prepend ha H21.live H21.pc (loaded ha H21 M) (op := i21) rfl (by decide)
      E22 rfl rfl rfl (items := []) rfl (heightAt H21.sp (by decide))
    have flag21 : Cc.eval .ne s21.flags = false := by
      rw [D21,kind,unequal];simp [six,h6]
    obtain ⟨H22,K22,_⟩ := jump21 ha H21 M E22 false flag21
    have c22 : Core e a s22 58 p (z::rs) := by
      refine ⟨H22.current,H22.memory.symm ▸ M,?_,?_,?_,?_⟩
      · rw [K22,K21,R20_rbx]
      · rw [K22,K21,R20_rbp]
      · rw [K22,K21,R20_r12]
      · rw [K22,K21,R20_r13]
    have w : Travel e m a s s22 (secondPath e) := by
      intro tr xs names tail
      exact (F21 (F22 tail))
    exact Decided.prepend w (attester ha he cur c22 h6)
  rw [ite_eq_right h6]
  unfold Decided
  rw [show hit a.key z = false by simp [hit,hk,h6]]
  obtain ⟨s22,E22⟩ : ∃ t, t = step i21 s21 := ⟨_,rfl⟩
  have F22 := prepend ha H21.live H21.pc (loaded ha H21 M) (op := i21) rfl (by decide)
    E22 rfl rfl rfl (items := []) rfl (heightAt H21.sp (by decide))
  have flag21 : Cc.eval .ne s21.flags = true := by
    rw [D21,kind,unequal];simp [six,h6]
  obtain ⟨H22,K22,_⟩ := jump21 ha H21 M E22 true flag21
  refine ⟨s22,⟨H22.current,H22.memory.symm ▸ M,?_,?_,?_,?_⟩,?_⟩
  · rw [K22,K21,R20_rbx]
  · rw [K22,K21,R20_rbp]
  · rw [K22,K21,R20_r12]
  · rw [K22,K21,R20_r13]
  intro tr xs names tail
  exact (F21 (F22 tail))

theorem test (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Core e a s 26 p (z::rs)) :
    Decided e m a s p z rs (testPath e m a p z) := by
  obtain ⟨H11,M,R11_rbx,R11_rbp,R11_r12,R11_r13⟩ := h
  let s11 := s
  have nz : addr (used (z::rs)) ≠ 0#64 := by
    have b := cur.small he
    have := cur.positive
    exact mt (wordEq (n := used (z::rs)) (v := 0) (by omega) (by decide)).mp (by omega)
  obtain ⟨s12,E12⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have F12 := prepend ha H11.live H11.pc (loaded ha H11 M) (op := i11) rfl (by decide)
    E12 rfl rfl rfl (items := []) rfl (heightAt H11.sp (by decide))
  obtain ⟨H12,D12,K12⟩ := i11Write H11 E12
  obtain ⟨s13,E13⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have F13 := prepend ha H12.live H12.pc (loaded ha H12 M) (op := i12) rfl (by decide)
    E13 rfl rfl rfl (items := []) rfl (heightAt H12.sp (by decide))
  have flag12 : Cc.eval .e s12.flags = false := by
    rw [D12,R11_r12,testZero];simp [nz]
  obtain ⟨H13,K13,_⟩ := jump12 ha H12 M E13 false flag12
  obtain ⟨s14,E14⟩ : ∃ t, t = step i13 s13 := ⟨_,rfl⟩
  have L13 : (s13.regs.get .rbp) = addr p := by
    rw [K13,K12,R11_rbp] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A13 : accessOf i13 s13 = [⟨false,addr p,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i13,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L13
  have Q13 : s13.mem.readSize .q (s13.regs.get .rbp) = addr z.kind := by
    rw [L13,H13.memory,M.word ha he (cur.kind he),cur.head.kind]
  have F14 := prepend ha H13.live H13.pc (loaded ha H13 M) (op := i13) rfl (by decide)
    E14 rfl rfl rfl A13 (heightAt H13.sp (by decide))
  obtain ⟨H14,V14,K14⟩ := i13Write H13 E14
  rw [Q13] at V14
  obtain ⟨s15,E15⟩ : ∃ t, t = step i14 s14 := ⟨_,rfl⟩
  have F15 := prepend ha H14.live H14.pc (loaded ha H14 M) (op := i14) rfl (by decide)
    E15 rfl rfl rfl (items := []) rfl (heightAt H14.sp (by decide))
  obtain ⟨H15,D15,K15⟩ := i14Write H14 E15
  have five : addr z.kind = 5#64 ↔ z.kind = 5 := wordEq cur.valueBound.1 (by decide)
  unfold testPath
  by_cases hk : z.kind = 5
  · rw [ite_eq_left hk]
    obtain ⟨s16,E16⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
    have F16 := prepend ha H15.live H15.pc (loaded ha H15 M) (op := i15) rfl (by decide)
      E16 rfl rfl rfl (items := []) rfl (heightAt H15.sp (by decide))
    have flag15 : Cc.eval .ne s15.flags = false := by
      rw [D15,V14,unequal];simp [five,hk]
    obtain ⟨H16,K16,_⟩ := jump15 ha H15 M E16 false flag15
    have c16 : Core e a s16 41 p (z::rs) := by
      refine ⟨H16.current,H16.memory.symm ▸ M,?_,?_,?_,?_⟩
      · rw [K16,K15,K14 .rbx (by decide),K13,K12,R11_rbx]
      · rw [K16,K15,K14 .rbp (by decide),K13,K12,R11_rbp]
      · rw [K16,K15,K14 .r12 (by decide),K13,K12,R11_r12]
      · rw [K16,K15,K14 .r13 (by decide),K13,K12,R11_r13]
    have w : Travel e m a s s16 (firstPath e p) := by
      intro tr xs names tail
      exact (F12 (F13 (F14 (F15 (F16 tail)))))
    exact Decided.prepend w (proposer ha he cur c16 hk)
  · rw [ite_eq_right hk]
    obtain ⟨s16,E16⟩ : ∃ t, t = step i15 s15 := ⟨_,rfl⟩
    have F16 := prepend ha H15.live H15.pc (loaded ha H15 M) (op := i15) rfl (by decide)
      E16 rfl rfl rfl (items := []) rfl (heightAt H15.sp (by decide))
    have flag15 : Cc.eval .ne s15.flags = true := by
      rw [D15,V14,unequal];simp [five,hk]
    obtain ⟨H16,K16,_⟩ := jump15 ha H15 M E16 true flag15
    have c16 : Core e a s16 52 p (z::rs) := by
      refine ⟨H16.current,H16.memory.symm ▸ M,?_,?_,?_,?_⟩
      · rw [K16,K15,K14 .rbx (by decide),K13,K12,R11_rbx]
      · rw [K16,K15,K14 .rbp (by decide),K13,K12,R11_rbp]
      · rw [K16,K15,K14 .r12 (by decide),K13,K12,R11_r12]
      · rw [K16,K15,K14 .r13 (by decide),K13,K12,R11_r13]
    have w : Travel e m a s s16 (firstPath e p) := by
      intro tr xs names tail
      exact (F12 (F13 (F14 (F15 (F16 tail)))))
    exact Decided.prepend w (second ha he cur c16 hk (by rw [K16,K15,V14]))

end Lantern.X86_64.ProduceSlashed
