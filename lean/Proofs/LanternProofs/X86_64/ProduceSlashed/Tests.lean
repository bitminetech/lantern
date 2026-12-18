import LanternProofs.X86_64.ProduceSlashed.Blocks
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

def Decided (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p : Nat) (z : Record) (rs : List Record) (l : Path) :=
  ∃ t, Core e a t (if hit a.key z then 103 else 79) p (z::rs) ∧ Travel e m a s t l

theorem Decided.prepend {l r : Path} (x : Travel e m a s b l) (y : Decided e m a b p z rs r) :
    Decided e m a s p z rs (l.join r) := by
  obtain ⟨t,c,tail⟩ := y
  exact ⟨t,c,x.join tail⟩

theorem wordEq {n v : Nat} (hn : n < 2^64) (hv : v < 2^64) :
    addr n = addr v ↔ n = v := by rw [← BitVec.toNat_inj,addrVal hn,addrVal hv]

def propPath (e : Env) (a : Args) (p : Nat) (z : Record) : Path :=
  ⟨[(e.base+addr 41,i16), (e.base+addr 44,i17), (e.base+addr 48,i18)] ++ (if hit a.key z then [] else [(e.base+addr 50,i19)]),
    [⟨false,addr a.index,8⟩,⟨false,addr (p+24),8⟩],[]⟩

def attPath (e : Env) (m : Memory) (a : Args) (p : Nat) (z : Record) : Path :=
  ⟨[(e.base+addr 58,i22), (e.base+addr 61,i23), (e.base+addr 64,i24)] ++ callPath e m a p z [(e.base+addr 72,i26), (e.base+addr 77,i27)],
    callData e m a p z [⟨false,addr a.out,8⟩],["lantern_produce_in_slashing"]⟩

theorem proposer (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Core e a s 41 p (z::rs)) (hk : z.kind = 5) :
    Decided e m a s p z rs (propPath e a p z) := by
  obtain ⟨H16,M,R16_rbx,R16_rbp,R16_r12,R16_r13⟩ := h
  let s16 := s
  obtain ⟨s17,E17⟩ : ∃ t, t = step i16 s16 := ⟨_,rfl⟩
  have L16 : (s16.regs.get .rbx) = addr a.index := by
    rw [R16_rbx] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A16 : accessOf i16 s16 = [⟨false,addr a.index,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L16
  have Q16 : s16.mem.readSize .q (s16.regs.get .rbx) = addr a.key.toNat := by
    rw [L16,H16.memory,M.word ha he (he.index),he.indexEq]
  have F17 := prepend ha H16.live H16.pc (loaded ha H16 M) (op := i16) rfl (by decide)
    E17 rfl rfl rfl A16 (heightAt H16.sp (by decide))
  obtain ⟨H17,V17,K17⟩ := i16Write H16 E17
  rw [Q16] at V17
  obtain ⟨s18,E18⟩ : ∃ t, t = step i17 s17 := ⟨_,rfl⟩
  have L17 : (s17.regs.get .rbp + 24) = addr (p+24) := by
    rw [K17 .rbp (by decide),R16_rbp] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A17 : accessOf i17 s17 = [⟨false,addr (p+24),8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L17
  have Q17 : s17.mem.readSize .q (s17.regs.get .rbp + 24) = addr z.proposer.toNat := by
    rw [L17,H17.memory,M.word ha he (cur.proposer he hk),(cur.head.proposer hk).2]
  have F18 := prepend ha H17.live H17.pc (loaded ha H17 M) (op := i17) rfl (by decide)
    E18 rfl rfl rfl A17 (heightAt H17.sp (by decide))
  obtain ⟨H18,D18,K18⟩ := i17Write H17 E18
  have eq : addr z.proposer.toNat = addr a.key.toNat ↔ z.proposer = a.key := by
    rw [wordEq z.proposer.toNat_lt a.key.toNat_lt,UInt64.toNat_inj]
  unfold Decided propPath
  by_cases b : z.proposer = a.key
  · have ht : hit a.key z = true := by simp [hit,hk,b]
    rw [ht]
    obtain ⟨s19,E19⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
    have F19 := prepend ha H18.live H18.pc (loaded ha H18 M) (op := i18) rfl (by decide)
      E19 rfl rfl rfl (items := []) rfl (heightAt H18.sp (by decide))
    have flag18 : Cc.eval .e s18.flags = true := by
      rw [D18,Q17,V17,cc_eq];simp only [eq,b];decide
    obtain ⟨H19,K19,_⟩ := jump18 ha H18 M E19 true flag18
    refine ⟨s19,⟨H19.current,H19.memory.symm ▸ M,?_,?_,?_,?_⟩,?_⟩
    · rw [K19,K18,K17 .rbx (by decide),R16_rbx]
    · rw [K19,K18,K17 .rbp (by decide),R16_rbp]
    · rw [K19,K18,K17 .r12 (by decide),R16_r12]
    · rw [K19,K18,K17 .r13 (by decide),R16_r13]
    intro tr xs names tail
    exact (F17 (F18 (F19 tail)))
  · have ht : hit a.key z = false := by simp [hit,hk,b]
    rw [ht]
    obtain ⟨s19,E19⟩ : ∃ t, t = step i18 s18 := ⟨_,rfl⟩
    have F19 := prepend ha H18.live H18.pc (loaded ha H18 M) (op := i18) rfl (by decide)
      E19 rfl rfl rfl (items := []) rfl (heightAt H18.sp (by decide))
    have flag18 : Cc.eval .e s18.flags = false := by
      rw [D18,Q17,V17,cc_eq];simp only [eq,b];decide
    obtain ⟨H19,K19,_⟩ := jump18 ha H18 M E19 false flag18
    obtain ⟨s20,E20⟩ : ∃ t, t = step i19 s19 := ⟨_,rfl⟩
    have F20 := prepend ha H19.live H19.pc (loaded ha H19 M) (op := i19) rfl (by decide)
      E20 rfl rfl rfl (items := []) rfl (heightAt H19.sp (by decide))
    obtain ⟨H20,K20⟩ := jump19 ha H19 M E20
    refine ⟨s20,⟨H20.current,H20.memory.symm ▸ M,?_,?_,?_,?_⟩,?_⟩
    · rw [K20,K19,K18,K17 .rbx (by decide),R16_rbx]
    · rw [K20,K19,K18,K17 .rbp (by decide),R16_rbp]
    · rw [K20,K19,K18,K17 .r12 (by decide),R16_r12]
    · rw [K20,K19,K18,K17 .r13 (by decide),R16_r13]
    intro tr xs names tail
    exact (F17 (F18 (F19 (F20 tail))))

theorem attester (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p (z::rs))
    (h : Core e a s 58 p (z::rs)) (hk : z.kind = 6) :
    Decided e m a s p z rs (attPath e m a p z) := by
  obtain ⟨H22,M,R22_rbx,R22_rbp,R22_r12,R22_r13⟩ := h
  let s22 := s
  obtain ⟨s23,E23⟩ : ∃ t, t = step i22 s22 := ⟨_,rfl⟩
  have F23 := prepend ha H22.live H22.pc (loaded ha H22 M) (op := i22) rfl (by decide)
    E23 rfl rfl rfl (items := []) rfl (heightAt H22.sp (by decide))
  obtain ⟨H23,V23,K23⟩ := i22Write H22 E23
  rw [R22_rbx] at V23
  obtain ⟨s24,E24⟩ : ∃ t, t = step i23 s23 := ⟨_,rfl⟩
  have F24 := prepend ha H23.live H23.pc (loaded ha H23 M) (op := i23) rfl (by decide)
    E24 rfl rfl rfl (items := []) rfl (heightAt H23.sp (by decide))
  obtain ⟨H24,V24,K24⟩ := i23Write H23 E24
  rw [K23 .rbp (by decide),R22_rbp] at V24
  obtain ⟨s25,E25⟩ : ∃ t, t = step i24 s24 := ⟨_,rfl⟩
  have F25 := prepend ha H24.live H24.pc (loaded ha H24 M) (op := i24) rfl (by decide)
    E25 rfl rfl rfl (items := []) rfl (heightAt H24.sp (by decide))
  obtain ⟨H25,V25,K25⟩ := i24Write H24 E25
  rw [K24 .r13 (by decide),K23 .r13 (by decide),R22_r13] at V25
  obtain ⟨s26,H26,N,K26,Q26,F26⟩ := invoke ha he cur hk H25 M
    (by rw [K25 .rdi (by decide),K24 .rdi (by decide),V23])
    (by rw [K25 .rsi (by decide),V24])
    (by rw [V25])
  obtain ⟨s27,E27⟩ : ∃ t, t = step i26 s26 := ⟨_,rfl⟩
  have L26 : (s26.regs.get .r13) = addr a.out := by
    rw [K26 .r13 (by simp [sysvCalleeSaved]),K25 .r13 (by decide),K24 .r13 (by decide),K23 .r13 (by decide),R22_r13] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A26 : accessOf i26 s26 = [⟨false,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i26,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L26
  have F27 := prepend ha H26.live H26.pc (loaded ha H26 N) (op := i26) rfl (by decide)
    E27 rfl rfl rfl A26 (heightAt H26.sp (by decide))
  obtain ⟨H27,D27,K27⟩ := i26Write H26 E27
  obtain ⟨s28,E28⟩ : ∃ t, t = step i27 s27 := ⟨_,rfl⟩
  have F28 := prepend ha H27.live H27.pc (loaded ha H27 N) (op := i27) rfl (by decide)
    E28 rfl rfl rfl (items := []) rfl (heightAt H27.sp (by decide))
  have flag27 : Cc.eval .ne s27.flags = (hit a.key z) := by
    rw [D27,L26,Q26,unequal];cases hit a.key z <;> decide
  obtain ⟨H28,K28,_⟩ := jump27 ha H27 N E28 (hit a.key z) flag27
  unfold Decided
  refine ⟨s28,⟨H28.current,H28.memory.symm ▸ N,?_,?_,?_,?_⟩,?_⟩
  · rw [K28,K27,K26 .rbx (by simp [sysvCalleeSaved]),K25 .rbx (by decide),K24 .rbx (by decide),K23 .rbx (by decide),R22_rbx]
  · rw [K28,K27,K26 .rbp (by simp [sysvCalleeSaved]),K25 .rbp (by decide),K24 .rbp (by decide),K23 .rbp (by decide),R22_rbp]
  · rw [K28,K27,K26 .r12 (by simp [sysvCalleeSaved]),K25 .r12 (by decide),K24 .r12 (by decide),K23 .r12 (by decide),R22_r12]
  · rw [K28,K27,K26 .r13 (by simp [sysvCalleeSaved]),K25 .r13 (by decide),K24 .r13 (by decide),K23 .r13 (by decide),R22_r13]
  intro tr xs names tail
  have w := (F23 (F24 (F25 (F26 (F27 (F28 tail))))))
  simpa only [attPath,callPath,callData,List.append_assoc,List.cons_append,List.nil_append] using w

end Lantern.X86_64.ProduceSlashed
