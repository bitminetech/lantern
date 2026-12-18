import LanternProofs.X86_64.MerkleRoot.Branch

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def choose (e : Env) (n idx : Nat) := [entry e 80 i80,entry e 83 i83,entry e 91 i91,entry e 94 i94] ++
  (if n = 0 then [] else [entry e 96 i96,entry e 99 i99,entry e 106 i106] ++ (if idx%2 = 0 then [] else [entry e 108 i108,entry e 111 i111]))

variable {idx cur : Nat} {v : Reference.MerkleRoot.Root}
theorem pick (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx n cur v) :
    ∃ t, Ready e a t 114 ∧ Segment e s t (choose e n idx) [] ∧ t.mem = s.mem ∧
      t.regs.get .rdi = addr (lptr n idx cur p) ∧ t.regs.get .rsi = addr (rptr a (low e+168) n idx cur p) ∧ Keep s t := by
  let s80 := s
  have h80 := h.ready
  generalize st80 : step i80 s80 = s83
  obtain ⟨pc80,l80,fp80,df80,m80,x80,r80⟩ := exec80 h80.live st80.symm
  have p80 := single ha h80 i80 rfl (by decide) (by decide) st80.symm (xs := []) (rfl)
  have h83 : Ready e a s83 83 := h80.move pc80 l80 fp80 df80 m80 .rdi r80 ((r80 _ (by decide)).trans h80.slot)
  generalize st83 : step i83 s83 = s91
  obtain ⟨pc83,l83,fp83,df83,m83,x83,r83⟩ := exec83 h83.live st83.symm
  have p83 := single ha h83 i83 rfl (by decide) (by decide) st83.symm (xs := []) (rfl)
  have h91 : Ready e a s91 91 := h83.move pc83 l83 fp83 df83 m83 .rsi r83 ((r83 _ (by decide)).trans h83.slot)
  obtain ⟨s96,h96,p91,m91,r91⟩ := branch91 ha h91 (n=0) (by
    rw [r83 _ (by decide),r80 _ (by decide),h.depth]
    have := he.levels
    have := h.range
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)]
    rfl)
  have front := (p80.join p83).join p91
  have keep0 : Keep s s96 := by
    unfold Keep;rw [r91]
    exact (show Keep s s80 from fun _ _ => rfl).update .rdi (by simp [sysvCalleeSaved]) r80
      |>.update .rsi (by simp [sysvCalleeSaved]) r83
  have first : s96.regs.get .rdi = addr cur := by rw [r91,r83 _ (by decide),x80,h.node]
  have same : s96.mem = s.mem := by rw [m91,m83,m80]
  by_cases done : n = 0
  · rw [ite_eq_left done] at h96
    simp only [choose,lptr,rptr,ite_eq_left done,List.append_nil]
    refine ⟨_,h96,front,same,first,?_,keep0⟩
    rw [r91,x83,h83.slot]
    exact (BitVec.ofNat_add (low e+8) 160).symm
  rw [ite_eq_right done] at h96
  generalize st96 : step i96 s96 = s99
  obtain ⟨pc96,l96,fp96,df96,m96,x96,r96⟩ := exec96 h96.live st96.symm
  have p96 := single ha h96 i96 rfl (by decide) (by decide) st96.symm (xs := []) (rfl)
  have h99 : Ready e a s99 99 := h96.move pc96 l96 fp96 df96 m96 .rsi r96 ((r96 _ (by decide)).trans h96.slot)
  obtain ⟨u,hu,p99,m99,r99⟩ := branch99 ha h99 (idx%2=0) (by
    rw [r96 _ (by decide),keep0 .r12 (by simp [sysvCalleeSaved]),h.index]
    exact flagZero idx)
  have path := (front.join p96).join p99
  have mem : u.mem = s.mem := by rw [m99,m96,same]
  have keep : Keep s u := by
    unfold Keep;rw [r99]
    exact keep0.update .rsi (by simp [sysvCalleeSaved]) r96
  by_cases even : idx%2 = 0
  · rw [ite_eq_left even] at hu
    simp only [choose,lptr,rptr,ite_eq_right done,ite_eq_left even,List.append_nil]
    refine ⟨u,hu,path,mem,?_,?_,keep⟩
    · rw [r99,r96 _ (by decide),first]
    · rw [r99,x96,keep0 .r13 (by simp [sysvCalleeSaved]),h.root]
  rw [ite_eq_right even] at hu
  let s108 := u
  have h108 : Ready e a s108 108 := hu
  generalize st108 : step i108 s108 = s111
  obtain ⟨pc108,l108,fp108,df108,m108,x108,r108⟩ := exec108 h108.live st108.symm
  have p108 := single ha h108 i108 rfl (by decide) (by decide) st108.symm (xs := []) (rfl)
  have h111 : Ready e a s111 111 := h108.move pc108 l108 fp108 df108 m108 .rdi r108 ((r108 _ (by decide)).trans h108.slot)
  generalize st111 : step i111 s111 = s114
  obtain ⟨pc111,l111,fp111,df111,m111,x111,r111⟩ := exec111 h111.live st111.symm
  have p111 := single ha h111 i111 rfl (by decide) (by decide) st111.symm (xs := []) (rfl)
  have h114 : Ready e a s114 114 := h111.move pc111 l111 fp111 df111 m111 .rsi r111 ((r111 _ (by decide)).trans h111.slot)
  simp only [choose,lptr,rptr,ite_eq_right done,ite_eq_right even]
  refine ⟨_,h114,(path.join p108).join p111,?_,?_,?_,
    keep.update .rdi (by simp [sysvCalleeSaved]) r108 |>.update .rsi (by simp [sysvCalleeSaved]) r111⟩
  · rw [m111,m108];exact mem
  · rw [r111 _ (by decide),x108];exact (keep .rbx (by simp [sysvCalleeSaved])).trans h.branch
  · rw [x111,r108 _ (by decide)];exact (keep .r15 (by simp [sysvCalleeSaved])).trans h.node

end Lantern.X86_64.MerkleRoot
