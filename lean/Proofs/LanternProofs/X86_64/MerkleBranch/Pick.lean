import LanternProofs.X86_64.MerkleBranch.Branch

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def choose (e : Env) (idx : Nat) := [entry e 35 i35,entry e 38 i38,entry e 44 i44,entry e 47 i47,entry e 50 i50,entry e 57 i57] ++
  (if idx%2 = 0 then [] else [entry e 59 i59,entry e 62 i62])

def lptr (idx cur p : Nat) := if idx%2 = 0 then cur else p
def rptr (idx cur p : Nat) := if idx%2 = 0 then p else cur

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}
theorem pick (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx (n+1) cur v) :
    ∃ t, Ready e a t 65 ∧ Segment e s t (choose e idx) [] ∧ t.mem = s.mem ∧
      t.regs.get .rdi = addr (lptr idx cur p) ∧ t.regs.get .rsi = addr (rptr idx cur p) ∧ Keep s t := by
  have nz : s.regs.get .rbp ≠ 0 := by
    rw [h.depth]
    have fit := he.branchFit
    have := h.range
    unfold Fits at fit
    intro z
    have zero := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n+1 < 2^64)] at zero
    exact Nat.succ_ne_zero n zero
  obtain ⟨s44,h44,p35,m35,r35⟩ := branch35 ha h.ready False (iff_false_intro nz)
  change Ready e a s44 44 at h44
  generalize st44 : step i44 s44 = s47
  obtain ⟨pc44,l44,fp44,df44,m44,x44,r44⟩ := exec44 h44.live st44.symm
  have p44 := single ha h44 i44 rfl (by decide) (by decide) st44.symm (xs := []) (rfl)
  have h47 : Ready e a s47 47 := h44.move pc44 l44 fp44 df44 m44 .rdi r44 ((r44 _ (by decide)).trans h44.slot)
  generalize st47 : step i47 s47 = s50
  obtain ⟨pc47,l47,fp47,df47,m47,x47,r47⟩ := exec47 h47.live st47.symm
  have p47 := single ha h47 i47 rfl (by decide) (by decide) st47.symm (xs := []) (rfl)
  have h50 : Ready e a s50 50 := h47.move pc47 l47 fp47 df47 m47 .rsi r47 ((r47 _ (by decide)).trans h47.slot)
  obtain ⟨u,hu,p50,m50,r50⟩ := branch50 ha h50 (idx%2=0) (by
    rw [r47 _ (by decide),r44 _ (by decide),r35,h.index]
    exact flagZero idx)
  have path := ((p35.join p44).join p47).join p50
  have mem : u.mem = s.mem := by rw [m50,m47,m44,m35]
  have keep : Keep s u := by
    unfold Keep;rw [r50]
    exact (show Keep s s44 from fun g _ => by rw [r35]).update .rdi (by simp [sysvCalleeSaved]) r44
      |>.update .rsi (by simp [sysvCalleeSaved]) r47
  by_cases even : idx%2 = 0
  · rw [ite_eq_left even] at hu
    rw [choose,lptr,rptr,ite_eq_left even,ite_eq_left even,ite_eq_left even]
    refine ⟨u,hu,path,mem,?_,?_,keep⟩
    · rw [r50,r47 _ (by decide),x44,r35,h.node]
    · rw [r50,x47,r44 _ (by decide),r35,h.branch]
  rw [ite_eq_right even] at hu
  let s59 := u
  have h59 : Ready e a s59 59 := hu
  generalize st59 : step i59 s59 = s62
  obtain ⟨pc59,l59,fp59,df59,m59,x59,r59⟩ := exec59 h59.live st59.symm
  have p59 := single ha h59 i59 rfl (by decide) (by decide) st59.symm (xs := []) (rfl)
  have h62 : Ready e a s62 62 := h59.move pc59 l59 fp59 df59 m59 .rdi r59 ((r59 _ (by decide)).trans h59.slot)
  generalize st62 : step i62 s62 = s65
  obtain ⟨pc62,l62,fp62,df62,m62,x62,r62⟩ := exec62 h62.live st62.symm
  have p62 := single ha h62 i62 rfl (by decide) (by decide) st62.symm (xs := []) (rfl)
  have h65 : Ready e a s65 65 := h62.move pc62 l62 fp62 df62 m62 .rsi r62 ((r62 _ (by decide)).trans h62.slot)
  rw [choose,lptr,rptr,ite_eq_right even,ite_eq_right even,ite_eq_right even]
  refine ⟨_,h65,(path.join p59).join p62,?_,?_,?_,
    keep.update .rdi (by simp [sysvCalleeSaved]) r59 |>.update .rsi (by simp [sysvCalleeSaved]) r62⟩
  · rw [m62,m59];exact mem
  · rw [r62 _ (by decide),x59];exact (keep .rbx (by simp [sysvCalleeSaved])).trans h.branch
  · rw [x62,r59 _ (by decide)];exact (keep .r15 (by simp [sysvCalleeSaved])).trans h.node

end Lantern.X86_64.MerkleBranch
