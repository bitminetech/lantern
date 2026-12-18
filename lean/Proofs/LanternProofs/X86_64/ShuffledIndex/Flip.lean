import LanternProofs.X86_64.ShuffledIndex.Pivot
import LanternProofs.X86_64.ShuffledIndex.Scalar5

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {x j : Nat}
def flipLog (e : Env) := [entry e 138 i138,entry e 142 i142,entry e 145 i145,entry e 148 i148,entry e 151 i151,entry e 154 i154]
theorem flip (ha : admitted e m a) (h : Round e m a s 138 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (bound : n ≤ 2^40) (hp : p < n)
    (pivot : s.regs.get .rdx = addr p) :
    ∃ t, Round e m a t 158 x j ∧ Segment e s t (flipLog e) [] ∧
      t.regs.get .r13 = addr (candidate x n p) := by
  let s138 := s
  have h138 : Ready e a s138 138 := h.toReady
  generalize st138 : X86.step i138 s138 = s142
  obtain ⟨pc138,l138,fp138,df138,m138,x138,r138⟩ := exec138 h138.live st138.symm
  have p138 := single ha h138 i138 rfl (by decide) (by decide) st138.symm (xs := []) (rfl)
  have h142 : Ready e a s142 142 := h138.move pc138 l138 fp138 df138 m138 .r13 r138 ((r138 _ (by decide)).trans h138.slot)
  generalize st142 : X86.step i142 s142 = s145
  obtain ⟨pc142,l142,fp142,df142,m142,x142,r142⟩ := exec142 h142.live st142.symm
  have p142 := single ha h142 i142 rfl (by decide) (by decide) st142.symm (xs := []) (rfl)
  have h145 : Ready e a s145 145 := h142.move pc142 l142 fp142 df142 m142 .r13 r142 ((r142 _ (by decide)).trans h142.slot)
  generalize st145 : X86.step i145 s145 = s148
  obtain ⟨pc145,l145,fp145,df145,m145,x145,r145⟩ := exec145 h145.live st145.symm
  have p145 := single ha h145 i145 rfl (by decide) (by decide) st145.symm (xs := []) (rfl)
  have h148 : Ready e a s148 148 := h145.move pc145 l145 fp145 df145 m145 .rax r145 ((r145 _ (by decide)).trans h145.slot)
  generalize st148 : X86.step i148 s148 = s151
  obtain ⟨pc148,l148,fp148,df148,m148,x148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by decide) (by decide) st148.symm (xs := []) (rfl)
  have h151 : Ready e a s151 151 := h148.move pc148 l148 fp148 df148 m148 .rax r148 ((r148 _ (by decide)).trans h148.slot)
  generalize st151 : X86.step i151 s151 = s154
  obtain ⟨pc151,l151,fp151,df151,m151,cf151,r151⟩ := exec151 h151.live st151.symm
  have p151 := single ha h151 i151 rfl (by decide) (by decide) st151.symm (xs := []) (rfl)
  have h154 : Ready e a s154 154 := h151.store pc151 l151 fp151 df151 r151 (by unfold Frame;rw [m151];exact h151.frame) rfl
  generalize st154 : X86.step i154 s154 = s158
  obtain ⟨pc154,l154,fp154,df154,m154,x154,r154⟩ := exec154 h154.live st154.symm
  have p154 := single ha h154 i154 rfl (by decide) (by decide) st154.symm (xs := []) (rfl)
  have h158 : Ready e a s158 158 := h154.move pc154 l154 fp154 df154 m154 .r13 r154 ((r154 _ (by decide)).trans h154.slot)
  have keep := h.carry h158 (by rw [m154,m151,m148,m145,m142,m138]) (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r154 _ (by decide),r151,r148 _ (by decide),r145 _ (by decide),r142 _ (by decide),r138 _ (by decide)])
  have tmp : s145.regs.get .r13 = addr (p+n-x) := by
    rw [x142,x138,r138 _ (by decide),pivot,h.count,cnt,h.idx]
    have sub : addr p + addr n = addr (p+n-x) + addr x := by
      rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [sub,BitVec.add_sub_cancel]
  have diff : s151.regs.get .r13 = addr (p+n-x) := by rw [r148 _ (by decide),r145 _ (by decide),tmp]
  have count : s151.regs.get .rbp = addr n := by rw [r148 _ (by decide),r145 _ (by decide),r142 _ (by decide),r138 _ (by decide),h.count,cnt]
  have val : s151.regs.get .rax = addr (p+n-x)-addr n := by
    rw [x148,x145,tmp,r145 _ (by decide),r142 _ (by decide),r138 _ (by decide),h.count,cnt]
  refine ⟨_,keep,(((((p138.join p142).join p145).join p148).join p151).join p154),?_⟩
  rw [x154,r151,cf151,diff,count,val,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p+n-x < 2^64),Nat.mod_eq_of_lt (by omega : n < 2^64),candidateValue lt hp]
  by_cases small : p+n-x < n
  · simp [small]
  · simp only [small,decide_false,Bool.not_false,ite_true,ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega

end Lantern.X86_64.ShuffledIndex
