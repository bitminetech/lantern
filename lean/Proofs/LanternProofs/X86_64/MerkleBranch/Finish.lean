import LanternProofs.X86_64.MerkleBranch.Chunk1
import LanternProofs.X86_64.MerkleBranch.Chunk2
import LanternProofs.X86_64.MerkleBranch.Chunk3
import LanternProofs.X86_64.MerkleBranch.Scalar5
import LanternProofs.X86_64.MerkleBranch.Chunk0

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

def comparison (e : Env) := [entry e 35 i35,entry e 38 i38] ++ [entry e 195 i195,entry e 197 i197,entry e 200 i200,entry e 204 i204,entry e 207 i207,entry e 210 i210,entry e 214 i214,entry e 218 i218,entry e 221 i221,entry e 224 i224,entry e 228 i228,entry e 232 i232,entry e 235 i235,entry e 238 i238,entry e 242 i242,entry e 246 i246,entry e 249 i249,entry e 252 i252,entry e 257 i257,entry e 262 i262]
def cmpAcc (a : Args) (cur : Nat) := [rd (cur+0) 8,rd (a.root+0) 8,
  rd (cur+8) 8,rd (a.root+8) 8,
  rd (cur+16) 8,rd (a.root+16) 8,
  rd (cur+24) 8,rd (a.root+24) 8]

variable {idx cur : Nat} {v : Reference.MerkleBranch.Root}

theorem finalCompare (he : Entry m a) (ha : admitted e m a) (h : Loop e m a s p idx 0 cur v) :
    ∃ t, Ready e a t 266 ∧ Segment e s t (comparison e) (cmpAcc a cur) ∧
      t.mem.read = s.mem.read ∧ t.regs.get .r14 = addr a.out ∧
      t.regs.get .rcx = addr (v == rootAt m a.root).toNat := by
  obtain ⟨s195,h195,p35,m35,r35⟩ := branch35 ha h.ready True (by simp only [h.depth];exact iff_true_intro rfl)
  change Ready e a s195 195 at h195
  generalize st195 : step i195 s195 = s197
  obtain ⟨pc195,l195,fp195,df195,m195,x195,r195⟩ := exec195 h195.live st195.symm
  have p195 := single ha h195 i195 rfl (by decide) (by decide) st195.symm (xs := []) (rfl)
  have h197 : Ready e a s197 197 := h195.move pc195 l195 fp195 df195 m195 .rax r195 ((r195 _ (by decide)).trans h195.slot)
  have src : Source e a cur := h.loc.elim (fun loc => loc.symm ▸
    (show Source e a a.leaf from .inl ⟨he.leafFit,fun _ hq => .inl hq⟩)) Or.inr
  have c0 : Compare e a s.mem.read s197 cur 197 0 :=
    ⟨h197,by rw [m195,m35],by rw [r195 _ (by decide),r35,h.node],
      by rw [r195 _ (by decide),r35,h.root],by rw [r195 _ (by decide),r35,h.out],x195⟩
  obtain ⟨s210,c1,p197⟩ := chunk0 he ha src c0
  obtain ⟨s224,c2,p210⟩ := chunk1 he ha src c1
  obtain ⟨s238,c3,p224⟩ := chunk2 he ha src c2
  obtain ⟨s252,c4,p238,zf⟩ := chunk3 he ha src c3
  have h252 := c4.ready
  generalize st252 : step i252 s252 = s257
  obtain ⟨pc252,l252,fp252,df252,m252,zf252,x252,r252⟩ := exec252 h252.live st252.symm
  have p252 := single ha h252 i252 rfl (by decide) (by decide) st252.symm (xs := []) (rfl)
  have h257 : Ready e a s257 257 := h252.move pc252 l252 fp252 df252 m252 .rcx r252 ((r252 _ (by decide)).trans h252.slot)
  generalize st257 : step i257 s257 = s262
  obtain ⟨pc257,l257,fp257,df257,m257,zf257,x257,r257⟩ := exec257 h257.live st257.symm
  have p257 := single ha h257 i257 rfl (by decide) (by decide) st257.symm (xs := []) (rfl)
  have h262 : Ready e a s262 262 := h257.move pc257 l257 fp257 df257 m257 .rdx r257 ((r257 _ (by decide)).trans h257.slot)
  generalize st262 : step i262 s262 = s266
  obtain ⟨pc262,l262,fp262,df262,m262,x262,r262⟩ := exec262 h262.live st262.symm
  have p262 := single ha h262 i262 rfl (by decide) (by decide) st262.symm (xs := []) (rfl)
  have h266 : Ready e a s266 266 := h262.move pc262 l262 fp262 df262 m262 .rcx r262 ((r262 _ (by decide)).trans h262.slot)
  refine ⟨_,h266,((((((((p35.join p195).join p197).join p210).join p224).join p238).join p252).join p257).join p262),
    ?_,?_,?_⟩
  · rw [m262,m257,m252,c4.mem]
  · rw [r262 _ (by decide),r257 _ (by decide),r252 _ (by decide),c4.out]
  · have root := h.original.root ha he.rootFit fun _ hq => .inr (.inr (.inr (.inr hq)))
    rw [x262,zf257,zf252,zf,c4.acc,x257,r257 _ (by decide),x252]
    split
    · rename_i eq
      have z := foldZero.mp (beq_iff_eq.mp eq)
      rw [h.val,root] at z
      rw [z,beq_self_eq_true];rfl
    · rename_i ne
      have z := mt foldZero.mpr (mt beq_iff_eq.mpr ne)
      rw [h.val,root] at z
      rw [beq_eq_false_iff_ne.mpr z];rfl

end Lantern.X86_64.MerkleBranch
