import LanternProofs.X86_64.MerkleBranch.Enter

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

structure Loop (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p idx n cur : Nat) (value : Reference.MerkleBranch.Root) : Prop where
  ready : Ready e a s 35
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  branch : s.regs.get .rbx = addr p
  depth : s.regs.get .rbp = addr n
  index : s.regs.get .r12 = addr idx
  root : s.regs.get .r13 = addr a.root
  out : s.regs.get .r14 = addr a.out
  node : s.regs.get .r15 = addr cur
  range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count
  idxFit : idx < 2^64
  loc : cur = a.leaf ∨ cur = low e + 136
  val : rootAt s.mem.read cur = value

def prefixLog (e : Env) := setup e ++ [entry e 17 i17,entry e 20 i20,entry e 23 i23,entry e 26 i26,entry e 29 i29,entry e 32 i32]
def prefixAcc (e : Env) (a : Args) := savedAcc e ++ [rd a.depth 8,rd a.index 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Loop e m a s a.branch a.position a.count a.leaf (rootAt m a.leaf) ∧
      Segment e e.cpu s (prefixLog e) (prefixAcc e a) := by
  obtain ⟨s17,h17,path,saved,mem,eq⟩ := opening ha
  have de (q) (hq : Within a.depth 8 q) : Readable a q := .inr (.inr (.inl hq))
  have ix (q) (hq : Within a.index 8 q) : Readable a q := .inr (.inr (.inr (.inl hq)))
  generalize st17 : step i17 s17 = s20
  obtain ⟨pc17,l17,fp17,df17,m17,x17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by decide) (by decide) st17.symm (xs := []) (rfl)
  have h20 : Ready e a s20 20 := h17.move pc17 l17 fp17 df17 m17 .rbx r17 ((r17 _ (by decide)).trans h17.slot)
  have ptr20 : s20.regs.get .rdx = addr a.depth := by
    rw [r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])
  generalize st20 : step i20 s20 = s23
  obtain ⟨pc20,l20,fp20,df20,m20,x20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by decide) (by decide) st20.symm (xs := [rd a.depth 8]) (by simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset,ptr20,rd,Size.bytes])
  have h23 : Ready e a s23 23 := h20.move pc20 l20 fp20 df20 m20 .rbp r20 ((r20 _ (by decide)).trans h20.slot)
  have val20 : s23.regs.get .rbp = addr a.count := by
    rw [x20,ptr20,m17,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.depthFit,
      mem.input ha he.depthFit de,he.depthValue]
  have ptr23 : s23.regs.get .rcx = addr a.index := by
    rw [r20 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 3 (by simp [argsList])
  generalize st23 : step i23 s23 = s26
  obtain ⟨pc23,l23,fp23,df23,m23,x23,r23⟩ := exec23 h23.live st23.symm
  have p23 := single ha h23 i23 rfl (by decide) (by decide) st23.symm (xs := [rd a.index 8]) (by simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset,ptr23,rd,Size.bytes])
  have h26 : Ready e a s26 26 := h23.move pc23 l23 fp23 df23 m23 .r12 r23 ((r23 _ (by decide)).trans h23.slot)
  have val23 : s26.regs.get .r12 = addr a.position := by
    rw [x23,ptr23,m20,m17,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.indexFit,
      mem.input ha he.indexFit ix,he.indexValue]
  generalize st26 : step i26 s26 = s29
  obtain ⟨pc26,l26,fp26,df26,m26,x26,r26⟩ := exec26 h26.live st26.symm
  have p26 := single ha h26 i26 rfl (by decide) (by decide) st26.symm (xs := []) (rfl)
  have h29 : Ready e a s29 29 := h26.move pc26 l26 fp26 df26 m26 .r13 r26 ((r26 _ (by decide)).trans h26.slot)
  generalize st29 : step i29 s29 = s32
  obtain ⟨pc29,l29,fp29,df29,m29,x29,r29⟩ := exec29 h29.live st29.symm
  have p29 := single ha h29 i29 rfl (by decide) (by decide) st29.symm (xs := []) (rfl)
  have h32 : Ready e a s32 32 := h29.move pc29 l29 fp29 df29 m29 .r14 r29 ((r29 _ (by decide)).trans h29.slot)
  generalize st32 : step i32 s32 = s35
  obtain ⟨pc32,l32,fp32,df32,m32,x32,r32⟩ := exec32 h32.live st32.symm
  have p32 := single ha h32 i32 rfl (by decide) (by decide) st32.symm (xs := []) (rfl)
  have h35 : Ready e a s35 35 := h32.move pc32 l32 fp32 df32 m32 .r15 r32 ((r32 _ (by decide)).trans h32.slot)
  have mm : s35.mem = s17.mem := by rw [m32,m29,m26,m23,m20,m17]
  refine ⟨_,⟨h35,mm.symm ▸ saved,mm.symm ▸ mem,?_,?_,?_,?_,?_,?_,⟨le_rfl,rfl⟩,?_,.inl rfl,?_⟩,
    path.join (((((p17.join p20).join p23).join p26).join p29).join p32)⟩
  · rw [r32 _ (by decide),r29 _ (by decide),r26 _ (by decide),r23 _ (by decide),r20 _ (by decide),x17,eq _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])
  · rw [r32 _ (by decide),r29 _ (by decide),r26 _ (by decide),r23 _ (by decide),val20]
  · rw [r32 _ (by decide),r29 _ (by decide),r26 _ (by decide),val23]
  · rw [r32 _ (by decide),r29 _ (by decide),x26,r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 4 (by simp [argsList])
  · rw [r32 _ (by decide),x29,r26 _ (by decide),r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 5 (by simp [argsList])
  · rw [x32,r29 _ (by decide),r26 _ (by decide),r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 0 (by simp [argsList])
  · rw [← he.indexValue];exact ComputeForkVersion.u64At_lt _ _
  · rw [mm];exact mem.root ha he.leafFit fun _ h => .inl h

end Lantern.X86_64.MerkleBranch
