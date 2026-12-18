import LanternProofs.X86_64.MerkleRoot.Scalar1
import LanternProofs.X86_64.MerkleRoot.Enter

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

structure Loop (e : Env) (m : Memory) (a : Args) (s : Cpu)
    (p idx n cur : Nat) (value : Reference.MerkleRoot.Root) : Prop where
  ready : Ready e a s 80
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  branch : s.regs.get .rbx = addr p
  depth : s.regs.get .rbp = addr n
  index : s.regs.get .r12 = addr idx
  root : s.regs.get .r13 = addr (a.z p)
  out : s.regs.get .r14 = addr a.out
  node : s.regs.get .r15 = addr cur
  range : a.branch ≤ p ∧ p + 32*n = a.branch + 32*a.count
  idxFit : idx < 2^64
  loc : cur = a.leaf ∨ cur = low e + 136
  length : rootAt s.mem.read (low e+168) = countBytes a.position
  val : rootAt s.mem.read cur = value

def prefixLog (e : Env) := setup e ++ [entry e 17 i17,entry e 21 i21,entry e 24 i24,entry e 27 i27,entry e 30 i30,entry e 33 i33,entry e 36 i36,entry e 44 i44,entry e 56 i56,entry e 68 i68]
def prefixAcc (e : Env) (a : Args) := savedAcc e ++ [rd a.depth 8,rd a.index 8,wr (low e+168) 8,wr (low e+176) 8,
    wr (low e+184) 8,wr (low e+192) 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ s, Loop e m a s a.branch a.position a.count a.leaf (rootAt m a.leaf) ∧
      Segment e e.cpu s (prefixLog e) (prefixAcc e a) := by
  obtain ⟨s17,h17,path,saved,mem,eq⟩ := opening ha
  have de (q) (hq : Within a.depth 8 q) : Readable a q := .inr (.inr hq)
  have ix := he.indexRead
  generalize st17 : step i17 s17 = s21
  obtain ⟨pc17,l17,fp17,df17,m17,x17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by decide) (by decide) st17.symm (xs := []) (rfl)
  have h21 : Ready e a s21 21 := h17.move pc17 l17 fp17 df17 m17 .rbx r17 ((r17 _ (by decide)).trans h17.slot)
  have ptr21 : s21.regs.get .rdx = addr a.depth := by
    rw [r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])
  generalize st21 : step i21 s21 = s24
  obtain ⟨pc21,l21,fp21,df21,m21,x21,r21⟩ := exec21 h21.live st21.symm
  have p21 := single ha h21 i21 rfl (by decide) (by decide) st21.symm (xs := [rd a.depth 8]) (by simp [accessOf,dataAccesses,operandAccess,i21,Ea.addr,Ea.offset,ptr21,rd,Size.bytes])
  have h24 : Ready e a s24 24 := h21.move pc21 l21 fp21 df21 m21 .rbp r21 ((r21 _ (by decide)).trans h21.slot)
  have val21 : s24.regs.get .rbp = addr a.count := by
    rw [x21,ptr21,m17,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.depthFit,
      mem.input ha he.depthFit de,he.depthValue]
  have ptr24 : s24.regs.get .rdi = addr a.index := by
    rw [r21 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 0 (by simp [argsList])
  generalize st24 : step i24 s24 = s27
  obtain ⟨pc24,l24,fp24,df24,m24,x24,r24⟩ := exec24 h24.live st24.symm
  have p24 := single ha h24 i24 rfl (by decide) (by decide) st24.symm (xs := [rd a.index 8]) (by simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset,ptr24,rd,Size.bytes])
  have h27 : Ready e a s27 27 := h24.move pc24 l24 fp24 df24 m24 .r12 r24 ((r24 _ (by decide)).trans h24.slot)
  have val24 : s27.regs.get .r12 = addr a.position := by
    rw [x24,ptr24,m21,m17,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.indexFit,
      mem.input ha he.indexFit ix,Args.index,he.indexValue]
  generalize st27 : step i27 s27 = s30
  obtain ⟨pc27,l27,fp27,df27,m27,x27,r27⟩ := exec27 h27.live st27.symm
  have p27 := single ha h27 i27 rfl (by decide) (by decide) st27.symm (xs := []) (rfl)
  have h30 : Ready e a s30 30 := h27.move pc27 l27 fp27 df27 m27 .r13 r27 ((r27 _ (by decide)).trans h27.slot)
  generalize st30 : step i30 s30 = s33
  obtain ⟨pc30,l30,fp30,df30,m30,x30,r30⟩ := exec30 h30.live st30.symm
  have p30 := single ha h30 i30 rfl (by decide) (by decide) st30.symm (xs := []) (rfl)
  have h33 : Ready e a s33 33 := h30.move pc30 l30 fp30 df30 m30 .r14 r30 ((r30 _ (by decide)).trans h30.slot)
  generalize st33 : step i33 s33 = s36
  obtain ⟨pc33,l33,fp33,df33,m33,x33,r33⟩ := exec33 h33.live st33.symm
  have p33 := single ha h33 i33 rfl (by decide) (by decide) st33.symm (xs := []) (rfl)
  have h36 : Ready e a s36 36 := h33.move pc33 l33 fp33 df33 m33 .r15 r33 ((r33 _ (by decide)).trans h33.slot)
  have mm : s36.mem = s17.mem := by rw [m33,m30,m27,m24,m21,m17]
  have vl : s36.regs.get .r12 = addr a.position := by rw [r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),val24]
  have loc36 : s36.regs.get .rsp + 160 = addr (low e+168) := by
    rw [h36.slot];exact (BitVec.ofNat_add (low e+8) 160).symm
  generalize st36 : step i36 s36 = s44
  obtain ⟨pc36,l36,fp36,df36,m36,r36⟩ := exec36 h36.live st36.symm
  have p36 := single ha h36 i36 rfl (by decide) (by decide) st36.symm (xs := [wr (low e+168) 8]) (by simp [accessOf,dataAccesses,operandAccess,i36,Ea.addr,Ea.offset,wr,Size.bytes];exact loc36)
  rw [loc36,vl] at m36
  obtain ⟨fr36,w36⟩ := stored (k := 168) ha h36.frame _ (by decide) m36
  have h44 : Ready e a s44 44 := h36.store pc36 l36 fp36 df36 r36 fr36 rfl
  have loc44 : s44.regs.get .rsp + 168 = addr (low e+176) := by
    rw [h44.slot];exact (BitVec.ofNat_add (low e+8) 168).symm
  generalize st44 : step i44 s44 = s56
  obtain ⟨pc44,l44,fp44,df44,m44,r44⟩ := exec44 h44.live st44.symm
  have p44 := single ha h44 i44 rfl (by decide) (by decide) st44.symm (xs := [wr (low e+176) 8]) (by simp [accessOf,dataAccesses,operandAccess,i44,Ea.addr,Ea.offset,wr,Size.bytes];exact loc44)
  rw [loc44] at m44
  obtain ⟨fr44,w44⟩ := stored (k := 176) ha h44.frame _ (by decide) m44
  have h56 : Ready e a s56 56 := h44.store pc44 l44 fp44 df44 r44 fr44 rfl
  have loc56 : s56.regs.get .rsp + 176 = addr (low e+184) := by
    rw [h56.slot];exact (BitVec.ofNat_add (low e+8) 176).symm
  generalize st56 : step i56 s56 = s68
  obtain ⟨pc56,l56,fp56,df56,m56,r56⟩ := exec56 h56.live st56.symm
  have p56 := single ha h56 i56 rfl (by decide) (by decide) st56.symm (xs := [wr (low e+184) 8]) (by simp [accessOf,dataAccesses,operandAccess,i56,Ea.addr,Ea.offset,wr,Size.bytes];exact loc56)
  rw [loc56] at m56
  obtain ⟨fr56,w56⟩ := stored (k := 184) ha h56.frame _ (by decide) m56
  have h68 : Ready e a s68 68 := h56.store pc56 l56 fp56 df56 r56 fr56 rfl
  have loc68 : s68.regs.get .rsp + 184 = addr (low e+192) := by
    rw [h68.slot];exact (BitVec.ofNat_add (low e+8) 184).symm
  generalize st68 : step i68 s68 = s80
  obtain ⟨pc68,l68,fp68,df68,m68,r68⟩ := exec68 h68.live st68.symm
  have p68 := single ha h68 i68 rfl (by decide) (by decide) st68.symm (xs := [wr (low e+192) 8]) (by simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset,wr,Size.bytes];exact loc68)
  rw [loc68] at m68
  obtain ⟨fr68,w68⟩ := stored (k := 192) ha h68.frame _ (by decide) m68
  have h80 : Ready e a s80 80 := h68.store pc68 l68 fp68 df68 r68 fr68 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt he.idxLt] at w36
  have w := four (lowFit ha (i := 168) (by decide)) w36 w44 w56 w68
  have old : Original e m s80.mem.read := by
    intro q ns
    rw [w.frame q (fun hq => ns (localByte ha (by decide) hq)),mm]
    exact mem q ns
  have sv : Saved e s80.mem.read := Saved.keep ha (mm.symm ▸ saved)
    (fun q hq => w.frame q (by unfold Within at *;omega))
  have same : s80.regs = s36.regs := by rw [r68,r56,r44,r36]
  refine ⟨_,⟨h80,sv,old,?_,?_,?_,?_,?_,?_,⟨le_rfl,rfl⟩,he.idxLt,.inl rfl,
    w.padded he.idxLt,old.root ha he.leafFit he.leafRead⟩,path.join (((((((((p17.join p21).join p24).join p27).join p30).join p33).join p36).join p44).join p56).join p68)⟩
  · rw [same,r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),r24 _ (by decide),r21 _ (by decide),x17,eq _ (by decide)]
    rw [show e.cpu.regs.get .rdi = addr a.tree from ha.2.1.argValues 0 (by simp [argsList])]
    exact (BitVec.ofNat_add a.tree 8).symm
  · rw [same,r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),r24 _ (by decide),val21]
  · rw [same,r33 _ (by decide),r30 _ (by decide),r27 _ (by decide),val24]
  · rw [same,r33 _ (by decide),r30 _ (by decide),x27,r24 _ (by decide),r21 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    rw [Args.z,Nat.sub_self,Nat.add_zero]
    exact ha.2.1.argValues 1 (by simp [argsList])
  · rw [same,r33 _ (by decide),x30,r27 _ (by decide),r24 _ (by decide),r21 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 3 (by simp [argsList])
  · rw [same,x33,r30 _ (by decide),r27 _ (by decide),r24 _ (by decide),r21 _ (by decide),r17 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])

end Lantern.X86_64.MerkleRoot
