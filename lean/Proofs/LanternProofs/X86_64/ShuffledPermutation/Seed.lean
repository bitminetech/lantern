import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Init

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




variable {j : Nat}

structure Cycle (e : Env) (m : Memory) (a : Args) (s : Cpu) (n j : Nat) : Prop where
  saved : Saved e s.mem.read
  heads : Headers a s.mem.read n
  bc : u64At s.mem.read (low e+8) = buckets n
  count : s.regs.get .rbx = addr n
  out : s.regs.get .r13 = addr (a.out+24)
  data : s.regs.get .r12 = addr (a.work+8)
  number : s.regs.get .r14 = addr j
  seed : seedAt s.mem.read (buf e) = seedAt m a.seed

structure Round (e : Env) (m : Memory) (a : Args) (s : Cpu) (i n j : Nat) : Prop
    extends Ready e a s i, Cycle e m a s n j

theorem seedWord (l : Layout m a n) (ha : admitted e m a) (h : Frame e a s)
    (fit : Fits p 8) (rd : ∀ q, Within p 8 q → Within a.seed 32 q) :
    u64At s.mem.read p = u64At m p := by
  refine wordEq fit fun q hq => ?_
  have hr := rd q hq
  have ns : ¬localArea e q := fun hs => (ha.2.1.stackApart q (inStack ha hs)).2.1 (.inr (.inl hr))
  exact (h q (by
    have ow := l.entry.outSeed
    have ws := l.entry.workSeed
    unfold Apart at *
    unfold Writable;unfold Within at *;omega) ns).trans (ha.2.1.memory q)

theorem keepHeaders {f b : Memory} (l : Layout m a n) (heads : Headers a b n)
    (same : ∀ q, Writable a q → f q = b q) : Headers a f n := by
  apply heads.keep l
  intro q hq
  apply same
  have ww := l.entry.workHeader
  have oo := l.enough.2
  unfold Writable;unfold Within at *;omega

def seedLog (e : Env) := [entry e 135 i135,entry e 139 i139,entry e 143 i143,entry e 148 i148,entry e 152 i152,entry e 157 i157,entry e 161 i161,entry e 166 i166,entry e 170 i170,entry e 175 i175]
def seedAcc (e : Env) (a : Args) :=
  [rd (a.seed+0) 8,wr (low e+40) 8,
   rd (a.seed+8) 8,wr (low e+48) 8,
   rd (a.seed+16) 8,wr (low e+56) 8,
   rd (a.seed+24) 8,wr (low e+64) 8]

theorem beginRounds (l : Layout m a n) (ha : admitted e m a) (h135 : Ready e a s135 135)
    (h : Prepared e a s135 n) (init : Init a s135.mem.read n) :
    ∃ t, Round e m a t 178 n 0 ∧ Segment e s135 t (seedLog e) (seedAcc e a) ∧
      Table a t.mem.read (seedAt m a.seed) n 0 0 := by
  generalize st135 : X86.step i135 s135 = s139
  obtain ⟨pc135,l135,fp135,df135,m135,x135,r135⟩ := exec135 h135.live st135.symm
  have p135 := single ha h135 i135 rfl (by decide) (by decide) st135.symm (xs := []) (rfl)
  have h139 : Ready e a s139 139 := h135.move pc135 l135 fp135 df135 m135 .r12 r135 ((r135 _ (by decide)).trans h135.slot)
  have ptr139 : s139.regs.get .rbp = addr a.seed := by rw [r135 _ (by decide),h.seed]
  have fit139 : Fits (a.seed+0) 8 := by have := l.entry.seedFit;unfold Fits at *;omega
  generalize st139 : X86.step i139 s139 = s143
  obtain ⟨pc139,l139,fp139,df139,m139,x139,r139⟩ := exec139 h139.live st139.symm
  have p139 := single ha h139 i139 rfl (by decide) (by decide) st139.symm (xs := [rd (a.seed+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i139,Ea.addr,Ea.offset,ptr139,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h143 : Ready e a s143 143 := h139.move pc139 l139 fp139 df139 m139 .rax r139 ((r139 _ (by decide)).trans h139.slot)
  have val139 : s143.regs.get .rax = addr (u64At m (a.seed+0)) := by
    rw [x139,ptr139,show addr a.seed = addr (a.seed+0) from rfl,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit139,
      seedWord l ha h139.frame fit139 (by intro q hq;unfold Within at *;omega)]
  have loc143 : s143.regs.get .rsp + 32 = addr (low e+40) := by
    rw [h143.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  generalize st143 : X86.step i143 s143 = s148
  obtain ⟨pc143,l143,fp143,df143,m143,r143⟩ := exec143 h143.live st143.symm
  have p143 := single ha h143 i143 rfl (by decide) (by decide) st143.symm (xs := [wr (low e+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i143,Ea.addr,Ea.offset,wr,Size.bytes];exact loc143)
  rw [loc143,val139] at m143
  obtain ⟨fr143,w143⟩ := stored (k := 40) ha h143.frame _ (by decide) m143
  have h148 : Ready e a s148 148 := h143.store pc143 l143 fp143 df143 r143 fr143 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w143
  have ptr148 : s148.regs.get .rbp = addr a.seed := by rw [r143,r139 _ (by decide),r135 _ (by decide),h.seed]
  have fit148 : Fits (a.seed+8) 8 := by have := l.entry.seedFit;unfold Fits at *;omega
  generalize st148 : X86.step i148 s148 = s152
  obtain ⟨pc148,l148,fp148,df148,m148,x148,r148⟩ := exec148 h148.live st148.symm
  have p148 := single ha h148 i148 rfl (by decide) (by decide) st148.symm (xs := [rd (a.seed+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i148,Ea.addr,Ea.offset,ptr148,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h152 : Ready e a s152 152 := h148.move pc148 l148 fp148 df148 m148 .rax r148 ((r148 _ (by decide)).trans h148.slot)
  have val148 : s152.regs.get .rax = addr (u64At m (a.seed+8)) := by
    rw [x148,ptr148,show addr a.seed + 8 = addr (a.seed+8) from (BitVec.ofNat_add _ 8).symm,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit148,
      seedWord l ha h148.frame fit148 (by intro q hq;unfold Within at *;omega)]
  have loc152 : s152.regs.get .rsp + 40 = addr (low e+48) := by
    rw [h152.slot];exact (BitVec.ofNat_add (low e+8) 40).symm
  generalize st152 : X86.step i152 s152 = s157
  obtain ⟨pc152,l152,fp152,df152,m152,r152⟩ := exec152 h152.live st152.symm
  have p152 := single ha h152 i152 rfl (by decide) (by decide) st152.symm (xs := [wr (low e+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i152,Ea.addr,Ea.offset,wr,Size.bytes];exact loc152)
  rw [loc152,val148] at m152
  obtain ⟨fr152,w152⟩ := stored (k := 48) ha h152.frame _ (by decide) m152
  have h157 : Ready e a s157 157 := h152.store pc152 l152 fp152 df152 r152 fr152 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w152
  have ptr157 : s157.regs.get .rbp = addr a.seed := by rw [r152,r148 _ (by decide),r143,r139 _ (by decide),r135 _ (by decide),h.seed]
  have fit157 : Fits (a.seed+16) 8 := by have := l.entry.seedFit;unfold Fits at *;omega
  generalize st157 : X86.step i157 s157 = s161
  obtain ⟨pc157,l157,fp157,df157,m157,x157,r157⟩ := exec157 h157.live st157.symm
  have p157 := single ha h157 i157 rfl (by decide) (by decide) st157.symm (xs := [rd (a.seed+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i157,Ea.addr,Ea.offset,ptr157,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h161 : Ready e a s161 161 := h157.move pc157 l157 fp157 df157 m157 .rax r157 ((r157 _ (by decide)).trans h157.slot)
  have val157 : s161.regs.get .rax = addr (u64At m (a.seed+16)) := by
    rw [x157,ptr157,show addr a.seed + 16 = addr (a.seed+16) from (BitVec.ofNat_add _ 16).symm,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit157,
      seedWord l ha h157.frame fit157 (by intro q hq;unfold Within at *;omega)]
  have loc161 : s161.regs.get .rsp + 48 = addr (low e+56) := by
    rw [h161.slot];exact (BitVec.ofNat_add (low e+8) 48).symm
  generalize st161 : X86.step i161 s161 = s166
  obtain ⟨pc161,l161,fp161,df161,m161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by decide) (by decide) st161.symm (xs := [wr (low e+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i161,Ea.addr,Ea.offset,wr,Size.bytes];exact loc161)
  rw [loc161,val157] at m161
  obtain ⟨fr161,w161⟩ := stored (k := 56) ha h161.frame _ (by decide) m161
  have h166 : Ready e a s166 166 := h161.store pc161 l161 fp161 df161 r161 fr161 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w161
  have ptr166 : s166.regs.get .rbp = addr a.seed := by rw [r161,r157 _ (by decide),r152,r148 _ (by decide),r143,r139 _ (by decide),r135 _ (by decide),h.seed]
  have fit166 : Fits (a.seed+24) 8 := by have := l.entry.seedFit;unfold Fits at *;omega
  generalize st166 : X86.step i166 s166 = s170
  obtain ⟨pc166,l166,fp166,df166,m166,x166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by decide) (by decide) st166.symm (xs := [rd (a.seed+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i166,Ea.addr,Ea.offset,ptr166,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h170 : Ready e a s170 170 := h166.move pc166 l166 fp166 df166 m166 .rax r166 ((r166 _ (by decide)).trans h166.slot)
  have val166 : s170.regs.get .rax = addr (u64At m (a.seed+24)) := by
    rw [x166,ptr166,show addr a.seed + 24 = addr (a.seed+24) from (BitVec.ofNat_add _ 24).symm,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit166,
      seedWord l ha h166.frame fit166 (by intro q hq;unfold Within at *;omega)]
  have loc170 : s170.regs.get .rsp + 56 = addr (low e+64) := by
    rw [h170.slot];exact (BitVec.ofNat_add (low e+8) 56).symm
  generalize st170 : X86.step i170 s170 = s175
  obtain ⟨pc170,l170,fp170,df170,m170,r170⟩ := exec170 h170.live st170.symm
  have p170 := single ha h170 i170 rfl (by decide) (by decide) st170.symm (xs := [wr (low e+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i170,Ea.addr,Ea.offset,wr,Size.bytes];exact loc170)
  rw [loc170,val166] at m170
  obtain ⟨fr170,w170⟩ := stored (k := 64) ha h170.frame _ (by decide) m170
  have h175 : Ready e a s175 175 := h170.store pc170 l170 fp170 df170 r170 fr170 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w170
  generalize st175 : X86.step i175 s175 = s178
  obtain ⟨pc175,l175,fp175,df175,m175,x175,r175⟩ := exec175 h175.live st175.symm
  have p175 := single ha h175 i175 rfl (by decide) (by decide) st175.symm (xs := []) (rfl)
  have h178 : Ready e a s178 178 := h175.move pc175 l175 fp175 df175 m175 .r14 r175 ((r175 _ (by decide)).trans h175.slot)
  have same (q) (hq : ¬Within (low e+40) 32 q) : s178.mem.read q = s135.mem.read q := by
    rw [m175,w170.frame q (by unfold Within at *;omega),m166,w161.frame q (by unfold Within at *;omega),m157,w152.frame q (by unfold Within at *;omega),m148,w143.frame q (by unfold Within at *;omega),m139,m135]
  have unchanged (q) (hw : Writable a q) := same q fun hs =>
    (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) hs))).2.2 hw
  refine ⟨_,⟨h178,⟨h.saved.keep ha (fun q hq => same q (by unfold Within at *;omega)),
    keepHeaders l h.heads unchanged,?_,?_,?_,?_,x175,?_⟩⟩,(((((((((p135.join p139).join p143).join p148).join p152).join p157).join p161).join p166).join p170).join p175),
    (init.done _).keep l (fun q hq => unchanged q (.inr hq))⟩
  · exact (wordEq (lowFit ha (by decide)) (fun q hq => same q (by unfold Within at *;omega))).trans h.bc
  · rw [r175 _ (by decide),r170,r166 _ (by decide),r161,r157 _ (by decide),r152,r148 _ (by decide),r143,r139 _ (by decide),r135 _ (by decide),h.count]
  · rw [r175 _ (by decide),r170,r166 _ (by decide),r161,r157 _ (by decide),r152,r148 _ (by decide),r143,r139 _ (by decide),r135 _ (by decide),h.out]
  · rw [r175 _ (by decide),r170,r166 _ (by decide),r161,r157 _ (by decide),r152,r148 _ (by decide),r143,r139 _ (by decide),x135,h.work];exact (BitVec.ofNat_add _ 8).symm
  · rw [m175]
    apply MerkleBranch.foldZero.mp
    simp only [MerkleBranch.fold,MerkleBranch.diffZero,MerkleBranch.chunkEq,true_and]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · refine Eq.trans (b := u64At s148.mem.read (low e+40)) ?_ w143.value
      apply wordEq (lowFit ha (i := 40) (by decide))
      intro q hq
      rw [w170.frame q (by unfold Within at *;omega),m166,w161.frame q (by unfold Within at *;omega),m157,w152.frame q (by unfold Within at *;omega),m148]
    · refine Eq.trans (b := u64At s157.mem.read (low e+48)) ?_ w152.value
      apply wordEq (lowFit ha (i := 48) (by decide))
      intro q hq
      rw [w170.frame q (by unfold Within at *;omega),m166,w161.frame q (by unfold Within at *;omega),m157]
    · refine Eq.trans (b := u64At s166.mem.read (low e+56)) ?_ w161.value
      apply wordEq (lowFit ha (i := 56) (by decide))
      intro q hq
      rw [w170.frame q (by unfold Within at *;omega),m166]
    · exact w170.value

end Lantern.X86_64.ShuffledPermutation
