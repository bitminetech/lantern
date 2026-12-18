import LanternProofs.X86_64.ShuffledIndex.Guard
import LanternProofs.X86_64.ShuffledIndex.Scalar2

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

structure Round (e : Env) (m : Memory) (a : Args) (s : Cpu) (i x j : Nat) : Prop extends Base e m a s i x where
  number : s.regs.get .r12 = addr j
  seed : seedAt s.mem.read (buf e) = seedAt m a.seed

def seedLog (e : Env) := [entry e 46 i46,entry e 49 i49,entry e 54 i54,entry e 58 i58,entry e 63 i63,entry e 67 i67,entry e 72 i72,entry e 76 i76,entry e 81 i81]
def seedAcc (e : Env) (a : Args) :=
  [rd (a.seed+0) 8,wr (low e+40) 8,
   rd (a.seed+8) 8,wr (low e+48) 8,
   rd (a.seed+16) 8,wr (low e+56) 8,
   rd (a.seed+24) 8,wr (low e+64) 8]

theorem beginRounds (he : Entry m a) (ha : admitted e m a) (h : Base e m a s 46 x)
    (src : s.regs.get .rdx = addr a.seed) :
    ∃ t, Round e m a t 84 x 0 ∧ Segment e s t (seedLog e) (seedAcc e a) := by
  let s46 := s
  have h46 : Ready e a s46 46 := h.toReady
  have src : s46.regs.get .rdx = addr a.seed := src
  have orig46 : Original e m s46.mem.read := h.original
  have sv46 : Saved e s46.mem.read := h.saved
  have ptr46 : s46.regs.get .rdx = addr a.seed := by rw [src]
  have fit46 : Fits (a.seed+0) 8 := by have := he.seedFit;unfold Fits at *;omega
  generalize st46 : X86.step i46 s46 = s49
  obtain ⟨pc46,l46,fp46,df46,m46,x46,r46⟩ := exec46 h46.live st46.symm
  have p46 := single ha h46 i46 rfl (by decide) (by decide) st46.symm (xs := [rd (a.seed+0) 8]) (by simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,ptr46,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h49 : Ready e a s49 49 := h46.move pc46 l46 fp46 df46 m46 .rax r46 ((r46 _ (by decide)).trans h46.slot)
  have val46 : s49.regs.get .rax = addr (u64At m (a.seed+0)) := by
    have rd0 (q) (hq : Within (a.seed+0) 8 q) : Readable a q :=
      .inr (.inr (.inl (by unfold Within at *;omega)))
    rw [x46,ptr46,show addr a.seed + 0 = addr (a.seed+0) from (BitVec.ofNat_add _ 0).symm,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit46,
      orig46.input ha fit46 rd0]
  have loc49 : s49.regs.get .rsp + 32 = addr (low e+40) := by
    rw [h49.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  generalize st49 : X86.step i49 s49 = s54
  obtain ⟨pc49,l49,fp49,df49,m49,r49⟩ := exec49 h49.live st49.symm
  have p49 := single ha h49 i49 rfl (by decide) (by decide) st49.symm (xs := [wr (low e+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i49,Ea.addr,Ea.offset,wr,Size.bytes];exact loc49)
  rw [loc49,val46] at m49
  obtain ⟨fr49,w49⟩ := stored (k := 40) ha h49.frame _ (by decide) m49
  have h54 : Ready e a s54 54 := h49.store pc49 l49 fp49 df49 r49 fr49 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w49
  have orig54 : Original e m s54.mem.read := by
    intro q ns
    rw [w49.frame q (fun hq => ns (localByte ha (by decide) hq)),m46];exact orig46 q ns
  have sv54 : Saved e s54.mem.read := Saved.keep ha (m46.symm ▸ sv46)
    (fun q hq => w49.frame q (by unfold Within at *;omega))
  have ptr54 : s54.regs.get .rdx = addr a.seed := by rw [r49,r46 _ (by decide),src]
  have fit54 : Fits (a.seed+8) 8 := by have := he.seedFit;unfold Fits at *;omega
  generalize st54 : X86.step i54 s54 = s58
  obtain ⟨pc54,l54,fp54,df54,m54,x54,r54⟩ := exec54 h54.live st54.symm
  have p54 := single ha h54 i54 rfl (by decide) (by decide) st54.symm (xs := [rd (a.seed+8) 8]) (by simp [accessOf,dataAccesses,operandAccess,i54,Ea.addr,Ea.offset,ptr54,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h58 : Ready e a s58 58 := h54.move pc54 l54 fp54 df54 m54 .rax r54 ((r54 _ (by decide)).trans h54.slot)
  have val54 : s58.regs.get .rax = addr (u64At m (a.seed+8)) := by
    have rd0 (q) (hq : Within (a.seed+8) 8 q) : Readable a q :=
      .inr (.inr (.inl (by unfold Within at *;omega)))
    rw [x54,ptr54,show addr a.seed + 8 = addr (a.seed+8) from (BitVec.ofNat_add _ 8).symm,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit54,
      orig54.input ha fit54 rd0]
  have loc58 : s58.regs.get .rsp + 40 = addr (low e+48) := by
    rw [h58.slot];exact (BitVec.ofNat_add (low e+8) 40).symm
  generalize st58 : X86.step i58 s58 = s63
  obtain ⟨pc58,l58,fp58,df58,m58,r58⟩ := exec58 h58.live st58.symm
  have p58 := single ha h58 i58 rfl (by decide) (by decide) st58.symm (xs := [wr (low e+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i58,Ea.addr,Ea.offset,wr,Size.bytes];exact loc58)
  rw [loc58,val54] at m58
  obtain ⟨fr58,w58⟩ := stored (k := 48) ha h58.frame _ (by decide) m58
  have h63 : Ready e a s63 63 := h58.store pc58 l58 fp58 df58 r58 fr58 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w58
  have orig63 : Original e m s63.mem.read := by
    intro q ns
    rw [w58.frame q (fun hq => ns (localByte ha (by decide) hq)),m54];exact orig54 q ns
  have sv63 : Saved e s63.mem.read := Saved.keep ha (m54.symm ▸ sv54)
    (fun q hq => w58.frame q (by unfold Within at *;omega))
  have ptr63 : s63.regs.get .rdx = addr a.seed := by rw [r58,r54 _ (by decide),r49,r46 _ (by decide),src]
  have fit63 : Fits (a.seed+16) 8 := by have := he.seedFit;unfold Fits at *;omega
  generalize st63 : X86.step i63 s63 = s67
  obtain ⟨pc63,l63,fp63,df63,m63,x63,r63⟩ := exec63 h63.live st63.symm
  have p63 := single ha h63 i63 rfl (by decide) (by decide) st63.symm (xs := [rd (a.seed+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i63,Ea.addr,Ea.offset,ptr63,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h67 : Ready e a s67 67 := h63.move pc63 l63 fp63 df63 m63 .rax r63 ((r63 _ (by decide)).trans h63.slot)
  have val63 : s67.regs.get .rax = addr (u64At m (a.seed+16)) := by
    have rd0 (q) (hq : Within (a.seed+16) 8 q) : Readable a q :=
      .inr (.inr (.inl (by unfold Within at *;omega)))
    rw [x63,ptr63,show addr a.seed + 16 = addr (a.seed+16) from (BitVec.ofNat_add _ 16).symm,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit63,
      orig63.input ha fit63 rd0]
  have loc67 : s67.regs.get .rsp + 48 = addr (low e+56) := by
    rw [h67.slot];exact (BitVec.ofNat_add (low e+8) 48).symm
  generalize st67 : X86.step i67 s67 = s72
  obtain ⟨pc67,l67,fp67,df67,m67,r67⟩ := exec67 h67.live st67.symm
  have p67 := single ha h67 i67 rfl (by decide) (by decide) st67.symm (xs := [wr (low e+56) 8]) (by simp [accessOf,dataAccesses,operandAccess,i67,Ea.addr,Ea.offset,wr,Size.bytes];exact loc67)
  rw [loc67,val63] at m67
  obtain ⟨fr67,w67⟩ := stored (k := 56) ha h67.frame _ (by decide) m67
  have h72 : Ready e a s72 72 := h67.store pc67 l67 fp67 df67 r67 fr67 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w67
  have orig72 : Original e m s72.mem.read := by
    intro q ns
    rw [w67.frame q (fun hq => ns (localByte ha (by decide) hq)),m63];exact orig63 q ns
  have sv72 : Saved e s72.mem.read := Saved.keep ha (m63.symm ▸ sv63)
    (fun q hq => w67.frame q (by unfold Within at *;omega))
  have ptr72 : s72.regs.get .rdx = addr a.seed := by rw [r67,r63 _ (by decide),r58,r54 _ (by decide),r49,r46 _ (by decide),src]
  have fit72 : Fits (a.seed+24) 8 := by have := he.seedFit;unfold Fits at *;omega
  generalize st72 : X86.step i72 s72 = s76
  obtain ⟨pc72,l72,fp72,df72,m72,x72,r72⟩ := exec72 h72.live st72.symm
  have p72 := single ha h72 i72 rfl (by decide) (by decide) st72.symm (xs := [rd (a.seed+24) 8]) (by simp [accessOf,dataAccesses,operandAccess,i72,Ea.addr,Ea.offset,ptr72,rd,Size.bytes,addr,BitVec.ofNat_add])
  have h76 : Ready e a s76 76 := h72.move pc72 l72 fp72 df72 m72 .rax r72 ((r72 _ (by decide)).trans h72.slot)
  have val72 : s76.regs.get .rax = addr (u64At m (a.seed+24)) := by
    have rd0 (q) (hq : Within (a.seed+24) 8 q) : Readable a q :=
      .inr (.inr (.inl (by unfold Within at *;omega)))
    rw [x72,ptr72,show addr a.seed + 24 = addr (a.seed+24) from (BitVec.ofNat_add _ 24).symm,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit72,
      orig72.input ha fit72 rd0]
  have loc76 : s76.regs.get .rsp + 56 = addr (low e+64) := by
    rw [h76.slot];exact (BitVec.ofNat_add (low e+8) 56).symm
  generalize st76 : X86.step i76 s76 = s81
  obtain ⟨pc76,l76,fp76,df76,m76,r76⟩ := exec76 h76.live st76.symm
  have p76 := single ha h76 i76 rfl (by decide) (by decide) st76.symm (xs := [wr (low e+64) 8]) (by simp [accessOf,dataAccesses,operandAccess,i76,Ea.addr,Ea.offset,wr,Size.bytes];exact loc76)
  rw [loc76,val72] at m76
  obtain ⟨fr76,w76⟩ := stored (k := 64) ha h76.frame _ (by decide) m76
  have h81 : Ready e a s81 81 := h76.store pc76 l76 fp76 df76 r76 fr76 rfl
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)] at w76
  have orig81 : Original e m s81.mem.read := by
    intro q ns
    rw [w76.frame q (fun hq => ns (localByte ha (by decide) hq)),m72];exact orig72 q ns
  have sv81 : Saved e s81.mem.read := Saved.keep ha (m72.symm ▸ sv72)
    (fun q hq => w76.frame q (by unfold Within at *;omega))
  generalize st81 : X86.step i81 s81 = s84
  obtain ⟨pc81,l81,fp81,df81,m81,x81,r81⟩ := exec81 h81.live st81.symm
  have p81 := single ha h81 i81 rfl (by decide) (by decide) st81.symm (xs := []) (rfl)
  have h84 : Ready e a s84 84 := h81.move pc81 l81 fp81 df81 m81 .r12 r81 ((r81 _ (by decide)).trans h81.slot)
  refine ⟨_,⟨⟨h84,m81.symm ▸ sv81,m81.symm ▸ orig81,?_,?_,?_⟩,x81,?_⟩,((((((((p46.join p49).join p54).join p58).join p63).join p67).join p72).join p76).join p81)⟩
  · rw [r81 _ (by decide),r76,r72 _ (by decide),r67,r63 _ (by decide),r58,r54 _ (by decide),r49,r46 _ (by decide)];exact h.idx
  · rw [r81 _ (by decide),r76,r72 _ (by decide),r67,r63 _ (by decide),r58,r54 _ (by decide),r49,r46 _ (by decide)];exact h.count
  · rw [r81 _ (by decide),r76,r72 _ (by decide),r67,r63 _ (by decide),r58,r54 _ (by decide),r49,r46 _ (by decide)];exact h.out
  · rw [m81]
    apply sameRoot _ _ (low e+40) a.seed
    · refine Eq.trans (b := u64At s54.mem.read (low e+40)) ?_ w49.value
      apply wordEq (lowFit ha (i := 40) (by decide))
      intro q hq
      rw [w76.frame q (by unfold Within at *;omega),m72,w67.frame q (by unfold Within at *;omega),m63,w58.frame q (by unfold Within at *;omega),m54]
    · refine Eq.trans (b := u64At s63.mem.read (low e+48)) ?_ w58.value
      apply wordEq (lowFit ha (i := 48) (by decide))
      intro q hq
      rw [w76.frame q (by unfold Within at *;omega),m72,w67.frame q (by unfold Within at *;omega),m63]
    · refine Eq.trans (b := u64At s72.mem.read (low e+56)) ?_ w67.value
      apply wordEq (lowFit ha (i := 56) (by decide))
      intro q hq
      rw [w76.frame q (by unfold Within at *;omega),m72]
    · exact w76.value

def testLog (e : Env) (a : Args) := [entry e 84 (i84 a.preset),entry e 88 i88]
theorem testRounds (ha : admitted e m a) (h : Round e m a s 84 x j) (hj : j ≤ rounds a.preset) :
    ∃ t, Round e m a t (if j < rounds a.preset then 94 else 251) x j ∧
      Segment e s t (testLog e a) [] := by
  let s84 := s
  have h84 : Ready e a s84 84 := h.toReady
  have bound := roundBound a.preset
  generalize st84 : X86.step (i84 a.preset) s84 = s88
  obtain ⟨pc84,l84,fp84,df84,m84,cf84,r84⟩ := exec84 a.preset h84.live st84.symm
  have p84 := single ha h84 (i84 a.preset) rfl (by cases a.preset <;> decide) (by cases a.preset <;> decide) st84.symm (xs := []) (rfl)
  have h88 : Ready e a s88 88 := h84.store pc84 l84 fp84 df84 r84 (by unfold Frame;rw [m84];exact h84.frame) rfl
  obtain ⟨t,ht,p88,mt,rt⟩ := branch88 ha h88 (j < rounds a.preset) (by
    simp only [Cc.eval,cf84,show s84.regs.get .r12 = addr j from h.number,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega : rounds a.preset < 2^64)];simp)
  have mm := mt.trans m84
  refine ⟨_,⟨⟨ht,mm.symm ▸ h.saved,mm.symm ▸ h.original,?_,?_,?_⟩,?_,mm.symm ▸ h.seed⟩,p84.join p88⟩
  all_goals rw [rt,r84]
  · exact h.idx
  · exact h.count
  · exact h.out
  · exact h.number

end Lantern.X86_64.ShuffledIndex
