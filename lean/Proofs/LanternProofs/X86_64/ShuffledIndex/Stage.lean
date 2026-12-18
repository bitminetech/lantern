import LanternProofs.X86_64.ShuffledIndex.Seed
import LanternProofs.X86_64.ShuffledIndex.Scalar7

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


variable {x j n v : Nat}

def site (n : Nat) := if n = 33 then 123 else 209
def front (e : Env) (n : Nat) := if n = 33 then [entry e 123 i123] else [entry e 209 i209]
def back (n : Nat) := site n + 5
def link (e : Env) (n : Nat) := origin e + addr (back n)
def frontAcc (e : Env) := [wr (low e) 8]
def movesAcc (e : Env) := [wr (low e+72) 8,wr (low e+112) 8]

structure Prepared (e : Env) (m : Memory) (a : Args) (s : Cpu) (x j n v : Nat) : Prop
    extends Round e m a s (site n) x j where
  valid : n = 33 ∨ n = 37
  suffix : u64At s.mem.read (buf e+32) = v
  size : u64At s.mem.read (buf e+72) = n
  first : s.regs.get .rdi = addr (buf e)
  lengthArg : s.regs.get .rsi = addr (buf e+72)
  outArg : s.regs.get .rdx = addr (buf e+40)

theorem preserveSeed {p : Nat} {b f : Memory}
    (fit : Fits p 32) (eq : ∀ q, Within p 32 q → f q = b q) :
    seedAt f p = seedAt b p :=
  rootExt (fun _ hj => congrArg UInt8.ofBitVec (eq _ (inside fit hj)))

def moves33 (e : Env) := [entry e 94 i94,entry e 99 i99,entry e 104 i104,entry e 113 i113,entry e 118 i118]
theorem prepare33 (ha : admitted e m a) (h : Round e m a s 94 x j)
    (val : s.regs.get .r12 = addr v) (small : v < 2^64) :
    ∃ t, Prepared e m a t x j 33 v ∧ Segment e s t (moves33 e) (movesAcc e) ∧ Keep s t := by
  let s94 := s
  have h94 : Ready e a s94 94 := h.toReady
  have val : s94.regs.get .r12 = addr v := val
  have loc94 : s94.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h94.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st94 : X86.step i94 s94 = s99
  obtain ⟨pc94,l94,fp94,df94,m94,r94⟩ := exec94 h94.live st94.symm
  have p94 := single ha h94 i94 rfl (by decide) (by decide) st94.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i94,Ea.addr,Ea.offset,wr,Size.bytes];exact loc94)
  rw [loc94,val] at m94
  obtain ⟨fr94,w94⟩ := stored (k := 72) ha h94.frame _ (by decide) m94
  have h99 : Ready e a s99 99 := h94.store pc94 l94 fp94 df94 r94 fr94 rfl
  generalize st99 : X86.step i99 s99 = s104
  obtain ⟨pc99,l99,fp99,df99,m99,x99,r99⟩ := exec99 h99.live st99.symm
  have p99 := single ha h99 i99 rfl (by decide) (by decide) st99.symm (xs := []) (rfl)
  have h104 : Ready e a s104 104 := h99.move pc99 l99 fp99 df99 m99 .rdi r99 ((r99 _ (by decide)).trans h99.slot)
  have loc104 : s104.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h104.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st104 : X86.step i104 s104 = s113
  obtain ⟨pc104,l104,fp104,df104,m104,r104⟩ := exec104 h104.live st104.symm
  have p104 := single ha h104 i104 rfl (by decide) (by decide) st104.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i104,Ea.addr,Ea.offset,wr,Size.bytes];exact loc104)
  rw [loc104] at m104
  obtain ⟨fr104,w104⟩ := stored (k := 112) ha h104.frame _ (by decide) m104
  have h113 : Ready e a s113 113 := h104.store pc104 l104 fp104 df104 r104 fr104 rfl
  generalize st113 : X86.step i113 s113 = s118
  obtain ⟨pc113,l113,fp113,df113,m113,x113,r113⟩ := exec113 h113.live st113.symm
  have p113 := single ha h113 i113 rfl (by decide) (by decide) st113.symm (xs := []) (rfl)
  have h118 : Ready e a s118 118 := h113.move pc113 l113 fp113 df113 m113 .rsi r113 ((r113 _ (by decide)).trans h113.slot)
  generalize st118 : X86.step i118 s118 = s123
  obtain ⟨pc118,l118,fp118,df118,m118,x118,r118⟩ := exec118 h118.live st118.symm
  have p118 := single ha h118 i118 rfl (by decide) (by decide) st118.symm (xs := []) (rfl)
  have h123 : Ready e a s123 123 := h118.move pc118 l118 fp118 df118 m118 .rdx r118 ((r118 _ (by decide)).trans h118.slot)
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at w94
  have same (q) (hq : ¬Within (low e+72) 8 q) (hr : ¬Within (low e+112) 8 q) :
      s123.mem.read q = s.mem.read q := by rw [m118,m113,w104.frame q hr,m99,w94.frame q hq]
  have sv := h.saved.keep ha (f := s123.mem.read) (fun q hq => same q
    (by unfold Within at *;omega) (by unfold Within at *;omega))
  have orig : Original e m s123.mem.read := fun q ns => (same q
    (fun z => ns (localByte ha (by decide) z)) (fun z => ns (localByte ha (by decide) z))).trans (h.original q ns)
  have seed := (preserveSeed (lowFit ha (i := 40) (by decide)) (b := s.mem.read) (f := s123.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))).trans h.seed
  have keep : Keep s s123 := by
    intro g hg
    have ne1 : g ≠ .rdi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have ne2 : g ≠ .rsi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have ne3 : g ≠ .rdx := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    rw [r118 _ ne3,r113 _ ne2,r104,r99 _ ne1,r94]
  refine ⟨_,⟨⟨⟨h123,sv,orig,(keep .rbx (by simp [sysvCalleeSaved])).trans h.idx,(keep .rbp (by simp [sysvCalleeSaved])).trans h.count,
    (keep .r14 (by simp [sysvCalleeSaved])).trans h.out⟩,(keep .r12 (by simp [sysvCalleeSaved])).trans h.number,seed⟩,by decide,?_,?_,?_,?_,?_⟩,
    ((((p94.join p99).join p104).join p113).join p118),keep⟩
  · rw [m118,m113]
    refine Eq.trans (b := u64At s99.mem.read (low e+72)) ?_ w94.value
    apply wordEq (lowFit ha (i := 72) (by decide))
    intro q hq
    rw [w104.frame q (by unfold Within at *;omega),m99]
  · rw [m118,m113];exact w104.value
  · rw [r118 _ (by decide),r113 _ (by decide),r104,x99,h99.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [r118 _ (by decide),x113,h113.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  · rw [x118,h118.slot];exact (BitVec.ofNat_add (low e+8) 72).symm

def moves37 (e : Env) := [entry e 180 i180,entry e 185 i185,entry e 190 i190,entry e 199 i199,entry e 204 i204]
theorem prepare37 (ha : admitted e m a) (h : Round e m a s 180 x j)
    (val : s.regs.get .rax = addr v) (small : v < 2^64) :
    ∃ t, Prepared e m a t x j 37 v ∧ Segment e s t (moves37 e) (movesAcc e) ∧ Keep s t := by
  let s180 := s
  have h180 : Ready e a s180 180 := h.toReady
  have val : s180.regs.get .rax = addr v := val
  have loc180 : s180.regs.get .rsp + 64 = addr (low e+72) := by
    rw [h180.slot];exact (BitVec.ofNat_add (low e+8) 64).symm
  generalize st180 : X86.step i180 s180 = s185
  obtain ⟨pc180,l180,fp180,df180,m180,r180⟩ := exec180 h180.live st180.symm
  have p180 := single ha h180 i180 rfl (by decide) (by decide) st180.symm (xs := [wr (low e+72) 8]) (by simp [accessOf,dataAccesses,operandAccess,i180,Ea.addr,Ea.offset,wr,Size.bytes];exact loc180)
  rw [loc180,val] at m180
  obtain ⟨fr180,w180⟩ := stored (k := 72) ha h180.frame _ (by decide) m180
  have h185 : Ready e a s185 185 := h180.store pc180 l180 fp180 df180 r180 fr180 rfl
  generalize st185 : X86.step i185 s185 = s190
  obtain ⟨pc185,l185,fp185,df185,m185,x185,r185⟩ := exec185 h185.live st185.symm
  have p185 := single ha h185 i185 rfl (by decide) (by decide) st185.symm (xs := []) (rfl)
  have h190 : Ready e a s190 190 := h185.move pc185 l185 fp185 df185 m185 .rdi r185 ((r185 _ (by decide)).trans h185.slot)
  have loc190 : s190.regs.get .rsp + 104 = addr (low e+112) := by
    rw [h190.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  generalize st190 : X86.step i190 s190 = s199
  obtain ⟨pc190,l190,fp190,df190,m190,r190⟩ := exec190 h190.live st190.symm
  have p190 := single ha h190 i190 rfl (by decide) (by decide) st190.symm (xs := [wr (low e+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i190,Ea.addr,Ea.offset,wr,Size.bytes];exact loc190)
  rw [loc190] at m190
  obtain ⟨fr190,w190⟩ := stored (k := 112) ha h190.frame _ (by decide) m190
  have h199 : Ready e a s199 199 := h190.store pc190 l190 fp190 df190 r190 fr190 rfl
  generalize st199 : X86.step i199 s199 = s204
  obtain ⟨pc199,l199,fp199,df199,m199,x199,r199⟩ := exec199 h199.live st199.symm
  have p199 := single ha h199 i199 rfl (by decide) (by decide) st199.symm (xs := []) (rfl)
  have h204 : Ready e a s204 204 := h199.move pc199 l199 fp199 df199 m199 .rsi r199 ((r199 _ (by decide)).trans h199.slot)
  generalize st204 : X86.step i204 s204 = s209
  obtain ⟨pc204,l204,fp204,df204,m204,x204,r204⟩ := exec204 h204.live st204.symm
  have p204 := single ha h204 i204 rfl (by decide) (by decide) st204.symm (xs := []) (rfl)
  have h209 : Ready e a s209 209 := h204.move pc204 l204 fp204 df204 m204 .rdx r204 ((r204 _ (by decide)).trans h204.slot)
  rw [addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at w180
  have same (q) (hq : ¬Within (low e+72) 8 q) (hr : ¬Within (low e+112) 8 q) :
      s209.mem.read q = s.mem.read q := by rw [m204,m199,w190.frame q hr,m185,w180.frame q hq]
  have sv := h.saved.keep ha (f := s209.mem.read) (fun q hq => same q
    (by unfold Within at *;omega) (by unfold Within at *;omega))
  have orig : Original e m s209.mem.read := fun q ns => (same q
    (fun z => ns (localByte ha (by decide) z)) (fun z => ns (localByte ha (by decide) z))).trans (h.original q ns)
  have seed := (preserveSeed (lowFit ha (i := 40) (by decide)) (b := s.mem.read) (f := s209.mem.read)
    (fun q hq => same q (by unfold Within at *;omega) (by unfold Within at *;omega))).trans h.seed
  have keep : Keep s s209 := by
    intro g hg
    have ne1 : g ≠ .rdi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have ne2 : g ≠ .rsi := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    have ne3 : g ≠ .rdx := by intro eq;subst g;simp [sysvCalleeSaved] at hg
    rw [r204 _ ne3,r199 _ ne2,r190,r185 _ ne1,r180]
  refine ⟨_,⟨⟨⟨h209,sv,orig,(keep .rbx (by simp [sysvCalleeSaved])).trans h.idx,(keep .rbp (by simp [sysvCalleeSaved])).trans h.count,
    (keep .r14 (by simp [sysvCalleeSaved])).trans h.out⟩,(keep .r12 (by simp [sysvCalleeSaved])).trans h.number,seed⟩,by decide,?_,?_,?_,?_,?_⟩,
    ((((p180.join p185).join p190).join p199).join p204),keep⟩
  · rw [m204,m199]
    refine Eq.trans (b := u64At s185.mem.read (low e+72)) ?_ w180.value
    apply wordEq (lowFit ha (i := 72) (by decide))
    intro q hq
    rw [w190.frame q (by unfold Within at *;omega),m185]
  · rw [m204,m199];exact w190.value
  · rw [r204 _ (by decide),r199 _ (by decide),r190,x185,h185.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  · rw [r204 _ (by decide),x199,h199.slot];exact (BitVec.ofNat_add (low e+8) 104).symm
  · rw [x204,h204.slot];exact (BitVec.ofNat_add (low e+8) 72).symm

end Lantern.X86_64.ShuffledIndex
