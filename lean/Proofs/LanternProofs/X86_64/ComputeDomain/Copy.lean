import LanternProofs.X86_64.ComputeDomain.Opening

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

open Lantern.Reference.ForkDataRoot (Wrote)

theorem wrote (he : Entry m a) (h : Ready e a s i) (v : Nat) (hv : v < 2^(8*n))
    (hn : n = 4 ∨ n = 8) (hi : k+n ≤ 32)
    (mem : t.mem = s.mem.writeN (addr (a.out+k)) (addr v) n) :
    Frame e a t ∧ Wrote s.mem.read t.mem.read (a.out+k) n v := by
  unfold Frame
  rw [mem]
  have fit : Fits (a.out+k) n := by have := he.outFit;unfold Fits at *;omega
  have same := writeN_read_outside_within s.mem (addr v) n _ fit
  refine ⟨fun q nw ns => (same q (fun z => nw (.inr (by unfold Within at *;omega)))).trans
    (h.frame q nw ns),?_,same⟩
  have small : v < 2^64 := by
    have := hn
    rcases this with rfl|rfl <;> omega
  rw [readLE_writeN _ _ _ _ fit (by omega),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    show 256^n = 2^(8*n) by rw [Nat.pow_mul],Nat.mod_eq_of_lt hv]

theorem loadD (mem : Mem) (fit : Fits p 4) :
    Value.trunc .d (mem.readSize .d (addr p)) = addr (u32At mem.read p) := by
  have eq : (mem.readSize .d (addr p)).toNat = u32At mem.read p :=
    readN_toNat_eq_readLE _ _ _ 4 (fun _ => rfl) fit (by decide)
  have bound : u32At mem.read p < 2^32 := readLE_lt _ _ _
  rw [truncated _ (by rw [eq];exact bound),← eq]
  simp [addr]

theorem readSaved (s : Cpu) (x : Nat) (fit : Fits p 8) (val : u64At s.mem.read p = x) :
    s.mem.readSize .q (addr p) = addr x := by
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit,val]

def restoreLog (e : Env) := [entry e 37 i37,entry e 41 i41]
def restoreAcc (e : Env) := [rd (low e+8) 8,rd (low e+16) 8]
theorem restore (ha : admitted e m a) (h : Ready e a s 37) (z : Saved e a s.mem.read) :
    ∃ t, Ready e a t 46 ∧ Segment e s t (restoreLog e) (restoreAcc e) ∧ t.mem = s.mem ∧
      t.regs.get .rax = addr a.kind ∧ t.regs.get .rcx = addr a.out := by
  generalize st : step i37 s = u
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec37 h.live st.symm
  have slot : s.regs.get .rsp = addr (low e+8) := h.slot
  have w := single ha h i37 rfl (by decide) (by decide) st.symm (xs := [rd (low e+8) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i37,Ea.addr,Ea.offset,slot,rd,Size.bytes])
  have g : Ready e a u 41 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans slot)
  generalize st' : step i41 u = t
  obtain ⟨pc',l',fp',df',mem',y,reg'⟩ := exec41 g.live st'.symm
  have loc : u.regs.get .rsp + 8 = addr (low e+16) := by rw [g.slot];exact (BitVec.ofNat_add _ 8).symm
  have w' := single ha g i41 rfl (by decide) (by decide) st'.symm (xs := [rd (low e+16) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i41,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  have next : Ready e a t 46 := g.move pc' l' fp' df' mem' .rcx (by simp [sysvCalleeSaved]) reg'
    ((reg' _ (by decide)).trans g.slot)
  refine ⟨_,next,w.join w',mem'.trans mem,?_,?_⟩
  · rw [reg' _ (by decide),x,slot];exact readSaved _ _ (lowFit ha (by decide : 8+8 ≤ 72)) z.kind
  · rw [y,loc,mem];exact readSaved _ _ (lowFit ha (by decide : 16+8 ≤ 72)) z.out

theorem copy46 (he : Entry m a) (ha : admitted e m a) (h : Ready e a s 46)
    (kind : s.regs.get .rax = addr a.kind) (out : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a t 50 ∧ Segment e s t [entry e 46 i46,entry e 48 i48]
      [rd a.kind 4,wr (a.out+0) 4] ∧
      Wrote s.mem.read t.mem.read (a.out+0) 4 (readLE s.mem.read a.kind 4) ∧
      t.regs.get .rcx = addr a.out := by
  have loc : s.regs.get .rax = addr a.kind := by
    exact kind
  generalize st : step i46 s = u
  have w := single ha h i46 rfl (by decide) (by decide) st.symm (xs := [rd a.kind 4])
    (by simp [accessOf,dataAccesses,operandAccess,i46,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec46 h.live st.symm
  have g : Ready e a u 48 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans h.slot)
  have fit : Fits a.kind 4 := he.kindFit
  have v : u.regs.get .rax = addr (readLE s.mem.read a.kind 4) := by
    rw [x,loc];exact loadD _ fit
  have dest : u.regs.get .rcx = addr (a.out+0) := by
    rw [reg _ (by decide),out];rfl
  generalize st' : step i48 u = t
  have w' := single ha g i48 rfl (by decide) (by decide) st'.symm (xs := [wr (a.out+0) 4])
    (by simp [accessOf,dataAccesses,operandAccess,i48,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)
  obtain ⟨pc',l',fp',df',mem',regs⟩ := exec48 g.live st'.symm
  have small : readLE s.mem.read a.kind 4 < 2^32 := readLE_lt _ _ _
  have low32 : u.getReg .d .rax = addr (readLE s.mem.read a.kind 4) := by
    change Value.trunc .d (u.regs.get .rax) = _
    rw [v,truncated _ (by rw [BitVec.toNat_ofNat];omega)]
  rw [dest,low32] at mem'
  obtain ⟨fr,z⟩ := wrote (k := 0) (n := 4) he g _ small (by decide) (by decide) (t := t) mem'
  rw [mem] at z
  exact ⟨_,g.store pc' l' fp' df' regs fr rfl,w.join w',z,by rw [regs,reg _ (by decide),out]⟩

theorem copy50 (he : Entry m a) (ha : admitted e m a) (h : Ready e a s 50)
    (out : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a t 59 ∧ Segment e s t [entry e 50 i50,entry e 55 i55]
      [rd (dst e+0) 8,wr (a.out+4) 8] ∧
      Wrote s.mem.read t.mem.read (a.out+4) 8 (readLE s.mem.read (dst e+0) 8) ∧
      t.regs.get .rcx = addr a.out := by
  have loc : s.regs.get .rsp + 16 = addr (dst e+0) := by
    rw [h.slot];exact (BitVec.ofNat_add (low e+8) 16).symm
  generalize st : step i50 s = u
  have w := single ha h i50 rfl (by decide) (by decide) st.symm (xs := [rd (dst e+0) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i50,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec50 h.live st.symm
  have g : Ready e a u 55 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans h.slot)
  have fit : Fits (dst e+0) 8 := lowFit ha (i := 24) (by decide)
  have v : u.regs.get .rax = addr (readLE s.mem.read (dst e+0) 8) := by
    rw [x,loc];exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have dest : u.regs.get .rcx + 4 = addr (a.out+4) := by
    rw [reg _ (by decide),out];exact (BitVec.ofNat_add _ _).symm
  generalize st' : step i55 u = t
  have w' := single ha g i55 rfl (by decide) (by decide) st'.symm (xs := [wr (a.out+4) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i55,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)
  obtain ⟨pc',l',fp',df',mem',regs⟩ := exec55 g.live st'.symm
  have small : readLE s.mem.read (dst e+0) 8 < 2^64 := readLE_lt _ _ _
  rw [dest,v] at mem'
  obtain ⟨fr,z⟩ := wrote (k := 4) (n := 8) he g _ small (by decide) (by decide) (t := t) mem'
  rw [mem] at z
  exact ⟨_,g.store pc' l' fp' df' regs fr rfl,w.join w',z,by rw [regs,reg _ (by decide),out]⟩

theorem copy59 (he : Entry m a) (ha : admitted e m a) (h : Ready e a s 59)
    (out : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a t 68 ∧ Segment e s t [entry e 59 i59,entry e 64 i64]
      [rd (dst e+8) 8,wr (a.out+12) 8] ∧
      Wrote s.mem.read t.mem.read (a.out+12) 8 (readLE s.mem.read (dst e+8) 8) ∧
      t.regs.get .rcx = addr a.out := by
  have loc : s.regs.get .rsp + 24 = addr (dst e+8) := by
    rw [h.slot];exact (BitVec.ofNat_add (low e+8) 24).symm
  generalize st : step i59 s = u
  have w := single ha h i59 rfl (by decide) (by decide) st.symm (xs := [rd (dst e+8) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i59,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec59 h.live st.symm
  have g : Ready e a u 64 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans h.slot)
  have fit : Fits (dst e+8) 8 := lowFit ha (i := 32) (by decide)
  have v : u.regs.get .rax = addr (readLE s.mem.read (dst e+8) 8) := by
    rw [x,loc];exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have dest : u.regs.get .rcx + 12 = addr (a.out+12) := by
    rw [reg _ (by decide),out];exact (BitVec.ofNat_add _ _).symm
  generalize st' : step i64 u = t
  have w' := single ha g i64 rfl (by decide) (by decide) st'.symm (xs := [wr (a.out+12) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i64,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)
  obtain ⟨pc',l',fp',df',mem',regs⟩ := exec64 g.live st'.symm
  have small : readLE s.mem.read (dst e+8) 8 < 2^64 := readLE_lt _ _ _
  rw [dest,v] at mem'
  obtain ⟨fr,z⟩ := wrote (k := 12) (n := 8) he g _ small (by decide) (by decide) (t := t) mem'
  rw [mem] at z
  exact ⟨_,g.store pc' l' fp' df' regs fr rfl,w.join w',z,by rw [regs,reg _ (by decide),out]⟩

theorem copy68 (he : Entry m a) (ha : admitted e m a) (h : Ready e a s 68)
    (out : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a t 77 ∧ Segment e s t [entry e 68 i68,entry e 73 i73]
      [rd (dst e+16) 8,wr (a.out+20) 8] ∧
      Wrote s.mem.read t.mem.read (a.out+20) 8 (readLE s.mem.read (dst e+16) 8) ∧
      t.regs.get .rcx = addr a.out := by
  have loc : s.regs.get .rsp + 32 = addr (dst e+16) := by
    rw [h.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  generalize st : step i68 s = u
  have w := single ha h i68 rfl (by decide) (by decide) st.symm (xs := [rd (dst e+16) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i68,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec68 h.live st.symm
  have g : Ready e a u 73 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans h.slot)
  have fit : Fits (dst e+16) 8 := lowFit ha (i := 40) (by decide)
  have v : u.regs.get .rax = addr (readLE s.mem.read (dst e+16) 8) := by
    rw [x,loc];exact readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) fit
  have dest : u.regs.get .rcx + 20 = addr (a.out+20) := by
    rw [reg _ (by decide),out];exact (BitVec.ofNat_add _ _).symm
  generalize st' : step i73 u = t
  have w' := single ha g i73 rfl (by decide) (by decide) st'.symm (xs := [wr (a.out+20) 8])
    (by simp [accessOf,dataAccesses,operandAccess,i73,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)
  obtain ⟨pc',l',fp',df',mem',regs⟩ := exec73 g.live st'.symm
  have small : readLE s.mem.read (dst e+16) 8 < 2^64 := readLE_lt _ _ _
  rw [dest,v] at mem'
  obtain ⟨fr,z⟩ := wrote (k := 20) (n := 8) he g _ small (by decide) (by decide) (t := t) mem'
  rw [mem] at z
  exact ⟨_,g.store pc' l' fp' df' regs fr rfl,w.join w',z,by rw [regs,reg _ (by decide),out]⟩

theorem copy77 (he : Entry m a) (ha : admitted e m a) (h : Ready e a s 77)
    (out : s.regs.get .rcx = addr a.out) :
    ∃ t, Ready e a t 84 ∧ Segment e s t [entry e 77 i77,entry e 81 i81]
      [rd (dst e+24) 4,wr (a.out+28) 4] ∧
      Wrote s.mem.read t.mem.read (a.out+28) 4 (readLE s.mem.read (dst e+24) 4) ∧
      t.regs.get .rcx = addr a.out := by
  have loc : s.regs.get .rsp + 40 = addr (dst e+24) := by
    rw [h.slot];exact (BitVec.ofNat_add (low e+8) 40).symm
  generalize st : step i77 s = u
  have w := single ha h i77 rfl (by decide) (by decide) st.symm (xs := [rd (dst e+24) 4])
    (by simp [accessOf,dataAccesses,operandAccess,i77,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  obtain ⟨pc,l,fp,df,mem,x,reg⟩ := exec77 h.live st.symm
  have g : Ready e a u 81 := h.move pc l fp df mem .rax (by simp [sysvCalleeSaved]) reg
    ((reg _ (by decide)).trans h.slot)
  have fit : Fits (dst e+24) 4 := lowFit ha (i := 48) (by decide)
  have v : u.regs.get .rax = addr (readLE s.mem.read (dst e+24) 4) := by
    rw [x,loc];exact loadD _ fit
  have dest : u.regs.get .rcx + 28 = addr (a.out+28) := by
    rw [reg _ (by decide),out];exact (BitVec.ofNat_add _ _).symm
  generalize st' : step i81 u = t
  have w' := single ha g i81 rfl (by decide) (by decide) st'.symm (xs := [wr (a.out+28) 4])
    (by simp [accessOf,dataAccesses,operandAccess,i81,Ea.addr,Ea.offset,wr,Size.bytes];exact dest)
  obtain ⟨pc',l',fp',df',mem',regs⟩ := exec81 g.live st'.symm
  have small : readLE s.mem.read (dst e+24) 4 < 2^32 := readLE_lt _ _ _
  have low32 : u.getReg .d .rax = addr (readLE s.mem.read (dst e+24) 4) := by
    change Value.trunc .d (u.regs.get .rax) = _
    rw [v,truncated _ (by rw [BitVec.toNat_ofNat];omega)]
  rw [dest,low32] at mem'
  obtain ⟨fr,z⟩ := wrote (k := 28) (n := 4) he g _ small (by decide) (by decide) (t := t) mem'
  rw [mem] at z
  exact ⟨_,g.store pc' l' fp' df' regs fr rfl,w.join w',z,by rw [regs,reg _ (by decide),out]⟩

end Lantern.X86_64.ComputeDomain
