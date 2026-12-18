import LanternProofs.X86_64.ShuffledIndex.Branch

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



structure Base (e : Env) (m : Memory) (a : Args) (s : Cpu) (i v : Nat) extends Ready e a s i where
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  idx : s.regs.get .rbx = addr v
  count : s.regs.get .rbp = addr (u64At m a.count)
  out : s.regs.get .r14 = addr a.out

def start (m : Memory) (a : Args) := u64At m a.index
def total (m : Memory) (a : Args) := u64At m a.count

def prefixLog (e : Env) := setup e ++ [entry e 14 i14,entry e 17 i17,entry e 20 i20,entry e 23 i23,entry e 26 i26]
def prefixAcc (e : Env) (a : Args) := savedAcc e ++ [rd a.index 8,rd a.count 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Base e m a t (if start m a < total m a then 32 else 271) (start m a) ∧
      Segment e e.cpu t (prefixLog e) (prefixAcc e a) ∧ t.regs.get .rdx = addr a.seed := by
  obtain ⟨s14,h14,path,saved,mem,eq⟩ := opening ha
  have ptr14 : s14.regs.get .rdi = addr a.index := by
    rw [eq _ (by decide)]
    exact ha.2.1.argValues 0 (by simp [argsList])
  generalize st14 : X86.step i14 s14 = s17
  obtain ⟨pc14,l14,fp14,df14,m14,x14,r14⟩ := exec14 h14.live st14.symm
  have p14 := single ha h14 i14 rfl (by decide) (by decide) st14.symm (xs := [rd a.index 8]) (by simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,ptr14,rd,Size.bytes])
  have h17 : Ready e a s17 17 := h14.move pc14 l14 fp14 df14 m14 .rbx r14 ((r14 _ (by decide)).trans h14.slot)
  have val14 : s17.regs.get .rbx = addr (u64At m a.index) := by
    rw [x14,ptr14,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.indexFit,
      mem.input ha he.indexFit (fun _ hq => .inl hq)]
  have ptr17 : s17.regs.get .rsi = addr a.count := by
    rw [r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])
  generalize st17 : X86.step i17 s17 = s20
  obtain ⟨pc17,l17,fp17,df17,m17,x17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by decide) (by decide) st17.symm (xs := [rd a.count 8]) (by simp [accessOf,dataAccesses,operandAccess,i17,Ea.addr,Ea.offset,ptr17,rd,Size.bytes])
  have h20 : Ready e a s20 20 := h17.move pc17 l17 fp17 df17 m17 .rbp r17 ((r17 _ (by decide)).trans h17.slot)
  have val17 : s20.regs.get .rbp = addr (u64At m a.count) := by
    rw [x17,ptr17,m14,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.countFit,
      mem.input ha he.countFit (fun _ hq => .inr (.inl hq))]
  generalize st20 : X86.step i20 s20 = s23
  obtain ⟨pc20,l20,fp20,df20,m20,x20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by decide) (by decide) st20.symm (xs := []) (rfl)
  have h23 : Ready e a s23 23 := h20.move pc20 l20 fp20 df20 m20 .r14 r20 ((r20 _ (by decide)).trans h20.slot)
  generalize st23 : X86.step i23 s23 = s26
  obtain ⟨pc23,l23,fp23,df23,m23,cf23,r23⟩ := exec23 h23.live st23.symm
  have p23 := single ha h23 i23 rfl (by decide) (by decide) st23.symm (xs := []) (rfl)
  have h26 : Ready e a s26 26 := h23.store pc23 l23 fp23 df23 r23 (by unfold Frame;rw [m23];exact h23.frame) rfl
  have ix : s23.regs.get .rbx = addr (start m a) := by rw [r20 _ (by decide),r17 _ (by decide),val14];rfl
  have ct : s23.regs.get .rbp = addr (total m a) := by rw [r20 _ (by decide),val17];rfl
  obtain ⟨t,ht,p26,mt,rt⟩ := branch26 ha h26 (start m a < total m a) (by
    simp [Cc.eval,cf23,ix,ct,start,total,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (u64At_lt _ _)])
  have mm : t.mem = s14.mem := by rw [mt,m23,m20,m17,m14]
  refine ⟨_,⟨ht,mm.symm ▸ saved,mm.symm ▸ mem,?_,?_,?_⟩,path.join ((((p14.join p17).join p20).join p23).join p26),?_⟩
  · rw [rt,r23,ix]
  · rw [rt,r23,ct];rfl
  · rw [rt,r23,x20,r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 4 (by simp [argsList])
  · rw [rt,r23,r20 _ (by decide),r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])

end Lantern.X86_64.ShuffledIndex
