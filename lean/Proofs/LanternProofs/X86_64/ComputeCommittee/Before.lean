import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Branch
import LanternProofs.X86_64.ComputeCommittee.Scalar1

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}




structure Base (e : Env) (m : Memory) (a : Args) (s : Cpu) (i : Nat) extends Ready e a s i where
  input : s.regs.get .rbx = addr a.input
  seed : s.regs.get .rbp = addr a.seed
  work : s.regs.get .r14 = addr a.work
  out : s.regs.get .r9 = addr a.out
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  count : u64At s.mem.read (buf e) = len m a

def prefixLog (e : Env) := setup e ++ [entry e 14 i14,entry e 17 i17,entry e 20 i20,entry e 23 i23,entry e 27 i27,entry e 32 i32,entry e 35 i35]
def prefixAcc (e : Env) (a : Args) := savedAcc e ++
  [rd (a.input+16) 8,wr (buf e) 8,rd a.index 8,rd a.count 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Base e m a t 38 ∧ Segment e e.cpu t (prefixLog e) (prefixAcc e a) ∧
      t.regs.get .rax = addr (len m a) ∧ t.regs.get .rsi = addr (u64At m a.index) ∧
      t.regs.get .rcx = addr (u64At m a.count) := by
  obtain ⟨s14,h14,path,saved,mem,eq⟩ := opening ha
  generalize st14 : X86.step i14 s14 = s17
  obtain ⟨pc14,l14,fp14,df14,m14,x14,r14⟩ := exec14 h14.live st14.symm
  have p14 := single ha h14 i14 rfl (by decide) (by decide) st14.symm (xs := []) (rfl)
  have h17 : Ready e a s17 17 := h14.move pc14 l14 fp14 df14 m14 .rbx r14 ((r14 _ (by decide)).trans h14.slot)
  generalize st17 : X86.step i17 s17 = s20
  obtain ⟨pc17,l17,fp17,df17,m17,x17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by decide) (by decide) st17.symm (xs := []) (rfl)
  have h20 : Ready e a s20 20 := h17.move pc17 l17 fp17 df17 m17 .rbp r17 ((r17 _ (by decide)).trans h17.slot)
  generalize st20 : X86.step i20 s20 = s23
  obtain ⟨pc20,l20,fp20,df20,m20,x20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by decide) (by decide) st20.symm (xs := []) (rfl)
  have h23 : Ready e a s23 23 := h20.move pc20 l20 fp20 df20 m20 .r14 r20 ((r20 _ (by decide)).trans h20.slot)
  have inp : s23.regs.get .rbx = addr a.input := by
    rw [r20 _ (by decide),r17 _ (by decide),x14,eq _ (by decide)]
    exact ha.2.1.argValues 0 (by simp [argsList])
  have ptr23 : s23.regs.get .rbx + 16 = addr (a.input+16) := by rw [inp];exact (BitVec.ofNat_add _ 16).symm
  generalize st23 : X86.step i23 s23 = s27
  obtain ⟨pc23,l23,fp23,df23,m23,x23,r23⟩ := exec23 h23.live st23.symm
  have p23 := single ha h23 i23 rfl (by decide) (by decide) st23.symm (xs := [rd (a.input+16) 8]) (by simp [accessOf,dataAccesses,operandAccess,i23,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr23)
  have h27 : Ready e a s27 27 := h23.move pc23 l23 fp23 df23 m23 .rax r23 ((r23 _ (by decide)).trans h23.slot)
  have cnt : s27.regs.get .rax = addr (len m a) := by
    rw [x23,ptr23,m20,m17,m14,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.inputCount,
      mem.input ha he.inputCount (fun _ => he.inputRead)]
    rfl
  have loc27 : s27.regs.get .rsp + 32 = addr (low e+40) := by
    rw [h27.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
  generalize st27 : X86.step i27 s27 = s32
  obtain ⟨pc27,l27,fp27,df27,m27,r27⟩ := exec27 h27.live st27.symm
  have p27 := single ha h27 i27 rfl (by decide) (by decide) st27.symm (xs := [wr (low e+40) 8]) (by simp [accessOf,dataAccesses,operandAccess,i27,Ea.addr,Ea.offset,wr,Size.bytes];exact loc27)
  rw [loc27] at m27
  obtain ⟨fr27,w27⟩ := stored (k := 40) ha h27.frame _ (by decide) m27
  have h32 : Ready e a s32 32 := h27.store pc27 l27 fp27 df27 r27 fr27 rfl
  have current : Original e m s32.mem.read := by
    intro q no
    rw [w27.frame q (fun sk => no (localByte ha (by decide) sk)),m23,m20,m17,m14]
    exact mem q no
  have ptr32 : s32.regs.get .rdx = addr a.index := by
    rw [r27,r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])
  generalize st32 : X86.step i32 s32 = s35
  obtain ⟨pc32,l32,fp32,df32,m32,x32,r32⟩ := exec32 h32.live st32.symm
  have p32 := single ha h32 i32 rfl (by decide) (by decide) st32.symm (xs := [rd a.index 8]) (by simp [accessOf,dataAccesses,operandAccess,i32,Ea.addr,Ea.offset,ptr32,rd,Size.bytes])
  have h35 : Ready e a s35 35 := h32.move pc32 l32 fp32 df32 m32 .rsi r32 ((r32 _ (by decide)).trans h32.slot)
  have val32 : s35.regs.get .rsi = addr (u64At m a.index) := by
    rw [x32,ptr32,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.indexFit,
      current.input ha he.indexFit (fun _ hq => .inr (.inr (.inl hq)))]
  have ptr35 : s35.regs.get .rcx = addr a.count := by
    rw [r32 _ (by decide),r27,r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 3 (by simp [argsList])
  generalize st35 : X86.step i35 s35 = s38
  obtain ⟨pc35,l35,fp35,df35,m35,x35,r35⟩ := exec35 h35.live st35.symm
  have p35 := single ha h35 i35 rfl (by decide) (by decide) st35.symm (xs := [rd a.count 8]) (by simp [accessOf,dataAccesses,operandAccess,i35,Ea.addr,Ea.offset,ptr35,rd,Size.bytes])
  have h38 : Ready e a s38 38 := h35.move pc35 l35 fp35 df35 m35 .rcx r35 ((r35 _ (by decide)).trans h35.slot)
  have val35 : s38.regs.get .rcx = addr (u64At m a.count) := by
    rw [x35,ptr35,m32,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.countFit,
      current.input ha he.countFit (fun _ hq => .inr (.inr (.inr (.inl hq))))]
  refine ⟨_,⟨h38,?_,?_,?_,?_,?_,?_,?_⟩,path.join ((((((p14.join p17).join p20).join p23).join p27).join p32).join p35),?_,?_,val35⟩
  · rw [r35 _ (by decide),r32 _ (by decide),r27,r23 _ (by decide),inp]
  · rw [r35 _ (by decide),r32 _ (by decide),r27,r23 _ (by decide),r20 _ (by decide),x17,r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])
  · rw [r35 _ (by decide),r32 _ (by decide),r27,r23 _ (by decide),x20,r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 4 (by simp [argsList])
  · rw [r35 _ (by decide),r32 _ (by decide),r27,r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 5 (by simp [argsList])
  · rw [m35,m32]
    apply Saved.keep ha (b := s27.mem.read) (by rw [m23,m20,m17,m14];exact saved)
    intro q hq;exact w27.frame q (by unfold Within at *;omega)
  · rw [m35,m32];exact current
  · rw [m35,m32,buf,u64At,w27.value,cnt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show len m a < 2^64 from GetRandaoMix.u64At_lt _ _)]
  · rw [r35 _ (by decide),r32 _ (by decide),r27,cnt]
  · rw [r35 _ (by decide),val32]

end Lantern.X86_64.ComputeCommittee
