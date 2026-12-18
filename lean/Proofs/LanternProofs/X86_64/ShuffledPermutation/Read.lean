import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Branch
import LanternProofs.X86_64.ShuffledPermutation.Scalar1
import LanternProofs.X86_64.ShuffledPermutation.Scalar2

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




structure Base (e : Env) (m : Memory) (a : Args) (s : Cpu) (i n : Nat) extends Ready e a s i where
  saved : Saved e s.mem.read
  original : Original e m s.mem.read
  count : s.regs.get .rbx = addr n
  seed : s.regs.get .rbp = addr a.seed
  work : s.regs.get .r12 = addr a.work
  out : s.regs.get .r13 = addr a.out

def total (m : Memory) (a : Args) := u64At m a.count

def prefixLog (e : Env) := setup e ++ [entry e 14 i14,entry e 17 i17,entry e 20 i20,entry e 23 i23,entry e 26 i26,entry e 31 i31,entry e 35 i35,entry e 38 i38]
def prefixAcc (e : Env) (a : Args) := savedAcc e ++ [rd a.count 8]

theorem before (he : Entry m a) (ha : admitted e m a) :
    ∃ t, Base e m a t (if total m a ≤ 2^40 then 44 else 408) (total m a) ∧
      Segment e e.cpu t (prefixLog e) (prefixAcc e a) := by
  obtain ⟨s14,h14,path,saved,mem,eq⟩ := opening ha
  have ptr14 : s14.regs.get .rdi = addr a.count := by
    rw [eq _ (by decide)]
    exact ha.2.1.argValues 0 (by simp [argsList])
  generalize st14 : X86.step i14 s14 = s17
  obtain ⟨pc14,l14,fp14,df14,m14,x14,r14⟩ := exec14 h14.live st14.symm
  have p14 := single ha h14 i14 rfl (by decide) (by decide) st14.symm (xs := [rd a.count 8]) (by simp [accessOf,dataAccesses,operandAccess,i14,Ea.addr,Ea.offset,ptr14,rd,Size.bytes])
  have h17 : Ready e a s17 17 := h14.move pc14 l14 fp14 df14 m14 .rbx r14 ((r14 _ (by decide)).trans h14.slot)
  have val14 : s17.regs.get .rbx = addr (u64At m a.count) := by
    rw [x14,ptr14,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) he.countFit,
      mem.input ha he.countFit (fun _ hq => .inl hq)]
  generalize st17 : X86.step i17 s17 = s20
  obtain ⟨pc17,l17,fp17,df17,m17,x17,r17⟩ := exec17 h17.live st17.symm
  have p17 := single ha h17 i17 rfl (by decide) (by decide) st17.symm (xs := []) (rfl)
  have h20 : Ready e a s20 20 := h17.move pc17 l17 fp17 df17 m17 .rbp r17 ((r17 _ (by decide)).trans h17.slot)
  generalize st20 : X86.step i20 s20 = s23
  obtain ⟨pc20,l20,fp20,df20,m20,x20,r20⟩ := exec20 h20.live st20.symm
  have p20 := single ha h20 i20 rfl (by decide) (by decide) st20.symm (xs := []) (rfl)
  have h23 : Ready e a s23 23 := h20.move pc20 l20 fp20 df20 m20 .r12 r20 ((r20 _ (by decide)).trans h20.slot)
  generalize st23 : X86.step i23 s23 = s26
  obtain ⟨pc23,l23,fp23,df23,m23,x23,r23⟩ := exec23 h23.live st23.symm
  have p23 := single ha h23 i23 rfl (by decide) (by decide) st23.symm (xs := []) (rfl)
  have h26 : Ready e a s26 26 := h23.move pc23 l23 fp23 df23 m23 .r13 r23 ((r23 _ (by decide)).trans h23.slot)
  generalize st26 : X86.step i26 s26 = s31
  obtain ⟨pc26,l26,fp26,df26,m26,x26,r26⟩ := exec26 h26.live st26.symm
  have p26 := single ha h26 i26 rfl (by decide) (by decide) st26.symm (xs := []) (rfl)
  have h31 : Ready e a s31 31 := h26.move pc26 l26 fp26 df26 m26 .rax r26 ((r26 _ (by decide)).trans h26.slot)
  generalize st31 : X86.step i31 s31 = s35
  obtain ⟨pc31,l31,fp31,df31,m31,x31,r31⟩ := exec31 h31.live st31.symm
  have p31 := single ha h31 i31 rfl (by decide) (by decide) st31.symm (xs := []) (rfl)
  have h35 : Ready e a s35 35 := h31.move pc31 l31 fp31 df31 m31 .rax r31 ((r31 _ (by decide)).trans h31.slot)
  generalize st35 : X86.step i35 s35 = s38
  obtain ⟨pc35,l35,fp35,df35,m35,cf35,zf35,r35⟩ := exec35 h35.live st35.symm
  have p35 := single ha h35 i35 rfl (by decide) (by decide) st35.symm (xs := []) (rfl)
  have h38 : Ready e a s38 38 := h35.store pc35 l35 fp35 df35 r35 (by unfold Frame;rw [m35];exact h35.frame) rfl

  have cnt : s35.regs.get .rbx = addr (total m a) := by rw [r31 _ (by decide),r26 _ (by decide),r23 _ (by decide),r20 _ (by decide),r17 _ (by decide),val14];rfl
  have lim : s35.regs.get .rax = addr (2^40) := by rw [x31,x26];rfl
  obtain ⟨t,ht,p38,mt,rt⟩ := branch38 ha h38 (total m a ≤ 2^40) (by
    have nz : addr (total m a) - addr (2^40) = 0 ↔ total m a = 2^40 := by
      constructor
      · intro he
        have z := congrArg (· + addr (2^40)) he
        rw [BitVec.sub_add_cancel,show (0 : Val) = 0#64 from rfl,BitVec.zero_add] at z
        have val := congrArg BitVec.toNat z
        rw [BitVec.toNat_ofNat,total,Nat.mod_eq_of_lt (GetRandaoMix.u64At_lt _ _)] at val
        exact val
      · intro he;rw [he,BitVec.sub_self];rfl
    simp [Cc.eval,cf35,zf35,cnt,lim,nz,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show total m a < 2^64 from GetRandaoMix.u64At_lt _ _)]
    rw [show addr (total m a) - addr 1099511627776 = 0#64 ↔ total m a = 2^40 from nz]
    have lim' : total m a < 2^64 := GetRandaoMix.u64At_lt _ _
    omega)
  have mm : t.mem = s14.mem := by rw [mt,m35,m31,m26,m23,m20,m17,m14]
  refine ⟨_,⟨ht,mm.symm ▸ saved,mm.symm ▸ mem,?_,?_,?_,?_⟩,path.join (((((((p14.join p17).join p20).join p23).join p26).join p31).join p35).join p38)⟩
  · rw [rt,r35,cnt]
  · rw [rt,r35,r31 _ (by decide),r26 _ (by decide),r23 _ (by decide),r20 _ (by decide),x17,r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])
  · rw [rt,r35,r31 _ (by decide),r26 _ (by decide),r23 _ (by decide),x20,r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])
  · rw [rt,r35,r31 _ (by decide),r26 _ (by decide),x23,r20 _ (by decide),r17 _ (by decide),r14 _ (by decide),eq _ (by decide)]
    exact ha.2.1.argValues 3 (by simp [argsList])

end Lantern.X86_64.ShuffledPermutation
