import LanternProofs.X86_64.ShuffledPermutation.Scalar13
import LanternProofs.X86_64.ShuffledPermutation.Scalar14
import LanternProofs.X86_64.ShuffledPermutation.Scalar15
import LanternProofs.X86_64.ShuffledPermutation.Enter
import LanternProofs.X86_64.ShuffledPermutation.Scalar12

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

def restoreLogOk (e : Env) := [entry e 393 i393,entry e 397 i397,entry e 399 i399,entry e 401 i401,entry e 403 i403,entry e 405 i405,entry e 406 i406]
def restoreAcc (e : Env) := [rd (low e+128) 8,rd (low e+136) 8,rd (low e+144) 8,rd (low e+152) 8,rd (low e+160) 8,rd (low e+168) 8]

theorem restoreOk (ha : admitted e m a) (h393 : Ready e a s 393) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 407 ∧ Segment e s t (restoreLogOk e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s393 := s
  generalize st393 : step i393 s393 = s397
  obtain ⟨pc393,l393,fp393,df393,m393,x393,r393⟩ := exec393 h393.live st393.symm
  have p393 := single ha h393 i393 rfl (by decide) (by decide) st393.symm (xs := []) (rfl)
  have slot : s397.regs.get .rsp = sp e 397 := by
    rw [x393,h393.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  have h397 : Ready e a s397 397 := h393.move pc393 l393 fp393 df393 m393 .rsp r393 slot
  generalize st397 : step i397 s397 = s399
  obtain ⟨pc397,l397,fp397,df397,m397,sp397,x397,r397⟩ := exec397 h397.live st397.symm
  have p397 := single ha h397 i397 rfl (by decide) (by decide) st397.symm (xs := [rd (low e+128) 8]) (by change [DataAccess.mk false (s397.regs.get .rsp) 8] = _;rw [h397.slot];rfl)
  have slot397 : s399.regs.get .rsp = sp e 399 := by
    rw [sp397,h397.slot]
    exact (BitVec.ofNat_add (low e+128) 8).symm
  have h399 : Ready e a s399 399 := h397.push pc397 l397 fp397 df397 slot397
    (by unfold Frame;rw [m397];exact h397.frame)
  have val397 : s399.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s397.regs.get .rsp = addr (low e+128) := h397.slot
    rw [x397,loc,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 128) (by decide))).trans (saved 5 (by decide))
  generalize st399 : step i399 s399 = s401
  obtain ⟨pc399,l399,fp399,df399,m399,sp399,x399,r399⟩ := exec399 h399.live st399.symm
  have p399 := single ha h399 i399 rfl (by decide) (by decide) st399.symm (xs := [rd (low e+136) 8]) (by change [DataAccess.mk false (s399.regs.get .rsp) 8] = _;rw [h399.slot];rfl)
  have slot399 : s401.regs.get .rsp = sp e 401 := by
    rw [sp399,h399.slot]
    exact (BitVec.ofNat_add (low e+136) 8).symm
  have h401 : Ready e a s401 401 := h399.push pc399 l399 fp399 df399 slot399
    (by unfold Frame;rw [m399];exact h399.frame)
  have val399 : s401.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s399.regs.get .rsp = addr (low e+136) := h399.slot
    rw [x399,loc,m397,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 136) (by decide))).trans (saved 4 (by decide))
  generalize st401 : step i401 s401 = s403
  obtain ⟨pc401,l401,fp401,df401,m401,sp401,x401,r401⟩ := exec401 h401.live st401.symm
  have p401 := single ha h401 i401 rfl (by decide) (by decide) st401.symm (xs := [rd (low e+144) 8]) (by change [DataAccess.mk false (s401.regs.get .rsp) 8] = _;rw [h401.slot];rfl)
  have slot401 : s403.regs.get .rsp = sp e 403 := by
    rw [sp401,h401.slot]
    exact (BitVec.ofNat_add (low e+144) 8).symm
  have h403 : Ready e a s403 403 := h401.push pc401 l401 fp401 df401 slot401
    (by unfold Frame;rw [m401];exact h401.frame)
  have val401 : s403.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s401.regs.get .rsp = addr (low e+144) := h401.slot
    rw [x401,loc,m399,m397,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 144) (by decide))).trans (saved 3 (by decide))
  generalize st403 : step i403 s403 = s405
  obtain ⟨pc403,l403,fp403,df403,m403,sp403,x403,r403⟩ := exec403 h403.live st403.symm
  have p403 := single ha h403 i403 rfl (by decide) (by decide) st403.symm (xs := [rd (low e+152) 8]) (by change [DataAccess.mk false (s403.regs.get .rsp) 8] = _;rw [h403.slot];rfl)
  have slot403 : s405.regs.get .rsp = sp e 405 := by
    rw [sp403,h403.slot]
    exact (BitVec.ofNat_add (low e+152) 8).symm
  have h405 : Ready e a s405 405 := h403.push pc403 l403 fp403 df403 slot403
    (by unfold Frame;rw [m403];exact h403.frame)
  have val403 : s405.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s403.regs.get .rsp = addr (low e+152) := h403.slot
    rw [x403,loc,m401,m399,m397,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 152) (by decide))).trans (saved 2 (by decide))
  generalize st405 : step i405 s405 = s406
  obtain ⟨pc405,l405,fp405,df405,m405,sp405,x405,r405⟩ := exec405 h405.live st405.symm
  have p405 := single ha h405 i405 rfl (by decide) (by decide) st405.symm (xs := [rd (low e+160) 8]) (by change [DataAccess.mk false (s405.regs.get .rsp) 8] = _;rw [h405.slot];rfl)
  have slot405 : s406.regs.get .rsp = sp e 406 := by
    rw [sp405,h405.slot]
    exact (BitVec.ofNat_add (low e+160) 8).symm
  have h406 : Ready e a s406 406 := h405.push pc405 l405 fp405 df405 slot405
    (by unfold Frame;rw [m405];exact h405.frame)
  have val405 : s406.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s405.regs.get .rsp = addr (low e+160) := h405.slot
    rw [x405,loc,m403,m401,m399,m397,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 160) (by decide))).trans (saved 1 (by decide))
  generalize st406 : step i406 s406 = s407
  obtain ⟨pc406,l406,fp406,df406,m406,sp406,x406,r406⟩ := exec406 h406.live st406.symm
  have p406 := single ha h406 i406 rfl (by decide) (by decide) st406.symm (xs := [rd (low e+168) 8]) (by change [DataAccess.mk false (s406.regs.get .rsp) 8] = _;rw [h406.slot];rfl)
  have slot406 : s407.regs.get .rsp = sp e 407 := by
    rw [sp406,h406.slot]
    change addr (low e+168) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h407 : Ready e a s407 407 := h406.push pc406 l406 fp406 df406 slot406
    (by unfold Frame;rw [m406];exact h406.frame)
  have val406 : s407.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s406.regs.get .rsp = addr (low e+168) := h406.slot
    rw [x406,loc,m405,m403,m401,m399,m397,m393]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 168) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h407,((((((p393.join p397).join p399).join p401).join p403).join p405).join p406),by rw [m406,m405,m403,m401,m399,m397,m393],?_,?_⟩
  · rw [r406 _ (by decide) (by decide),r405 _ (by decide) (by decide),r403 _ (by decide) (by decide),r401 _ (by decide) (by decide),r399 _ (by decide) (by decide),r397 _ (by decide) (by decide),r393 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val406]
    · rw [r406 _ (by decide) (by decide),val405]
    · rw [r406 _ (by decide) (by decide),r405 _ (by decide) (by decide),val403]
    · rw [r406 _ (by decide) (by decide),r405 _ (by decide) (by decide),r403 _ (by decide) (by decide),val401]
    · rw [r406 _ (by decide) (by decide),r405 _ (by decide) (by decide),r403 _ (by decide) (by decide),r401 _ (by decide) (by decide),val399]
    · rw [r406 _ (by decide) (by decide),r405 _ (by decide) (by decide),r403 _ (by decide) (by decide),r401 _ (by decide) (by decide),r399 _ (by decide) (by decide),val397]


end Lantern.X86_64.ShuffledPermutation
