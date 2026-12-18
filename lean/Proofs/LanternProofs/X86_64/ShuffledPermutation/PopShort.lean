import LanternProofs.X86_64.ShuffledPermutation.Scalar13
import LanternProofs.X86_64.ShuffledPermutation.Scalar14
import LanternProofs.X86_64.ShuffledPermutation.Scalar15
import LanternProofs.X86_64.ShuffledPermutation.PopOk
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

def restoreLogShort (e : Env) := [entry e 433 i433,entry e 437 i437,entry e 439 i439,entry e 441 i441,entry e 443 i443,entry e 445 i445,entry e 446 i446]
theorem restoreShort (ha : admitted e m a) (h433 : Ready e a s 433) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 447 ∧ Segment e s t (restoreLogShort e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s433 := s
  generalize st433 : step i433 s433 = s437
  obtain ⟨pc433,l433,fp433,df433,m433,x433,r433⟩ := exec433 h433.live st433.symm
  have p433 := single ha h433 i433 rfl (by decide) (by decide) st433.symm (xs := []) (rfl)
  have slot : s437.regs.get .rsp = sp e 437 := by
    rw [x433,h433.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  have h437 : Ready e a s437 437 := h433.move pc433 l433 fp433 df433 m433 .rsp r433 slot
  generalize st437 : step i437 s437 = s439
  obtain ⟨pc437,l437,fp437,df437,m437,sp437,x437,r437⟩ := exec437 h437.live st437.symm
  have p437 := single ha h437 i437 rfl (by decide) (by decide) st437.symm (xs := [rd (low e+128) 8]) (by change [DataAccess.mk false (s437.regs.get .rsp) 8] = _;rw [h437.slot];rfl)
  have slot437 : s439.regs.get .rsp = sp e 439 := by
    rw [sp437,h437.slot]
    exact (BitVec.ofNat_add (low e+128) 8).symm
  have h439 : Ready e a s439 439 := h437.push pc437 l437 fp437 df437 slot437
    (by unfold Frame;rw [m437];exact h437.frame)
  have val437 : s439.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s437.regs.get .rsp = addr (low e+128) := h437.slot
    rw [x437,loc,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 128) (by decide))).trans (saved 5 (by decide))
  generalize st439 : step i439 s439 = s441
  obtain ⟨pc439,l439,fp439,df439,m439,sp439,x439,r439⟩ := exec439 h439.live st439.symm
  have p439 := single ha h439 i439 rfl (by decide) (by decide) st439.symm (xs := [rd (low e+136) 8]) (by change [DataAccess.mk false (s439.regs.get .rsp) 8] = _;rw [h439.slot];rfl)
  have slot439 : s441.regs.get .rsp = sp e 441 := by
    rw [sp439,h439.slot]
    exact (BitVec.ofNat_add (low e+136) 8).symm
  have h441 : Ready e a s441 441 := h439.push pc439 l439 fp439 df439 slot439
    (by unfold Frame;rw [m439];exact h439.frame)
  have val439 : s441.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s439.regs.get .rsp = addr (low e+136) := h439.slot
    rw [x439,loc,m437,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 136) (by decide))).trans (saved 4 (by decide))
  generalize st441 : step i441 s441 = s443
  obtain ⟨pc441,l441,fp441,df441,m441,sp441,x441,r441⟩ := exec441 h441.live st441.symm
  have p441 := single ha h441 i441 rfl (by decide) (by decide) st441.symm (xs := [rd (low e+144) 8]) (by change [DataAccess.mk false (s441.regs.get .rsp) 8] = _;rw [h441.slot];rfl)
  have slot441 : s443.regs.get .rsp = sp e 443 := by
    rw [sp441,h441.slot]
    exact (BitVec.ofNat_add (low e+144) 8).symm
  have h443 : Ready e a s443 443 := h441.push pc441 l441 fp441 df441 slot441
    (by unfold Frame;rw [m441];exact h441.frame)
  have val441 : s443.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s441.regs.get .rsp = addr (low e+144) := h441.slot
    rw [x441,loc,m439,m437,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 144) (by decide))).trans (saved 3 (by decide))
  generalize st443 : step i443 s443 = s445
  obtain ⟨pc443,l443,fp443,df443,m443,sp443,x443,r443⟩ := exec443 h443.live st443.symm
  have p443 := single ha h443 i443 rfl (by decide) (by decide) st443.symm (xs := [rd (low e+152) 8]) (by change [DataAccess.mk false (s443.regs.get .rsp) 8] = _;rw [h443.slot];rfl)
  have slot443 : s445.regs.get .rsp = sp e 445 := by
    rw [sp443,h443.slot]
    exact (BitVec.ofNat_add (low e+152) 8).symm
  have h445 : Ready e a s445 445 := h443.push pc443 l443 fp443 df443 slot443
    (by unfold Frame;rw [m443];exact h443.frame)
  have val443 : s445.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s443.regs.get .rsp = addr (low e+152) := h443.slot
    rw [x443,loc,m441,m439,m437,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 152) (by decide))).trans (saved 2 (by decide))
  generalize st445 : step i445 s445 = s446
  obtain ⟨pc445,l445,fp445,df445,m445,sp445,x445,r445⟩ := exec445 h445.live st445.symm
  have p445 := single ha h445 i445 rfl (by decide) (by decide) st445.symm (xs := [rd (low e+160) 8]) (by change [DataAccess.mk false (s445.regs.get .rsp) 8] = _;rw [h445.slot];rfl)
  have slot445 : s446.regs.get .rsp = sp e 446 := by
    rw [sp445,h445.slot]
    exact (BitVec.ofNat_add (low e+160) 8).symm
  have h446 : Ready e a s446 446 := h445.push pc445 l445 fp445 df445 slot445
    (by unfold Frame;rw [m445];exact h445.frame)
  have val445 : s446.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s445.regs.get .rsp = addr (low e+160) := h445.slot
    rw [x445,loc,m443,m441,m439,m437,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 160) (by decide))).trans (saved 1 (by decide))
  generalize st446 : step i446 s446 = s447
  obtain ⟨pc446,l446,fp446,df446,m446,sp446,x446,r446⟩ := exec446 h446.live st446.symm
  have p446 := single ha h446 i446 rfl (by decide) (by decide) st446.symm (xs := [rd (low e+168) 8]) (by change [DataAccess.mk false (s446.regs.get .rsp) 8] = _;rw [h446.slot];rfl)
  have slot446 : s447.regs.get .rsp = sp e 447 := by
    rw [sp446,h446.slot]
    change addr (low e+168) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h447 : Ready e a s447 447 := h446.push pc446 l446 fp446 df446 slot446
    (by unfold Frame;rw [m446];exact h446.frame)
  have val446 : s447.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s446.regs.get .rsp = addr (low e+168) := h446.slot
    rw [x446,loc,m445,m443,m441,m439,m437,m433]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 168) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h447,((((((p433.join p437).join p439).join p441).join p443).join p445).join p446),by rw [m446,m445,m443,m441,m439,m437,m433],?_,?_⟩
  · rw [r446 _ (by decide) (by decide),r445 _ (by decide) (by decide),r443 _ (by decide) (by decide),r441 _ (by decide) (by decide),r439 _ (by decide) (by decide),r437 _ (by decide) (by decide),r433 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val446]
    · rw [r446 _ (by decide) (by decide),val445]
    · rw [r446 _ (by decide) (by decide),r445 _ (by decide) (by decide),val443]
    · rw [r446 _ (by decide) (by decide),r445 _ (by decide) (by decide),r443 _ (by decide) (by decide),val441]
    · rw [r446 _ (by decide) (by decide),r445 _ (by decide) (by decide),r443 _ (by decide) (by decide),r441 _ (by decide) (by decide),val439]
    · rw [r446 _ (by decide) (by decide),r445 _ (by decide) (by decide),r443 _ (by decide) (by decide),r441 _ (by decide) (by decide),r439 _ (by decide) (by decide),val437]


end Lantern.X86_64.ShuffledPermutation
