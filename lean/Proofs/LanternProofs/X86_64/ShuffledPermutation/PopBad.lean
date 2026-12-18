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

def restoreLogBad (e : Env) := [entry e 413 i413,entry e 417 i417,entry e 419 i419,entry e 421 i421,entry e 423 i423,entry e 425 i425,entry e 426 i426]
theorem restoreBad (ha : admitted e m a) (h413 : Ready e a s 413) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 427 ∧ Segment e s t (restoreLogBad e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s413 := s
  generalize st413 : step i413 s413 = s417
  obtain ⟨pc413,l413,fp413,df413,m413,x413,r413⟩ := exec413 h413.live st413.symm
  have p413 := single ha h413 i413 rfl (by decide) (by decide) st413.symm (xs := []) (rfl)
  have slot : s417.regs.get .rsp = sp e 417 := by
    rw [x413,h413.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  have h417 : Ready e a s417 417 := h413.move pc413 l413 fp413 df413 m413 .rsp r413 slot
  generalize st417 : step i417 s417 = s419
  obtain ⟨pc417,l417,fp417,df417,m417,sp417,x417,r417⟩ := exec417 h417.live st417.symm
  have p417 := single ha h417 i417 rfl (by decide) (by decide) st417.symm (xs := [rd (low e+128) 8]) (by change [DataAccess.mk false (s417.regs.get .rsp) 8] = _;rw [h417.slot];rfl)
  have slot417 : s419.regs.get .rsp = sp e 419 := by
    rw [sp417,h417.slot]
    exact (BitVec.ofNat_add (low e+128) 8).symm
  have h419 : Ready e a s419 419 := h417.push pc417 l417 fp417 df417 slot417
    (by unfold Frame;rw [m417];exact h417.frame)
  have val417 : s419.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s417.regs.get .rsp = addr (low e+128) := h417.slot
    rw [x417,loc,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 128) (by decide))).trans (saved 5 (by decide))
  generalize st419 : step i419 s419 = s421
  obtain ⟨pc419,l419,fp419,df419,m419,sp419,x419,r419⟩ := exec419 h419.live st419.symm
  have p419 := single ha h419 i419 rfl (by decide) (by decide) st419.symm (xs := [rd (low e+136) 8]) (by change [DataAccess.mk false (s419.regs.get .rsp) 8] = _;rw [h419.slot];rfl)
  have slot419 : s421.regs.get .rsp = sp e 421 := by
    rw [sp419,h419.slot]
    exact (BitVec.ofNat_add (low e+136) 8).symm
  have h421 : Ready e a s421 421 := h419.push pc419 l419 fp419 df419 slot419
    (by unfold Frame;rw [m419];exact h419.frame)
  have val419 : s421.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s419.regs.get .rsp = addr (low e+136) := h419.slot
    rw [x419,loc,m417,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 136) (by decide))).trans (saved 4 (by decide))
  generalize st421 : step i421 s421 = s423
  obtain ⟨pc421,l421,fp421,df421,m421,sp421,x421,r421⟩ := exec421 h421.live st421.symm
  have p421 := single ha h421 i421 rfl (by decide) (by decide) st421.symm (xs := [rd (low e+144) 8]) (by change [DataAccess.mk false (s421.regs.get .rsp) 8] = _;rw [h421.slot];rfl)
  have slot421 : s423.regs.get .rsp = sp e 423 := by
    rw [sp421,h421.slot]
    exact (BitVec.ofNat_add (low e+144) 8).symm
  have h423 : Ready e a s423 423 := h421.push pc421 l421 fp421 df421 slot421
    (by unfold Frame;rw [m421];exact h421.frame)
  have val421 : s423.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s421.regs.get .rsp = addr (low e+144) := h421.slot
    rw [x421,loc,m419,m417,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 144) (by decide))).trans (saved 3 (by decide))
  generalize st423 : step i423 s423 = s425
  obtain ⟨pc423,l423,fp423,df423,m423,sp423,x423,r423⟩ := exec423 h423.live st423.symm
  have p423 := single ha h423 i423 rfl (by decide) (by decide) st423.symm (xs := [rd (low e+152) 8]) (by change [DataAccess.mk false (s423.regs.get .rsp) 8] = _;rw [h423.slot];rfl)
  have slot423 : s425.regs.get .rsp = sp e 425 := by
    rw [sp423,h423.slot]
    exact (BitVec.ofNat_add (low e+152) 8).symm
  have h425 : Ready e a s425 425 := h423.push pc423 l423 fp423 df423 slot423
    (by unfold Frame;rw [m423];exact h423.frame)
  have val423 : s425.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s423.regs.get .rsp = addr (low e+152) := h423.slot
    rw [x423,loc,m421,m419,m417,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 152) (by decide))).trans (saved 2 (by decide))
  generalize st425 : step i425 s425 = s426
  obtain ⟨pc425,l425,fp425,df425,m425,sp425,x425,r425⟩ := exec425 h425.live st425.symm
  have p425 := single ha h425 i425 rfl (by decide) (by decide) st425.symm (xs := [rd (low e+160) 8]) (by change [DataAccess.mk false (s425.regs.get .rsp) 8] = _;rw [h425.slot];rfl)
  have slot425 : s426.regs.get .rsp = sp e 426 := by
    rw [sp425,h425.slot]
    exact (BitVec.ofNat_add (low e+160) 8).symm
  have h426 : Ready e a s426 426 := h425.push pc425 l425 fp425 df425 slot425
    (by unfold Frame;rw [m425];exact h425.frame)
  have val425 : s426.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s425.regs.get .rsp = addr (low e+160) := h425.slot
    rw [x425,loc,m423,m421,m419,m417,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 160) (by decide))).trans (saved 1 (by decide))
  generalize st426 : step i426 s426 = s427
  obtain ⟨pc426,l426,fp426,df426,m426,sp426,x426,r426⟩ := exec426 h426.live st426.symm
  have p426 := single ha h426 i426 rfl (by decide) (by decide) st426.symm (xs := [rd (low e+168) 8]) (by change [DataAccess.mk false (s426.regs.get .rsp) 8] = _;rw [h426.slot];rfl)
  have slot426 : s427.regs.get .rsp = sp e 427 := by
    rw [sp426,h426.slot]
    change addr (low e+168) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h427 : Ready e a s427 427 := h426.push pc426 l426 fp426 df426 slot426
    (by unfold Frame;rw [m426];exact h426.frame)
  have val426 : s427.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s426.regs.get .rsp = addr (low e+168) := h426.slot
    rw [x426,loc,m425,m423,m421,m419,m417,m413]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 168) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h427,((((((p413.join p417).join p419).join p421).join p423).join p425).join p426),by rw [m426,m425,m423,m421,m419,m417,m413],?_,?_⟩
  · rw [r426 _ (by decide) (by decide),r425 _ (by decide) (by decide),r423 _ (by decide) (by decide),r421 _ (by decide) (by decide),r419 _ (by decide) (by decide),r417 _ (by decide) (by decide),r413 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val426]
    · rw [r426 _ (by decide) (by decide),val425]
    · rw [r426 _ (by decide) (by decide),r425 _ (by decide) (by decide),val423]
    · rw [r426 _ (by decide) (by decide),r425 _ (by decide) (by decide),r423 _ (by decide) (by decide),val421]
    · rw [r426 _ (by decide) (by decide),r425 _ (by decide) (by decide),r423 _ (by decide) (by decide),r421 _ (by decide) (by decide),val419]
    · rw [r426 _ (by decide) (by decide),r425 _ (by decide) (by decide),r423 _ (by decide) (by decide),r421 _ (by decide) (by decide),r419 _ (by decide) (by decide),val417]


end Lantern.X86_64.ShuffledPermutation
