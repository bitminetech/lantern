import LanternProofs.X86_64.ShuffledIndex.Enter
import LanternProofs.X86_64.ShuffledIndex.Scalar10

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

def restoreLogOk (e : Env) := [entry e 256 i256,entry e 260 i260,entry e 262 i262,entry e 264 i264,entry e 266 i266,entry e 268 i268,entry e 269 i269]
def restoreAcc (e : Env) := [rd (low e+128) 8,rd (low e+136) 8,rd (low e+144) 8,rd (low e+152) 8,rd (low e+160) 8,rd (low e+168) 8]

theorem restoreOk (ha : admitted e m a) (h256 : Ready e a s 256) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 270 ∧ Segment e s t (restoreLogOk e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s256 := s
  generalize st256 : step i256 s256 = s260
  obtain ⟨pc256,l256,fp256,df256,m256,x256,r256⟩ := exec256 h256.live st256.symm
  have p256 := single ha h256 i256 rfl (by decide) (by decide) st256.symm (xs := []) (rfl)
  have slot : s260.regs.get .rsp = sp e 260 := by
    rw [x256,h256.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  have h260 : Ready e a s260 260 := h256.move pc256 l256 fp256 df256 m256 .rsp r256 slot
  generalize st260 : step i260 s260 = s262
  obtain ⟨pc260,l260,fp260,df260,m260,sp260,x260,r260⟩ := exec260 h260.live st260.symm
  have p260 := single ha h260 i260 rfl (by decide) (by decide) st260.symm (xs := [rd (low e+128) 8]) (by change [DataAccess.mk false (s260.regs.get .rsp) 8] = _;rw [h260.slot];rfl)
  have slot260 : s262.regs.get .rsp = sp e 262 := by
    rw [sp260,h260.slot]
    exact (BitVec.ofNat_add (low e+128) 8).symm
  have h262 : Ready e a s262 262 := h260.push pc260 l260 fp260 df260 slot260
    (by unfold Frame;rw [m260];exact h260.frame)
  have val260 : s262.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s260.regs.get .rsp = addr (low e+128) := h260.slot
    rw [x260,loc,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 128) (by decide))).trans (saved 5 (by decide))
  generalize st262 : step i262 s262 = s264
  obtain ⟨pc262,l262,fp262,df262,m262,sp262,x262,r262⟩ := exec262 h262.live st262.symm
  have p262 := single ha h262 i262 rfl (by decide) (by decide) st262.symm (xs := [rd (low e+136) 8]) (by change [DataAccess.mk false (s262.regs.get .rsp) 8] = _;rw [h262.slot];rfl)
  have slot262 : s264.regs.get .rsp = sp e 264 := by
    rw [sp262,h262.slot]
    exact (BitVec.ofNat_add (low e+136) 8).symm
  have h264 : Ready e a s264 264 := h262.push pc262 l262 fp262 df262 slot262
    (by unfold Frame;rw [m262];exact h262.frame)
  have val262 : s264.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s262.regs.get .rsp = addr (low e+136) := h262.slot
    rw [x262,loc,m260,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 136) (by decide))).trans (saved 4 (by decide))
  generalize st264 : step i264 s264 = s266
  obtain ⟨pc264,l264,fp264,df264,m264,sp264,x264,r264⟩ := exec264 h264.live st264.symm
  have p264 := single ha h264 i264 rfl (by decide) (by decide) st264.symm (xs := [rd (low e+144) 8]) (by change [DataAccess.mk false (s264.regs.get .rsp) 8] = _;rw [h264.slot];rfl)
  have slot264 : s266.regs.get .rsp = sp e 266 := by
    rw [sp264,h264.slot]
    exact (BitVec.ofNat_add (low e+144) 8).symm
  have h266 : Ready e a s266 266 := h264.push pc264 l264 fp264 df264 slot264
    (by unfold Frame;rw [m264];exact h264.frame)
  have val264 : s266.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s264.regs.get .rsp = addr (low e+144) := h264.slot
    rw [x264,loc,m262,m260,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 144) (by decide))).trans (saved 3 (by decide))
  generalize st266 : step i266 s266 = s268
  obtain ⟨pc266,l266,fp266,df266,m266,sp266,x266,r266⟩ := exec266 h266.live st266.symm
  have p266 := single ha h266 i266 rfl (by decide) (by decide) st266.symm (xs := [rd (low e+152) 8]) (by change [DataAccess.mk false (s266.regs.get .rsp) 8] = _;rw [h266.slot];rfl)
  have slot266 : s268.regs.get .rsp = sp e 268 := by
    rw [sp266,h266.slot]
    exact (BitVec.ofNat_add (low e+152) 8).symm
  have h268 : Ready e a s268 268 := h266.push pc266 l266 fp266 df266 slot266
    (by unfold Frame;rw [m266];exact h266.frame)
  have val266 : s268.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s266.regs.get .rsp = addr (low e+152) := h266.slot
    rw [x266,loc,m264,m262,m260,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 152) (by decide))).trans (saved 2 (by decide))
  generalize st268 : step i268 s268 = s269
  obtain ⟨pc268,l268,fp268,df268,m268,sp268,x268,r268⟩ := exec268 h268.live st268.symm
  have p268 := single ha h268 i268 rfl (by decide) (by decide) st268.symm (xs := [rd (low e+160) 8]) (by change [DataAccess.mk false (s268.regs.get .rsp) 8] = _;rw [h268.slot];rfl)
  have slot268 : s269.regs.get .rsp = sp e 269 := by
    rw [sp268,h268.slot]
    exact (BitVec.ofNat_add (low e+160) 8).symm
  have h269 : Ready e a s269 269 := h268.push pc268 l268 fp268 df268 slot268
    (by unfold Frame;rw [m268];exact h268.frame)
  have val268 : s269.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s268.regs.get .rsp = addr (low e+160) := h268.slot
    rw [x268,loc,m266,m264,m262,m260,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 160) (by decide))).trans (saved 1 (by decide))
  generalize st269 : step i269 s269 = s270
  obtain ⟨pc269,l269,fp269,df269,m269,sp269,x269,r269⟩ := exec269 h269.live st269.symm
  have p269 := single ha h269 i269 rfl (by decide) (by decide) st269.symm (xs := [rd (low e+168) 8]) (by change [DataAccess.mk false (s269.regs.get .rsp) 8] = _;rw [h269.slot];rfl)
  have slot269 : s270.regs.get .rsp = sp e 270 := by
    rw [sp269,h269.slot]
    change addr (low e+168) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h270 : Ready e a s270 270 := h269.push pc269 l269 fp269 df269 slot269
    (by unfold Frame;rw [m269];exact h269.frame)
  have val269 : s270.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s269.regs.get .rsp = addr (low e+168) := h269.slot
    rw [x269,loc,m268,m266,m264,m262,m260,m256]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 168) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h270,((((((p256.join p260).join p262).join p264).join p266).join p268).join p269),by rw [m269,m268,m266,m264,m262,m260,m256],?_,?_⟩
  · rw [r269 _ (by decide) (by decide),r268 _ (by decide) (by decide),r266 _ (by decide) (by decide),r264 _ (by decide) (by decide),r262 _ (by decide) (by decide),r260 _ (by decide) (by decide),r256 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val269]
    · rw [r269 _ (by decide) (by decide),val268]
    · rw [r269 _ (by decide) (by decide),r268 _ (by decide) (by decide),val266]
    · rw [r269 _ (by decide) (by decide),r268 _ (by decide) (by decide),r266 _ (by decide) (by decide),val264]
    · rw [r269 _ (by decide) (by decide),r268 _ (by decide) (by decide),r266 _ (by decide) (by decide),r264 _ (by decide) (by decide),val262]
    · rw [r269 _ (by decide) (by decide),r268 _ (by decide) (by decide),r266 _ (by decide) (by decide),r264 _ (by decide) (by decide),r262 _ (by decide) (by decide),val260]


end Lantern.X86_64.ShuffledIndex
