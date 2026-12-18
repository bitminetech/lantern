import LanternProofs.X86_64.ShuffledIndex.PopOk
import LanternProofs.X86_64.ShuffledIndex.Scalar11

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

def restoreLogBad (e : Env) := [entry e 276 i276,entry e 280 i280,entry e 282 i282,entry e 284 i284,entry e 286 i286,entry e 288 i288,entry e 289 i289]
theorem restoreBad (ha : admitted e m a) (h276 : Ready e a s 276) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 290 ∧ Segment e s t (restoreLogBad e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s276 := s
  generalize st276 : step i276 s276 = s280
  obtain ⟨pc276,l276,fp276,df276,m276,x276,r276⟩ := exec276 h276.live st276.symm
  have p276 := single ha h276 i276 rfl (by decide) (by decide) st276.symm (xs := []) (rfl)
  have slot : s280.regs.get .rsp = sp e 280 := by
    rw [x276,h276.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  have h280 : Ready e a s280 280 := h276.move pc276 l276 fp276 df276 m276 .rsp r276 slot
  generalize st280 : step i280 s280 = s282
  obtain ⟨pc280,l280,fp280,df280,m280,sp280,x280,r280⟩ := exec280 h280.live st280.symm
  have p280 := single ha h280 i280 rfl (by decide) (by decide) st280.symm (xs := [rd (low e+128) 8]) (by change [DataAccess.mk false (s280.regs.get .rsp) 8] = _;rw [h280.slot];rfl)
  have slot280 : s282.regs.get .rsp = sp e 282 := by
    rw [sp280,h280.slot]
    exact (BitVec.ofNat_add (low e+128) 8).symm
  have h282 : Ready e a s282 282 := h280.push pc280 l280 fp280 df280 slot280
    (by unfold Frame;rw [m280];exact h280.frame)
  have val280 : s282.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s280.regs.get .rsp = addr (low e+128) := h280.slot
    rw [x280,loc,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 128) (by decide))).trans (saved 5 (by decide))
  generalize st282 : step i282 s282 = s284
  obtain ⟨pc282,l282,fp282,df282,m282,sp282,x282,r282⟩ := exec282 h282.live st282.symm
  have p282 := single ha h282 i282 rfl (by decide) (by decide) st282.symm (xs := [rd (low e+136) 8]) (by change [DataAccess.mk false (s282.regs.get .rsp) 8] = _;rw [h282.slot];rfl)
  have slot282 : s284.regs.get .rsp = sp e 284 := by
    rw [sp282,h282.slot]
    exact (BitVec.ofNat_add (low e+136) 8).symm
  have h284 : Ready e a s284 284 := h282.push pc282 l282 fp282 df282 slot282
    (by unfold Frame;rw [m282];exact h282.frame)
  have val282 : s284.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s282.regs.get .rsp = addr (low e+136) := h282.slot
    rw [x282,loc,m280,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 136) (by decide))).trans (saved 4 (by decide))
  generalize st284 : step i284 s284 = s286
  obtain ⟨pc284,l284,fp284,df284,m284,sp284,x284,r284⟩ := exec284 h284.live st284.symm
  have p284 := single ha h284 i284 rfl (by decide) (by decide) st284.symm (xs := [rd (low e+144) 8]) (by change [DataAccess.mk false (s284.regs.get .rsp) 8] = _;rw [h284.slot];rfl)
  have slot284 : s286.regs.get .rsp = sp e 286 := by
    rw [sp284,h284.slot]
    exact (BitVec.ofNat_add (low e+144) 8).symm
  have h286 : Ready e a s286 286 := h284.push pc284 l284 fp284 df284 slot284
    (by unfold Frame;rw [m284];exact h284.frame)
  have val284 : s286.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s284.regs.get .rsp = addr (low e+144) := h284.slot
    rw [x284,loc,m282,m280,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 144) (by decide))).trans (saved 3 (by decide))
  generalize st286 : step i286 s286 = s288
  obtain ⟨pc286,l286,fp286,df286,m286,sp286,x286,r286⟩ := exec286 h286.live st286.symm
  have p286 := single ha h286 i286 rfl (by decide) (by decide) st286.symm (xs := [rd (low e+152) 8]) (by change [DataAccess.mk false (s286.regs.get .rsp) 8] = _;rw [h286.slot];rfl)
  have slot286 : s288.regs.get .rsp = sp e 288 := by
    rw [sp286,h286.slot]
    exact (BitVec.ofNat_add (low e+152) 8).symm
  have h288 : Ready e a s288 288 := h286.push pc286 l286 fp286 df286 slot286
    (by unfold Frame;rw [m286];exact h286.frame)
  have val286 : s288.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s286.regs.get .rsp = addr (low e+152) := h286.slot
    rw [x286,loc,m284,m282,m280,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 152) (by decide))).trans (saved 2 (by decide))
  generalize st288 : step i288 s288 = s289
  obtain ⟨pc288,l288,fp288,df288,m288,sp288,x288,r288⟩ := exec288 h288.live st288.symm
  have p288 := single ha h288 i288 rfl (by decide) (by decide) st288.symm (xs := [rd (low e+160) 8]) (by change [DataAccess.mk false (s288.regs.get .rsp) 8] = _;rw [h288.slot];rfl)
  have slot288 : s289.regs.get .rsp = sp e 289 := by
    rw [sp288,h288.slot]
    exact (BitVec.ofNat_add (low e+160) 8).symm
  have h289 : Ready e a s289 289 := h288.push pc288 l288 fp288 df288 slot288
    (by unfold Frame;rw [m288];exact h288.frame)
  have val288 : s289.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s288.regs.get .rsp = addr (low e+160) := h288.slot
    rw [x288,loc,m286,m284,m282,m280,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 160) (by decide))).trans (saved 1 (by decide))
  generalize st289 : step i289 s289 = s290
  obtain ⟨pc289,l289,fp289,df289,m289,sp289,x289,r289⟩ := exec289 h289.live st289.symm
  have p289 := single ha h289 i289 rfl (by decide) (by decide) st289.symm (xs := [rd (low e+168) 8]) (by change [DataAccess.mk false (s289.regs.get .rsp) 8] = _;rw [h289.slot];rfl)
  have slot289 : s290.regs.get .rsp = sp e 290 := by
    rw [sp289,h289.slot]
    change addr (low e+168) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h290 : Ready e a s290 290 := h289.push pc289 l289 fp289 df289 slot289
    (by unfold Frame;rw [m289];exact h289.frame)
  have val289 : s290.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s289.regs.get .rsp = addr (low e+168) := h289.slot
    rw [x289,loc,m288,m286,m284,m282,m280,m276]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 168) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h290,((((((p276.join p280).join p282).join p284).join p286).join p288).join p289),by rw [m289,m288,m286,m284,m282,m280,m276],?_,?_⟩
  · rw [r289 _ (by decide) (by decide),r288 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),r282 _ (by decide) (by decide),r280 _ (by decide) (by decide),r276 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val289]
    · rw [r289 _ (by decide) (by decide),val288]
    · rw [r289 _ (by decide) (by decide),r288 _ (by decide) (by decide),val286]
    · rw [r289 _ (by decide) (by decide),r288 _ (by decide) (by decide),r286 _ (by decide) (by decide),val284]
    · rw [r289 _ (by decide) (by decide),r288 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),val282]
    · rw [r289 _ (by decide) (by decide),r288 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),r282 _ (by decide) (by decide),val280]


end Lantern.X86_64.ShuffledIndex
