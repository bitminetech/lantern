import LanternProofs.X86_64.MerkleBranch.Finish

namespace Lantern.X86_64.MerkleBranch

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def restoreLog (e : Env) := [entry e 271 i271,entry e 278 i278,entry e 280 i280,entry e 282 i282,entry e 284 i284,entry e 286 i286,entry e 287 i287]
def restoreAcc (e : Env) := [rd (low e+176) 8,rd (low e+184) 8,rd (low e+192) 8,rd (low e+200) 8,rd (low e+208) 8,rd (low e+216) 8]

theorem restore (ha : admitted e m a) (h271 : Ready e a s 271) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 288 ∧ Segment e s t (restoreLog e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s271 := s
  generalize st271 : step i271 s271 = s278
  obtain ⟨pc271,l271,fp271,df271,m271,x271,r271⟩ := exec271 h271.live st271.symm
  have p271 := single ha h271 i271 rfl (by decide) (by decide) st271.symm (xs := []) (rfl)
  have slot : s278.regs.get .rsp = sp e 278 := by
    rw [x271,h271.slot];exact (BitVec.ofNat_add (low e+8) 168).symm
  have h278 : Ready e a s278 278 := h271.move pc271 l271 fp271 df271 m271 .rsp r271 slot
  generalize st278 : step i278 s278 = s280
  obtain ⟨pc278,l278,fp278,df278,m278,sp278,x278,r278⟩ := exec278 h278.live st278.symm
  have p278 := single ha h278 i278 rfl (by decide) (by decide) st278.symm (xs := [rd (low e+176) 8]) (by change [DataAccess.mk false (s278.regs.get .rsp) 8] = _;rw [h278.slot];rfl)
  have slot278 : s280.regs.get .rsp = sp e 280 := by
    rw [sp278,h278.slot]
    exact (BitVec.ofNat_add (low e+176) 8).symm
  have h280 : Ready e a s280 280 := h278.push pc278 l278 fp278 df278 slot278
    (by unfold Frame;rw [m278];exact h278.frame)
  have val278 : s280.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s278.regs.get .rsp = addr (low e+176) := h278.slot
    rw [x278,loc,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 176) (by decide))).trans (saved 5 (by decide))
  generalize st280 : step i280 s280 = s282
  obtain ⟨pc280,l280,fp280,df280,m280,sp280,x280,r280⟩ := exec280 h280.live st280.symm
  have p280 := single ha h280 i280 rfl (by decide) (by decide) st280.symm (xs := [rd (low e+184) 8]) (by change [DataAccess.mk false (s280.regs.get .rsp) 8] = _;rw [h280.slot];rfl)
  have slot280 : s282.regs.get .rsp = sp e 282 := by
    rw [sp280,h280.slot]
    exact (BitVec.ofNat_add (low e+184) 8).symm
  have h282 : Ready e a s282 282 := h280.push pc280 l280 fp280 df280 slot280
    (by unfold Frame;rw [m280];exact h280.frame)
  have val280 : s282.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s280.regs.get .rsp = addr (low e+184) := h280.slot
    rw [x280,loc,m278,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 184) (by decide))).trans (saved 4 (by decide))
  generalize st282 : step i282 s282 = s284
  obtain ⟨pc282,l282,fp282,df282,m282,sp282,x282,r282⟩ := exec282 h282.live st282.symm
  have p282 := single ha h282 i282 rfl (by decide) (by decide) st282.symm (xs := [rd (low e+192) 8]) (by change [DataAccess.mk false (s282.regs.get .rsp) 8] = _;rw [h282.slot];rfl)
  have slot282 : s284.regs.get .rsp = sp e 284 := by
    rw [sp282,h282.slot]
    exact (BitVec.ofNat_add (low e+192) 8).symm
  have h284 : Ready e a s284 284 := h282.push pc282 l282 fp282 df282 slot282
    (by unfold Frame;rw [m282];exact h282.frame)
  have val282 : s284.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s282.regs.get .rsp = addr (low e+192) := h282.slot
    rw [x282,loc,m280,m278,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 192) (by decide))).trans (saved 3 (by decide))
  generalize st284 : step i284 s284 = s286
  obtain ⟨pc284,l284,fp284,df284,m284,sp284,x284,r284⟩ := exec284 h284.live st284.symm
  have p284 := single ha h284 i284 rfl (by decide) (by decide) st284.symm (xs := [rd (low e+200) 8]) (by change [DataAccess.mk false (s284.regs.get .rsp) 8] = _;rw [h284.slot];rfl)
  have slot284 : s286.regs.get .rsp = sp e 286 := by
    rw [sp284,h284.slot]
    exact (BitVec.ofNat_add (low e+200) 8).symm
  have h286 : Ready e a s286 286 := h284.push pc284 l284 fp284 df284 slot284
    (by unfold Frame;rw [m284];exact h284.frame)
  have val284 : s286.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s284.regs.get .rsp = addr (low e+200) := h284.slot
    rw [x284,loc,m282,m280,m278,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 200) (by decide))).trans (saved 2 (by decide))
  generalize st286 : step i286 s286 = s287
  obtain ⟨pc286,l286,fp286,df286,m286,sp286,x286,r286⟩ := exec286 h286.live st286.symm
  have p286 := single ha h286 i286 rfl (by decide) (by decide) st286.symm (xs := [rd (low e+208) 8]) (by change [DataAccess.mk false (s286.regs.get .rsp) 8] = _;rw [h286.slot];rfl)
  have slot286 : s287.regs.get .rsp = sp e 287 := by
    rw [sp286,h286.slot]
    exact (BitVec.ofNat_add (low e+208) 8).symm
  have h287 : Ready e a s287 287 := h286.push pc286 l286 fp286 df286 slot286
    (by unfold Frame;rw [m286];exact h286.frame)
  have val286 : s287.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s286.regs.get .rsp = addr (low e+208) := h286.slot
    rw [x286,loc,m284,m282,m280,m278,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 208) (by decide))).trans (saved 1 (by decide))
  generalize st287 : step i287 s287 = s288
  obtain ⟨pc287,l287,fp287,df287,m287,sp287,x287,r287⟩ := exec287 h287.live st287.symm
  have p287 := single ha h287 i287 rfl (by decide) (by decide) st287.symm (xs := [rd (low e+216) 8]) (by change [DataAccess.mk false (s287.regs.get .rsp) 8] = _;rw [h287.slot];rfl)
  have slot287 : s288.regs.get .rsp = sp e 288 := by
    rw [sp287,h287.slot]
    change addr (low e+216) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h288 : Ready e a s288 288 := h287.push pc287 l287 fp287 df287 slot287
    (by unfold Frame;rw [m287];exact h287.frame)
  have val287 : s288.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s287.regs.get .rsp = addr (low e+216) := h287.slot
    rw [x287,loc,m286,m284,m282,m280,m278,m271]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 216) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h288,((((((p271.join p278).join p280).join p282).join p284).join p286).join p287),by rw [m287,m286,m284,m282,m280,m278,m271],?_,?_⟩
  · rw [r287 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),r282 _ (by decide) (by decide),r280 _ (by decide) (by decide),r278 _ (by decide) (by decide),r271 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val287]
    · rw [r287 _ (by decide) (by decide),val286]
    · rw [r287 _ (by decide) (by decide),r286 _ (by decide) (by decide),val284]
    · rw [r287 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),val282]
    · rw [r287 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),r282 _ (by decide) (by decide),val280]
    · rw [r287 _ (by decide) (by decide),r286 _ (by decide) (by decide),r284 _ (by decide) (by decide),r282 _ (by decide) (by decide),r280 _ (by decide) (by decide),val278]

end Lantern.X86_64.MerkleBranch
