import LanternProofs.X86_64.MerkleRoot.Scalar5
import LanternProofs.X86_64.MerkleRoot.Branch

namespace Lantern.X86_64.MerkleRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.MerkleRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def restoreLog (e : Env) := [entry e 285 i285,entry e 292 i292,entry e 294 i294,entry e 296 i296,entry e 298 i298,entry e 300 i300,entry e 301 i301]
def restoreAcc (e : Env) := [rd (low e+208) 8,rd (low e+216) 8,rd (low e+224) 8,rd (low e+232) 8,rd (low e+240) 8,rd (low e+248) 8]

theorem restore (ha : admitted e m a) (h285 : Ready e a s 285) (saved : Saved e s.mem.read) :
    ∃ t, Ready e a t 302 ∧ Segment e s t (restoreLog e) (restoreAcc e) ∧
      t.mem = s.mem ∧ t.regs.get .rax = s.regs.get .rax ∧
      ∀ g ∈ sysvCalleeSaved, t.regs.get g = e.cpu.regs.get g := by
  let s285 := s
  generalize st285 : step i285 s285 = s292
  obtain ⟨pc285,l285,fp285,df285,m285,x285,r285⟩ := exec285 h285.live st285.symm
  have p285 := single ha h285 i285 rfl (by decide) (by decide) st285.symm (xs := []) (rfl)
  have slot : s292.regs.get .rsp = sp e 292 := by
    rw [x285,h285.slot];exact (BitVec.ofNat_add (low e+8) 200).symm
  have h292 : Ready e a s292 292 := h285.move pc285 l285 fp285 df285 m285 .rsp r285 slot
  generalize st292 : step i292 s292 = s294
  obtain ⟨pc292,l292,fp292,df292,m292,sp292,x292,r292⟩ := exec292 h292.live st292.symm
  have p292 := single ha h292 i292 rfl (by decide) (by decide) st292.symm (xs := [rd (low e+208) 8]) (by change [DataAccess.mk false (s292.regs.get .rsp) 8] = _;rw [h292.slot];rfl)
  have slot292 : s294.regs.get .rsp = sp e 294 := by
    rw [sp292,h292.slot]
    exact (BitVec.ofNat_add (low e+208) 8).symm
  have h294 : Ready e a s294 294 := h292.push pc292 l292 fp292 df292 slot292
    (by unfold Frame;rw [m292];exact h292.frame)
  have val292 : s294.regs.get .r15 = e.cpu.regs.get .r15 := by
    have loc : s292.regs.get .rsp = addr (low e+208) := h292.slot
    rw [x292,loc,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 208) (by decide))).trans (saved 5 (by decide))
  generalize st294 : step i294 s294 = s296
  obtain ⟨pc294,l294,fp294,df294,m294,sp294,x294,r294⟩ := exec294 h294.live st294.symm
  have p294 := single ha h294 i294 rfl (by decide) (by decide) st294.symm (xs := [rd (low e+216) 8]) (by change [DataAccess.mk false (s294.regs.get .rsp) 8] = _;rw [h294.slot];rfl)
  have slot294 : s296.regs.get .rsp = sp e 296 := by
    rw [sp294,h294.slot]
    exact (BitVec.ofNat_add (low e+216) 8).symm
  have h296 : Ready e a s296 296 := h294.push pc294 l294 fp294 df294 slot294
    (by unfold Frame;rw [m294];exact h294.frame)
  have val294 : s296.regs.get .r14 = e.cpu.regs.get .r14 := by
    have loc : s294.regs.get .rsp = addr (low e+216) := h294.slot
    rw [x294,loc,m292,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 216) (by decide))).trans (saved 4 (by decide))
  generalize st296 : step i296 s296 = s298
  obtain ⟨pc296,l296,fp296,df296,m296,sp296,x296,r296⟩ := exec296 h296.live st296.symm
  have p296 := single ha h296 i296 rfl (by decide) (by decide) st296.symm (xs := [rd (low e+224) 8]) (by change [DataAccess.mk false (s296.regs.get .rsp) 8] = _;rw [h296.slot];rfl)
  have slot296 : s298.regs.get .rsp = sp e 298 := by
    rw [sp296,h296.slot]
    exact (BitVec.ofNat_add (low e+224) 8).symm
  have h298 : Ready e a s298 298 := h296.push pc296 l296 fp296 df296 slot296
    (by unfold Frame;rw [m296];exact h296.frame)
  have val296 : s298.regs.get .r13 = e.cpu.regs.get .r13 := by
    have loc : s296.regs.get .rsp = addr (low e+224) := h296.slot
    rw [x296,loc,m294,m292,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 224) (by decide))).trans (saved 3 (by decide))
  generalize st298 : step i298 s298 = s300
  obtain ⟨pc298,l298,fp298,df298,m298,sp298,x298,r298⟩ := exec298 h298.live st298.symm
  have p298 := single ha h298 i298 rfl (by decide) (by decide) st298.symm (xs := [rd (low e+232) 8]) (by change [DataAccess.mk false (s298.regs.get .rsp) 8] = _;rw [h298.slot];rfl)
  have slot298 : s300.regs.get .rsp = sp e 300 := by
    rw [sp298,h298.slot]
    exact (BitVec.ofNat_add (low e+232) 8).symm
  have h300 : Ready e a s300 300 := h298.push pc298 l298 fp298 df298 slot298
    (by unfold Frame;rw [m298];exact h298.frame)
  have val298 : s300.regs.get .r12 = e.cpu.regs.get .r12 := by
    have loc : s298.regs.get .rsp = addr (low e+232) := h298.slot
    rw [x298,loc,m296,m294,m292,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 232) (by decide))).trans (saved 2 (by decide))
  generalize st300 : step i300 s300 = s301
  obtain ⟨pc300,l300,fp300,df300,m300,sp300,x300,r300⟩ := exec300 h300.live st300.symm
  have p300 := single ha h300 i300 rfl (by decide) (by decide) st300.symm (xs := [rd (low e+240) 8]) (by change [DataAccess.mk false (s300.regs.get .rsp) 8] = _;rw [h300.slot];rfl)
  have slot300 : s301.regs.get .rsp = sp e 301 := by
    rw [sp300,h300.slot]
    exact (BitVec.ofNat_add (low e+240) 8).symm
  have h301 : Ready e a s301 301 := h300.push pc300 l300 fp300 df300 slot300
    (by unfold Frame;rw [m300];exact h300.frame)
  have val300 : s301.regs.get .rbp = e.cpu.regs.get .rbp := by
    have loc : s300.regs.get .rsp = addr (low e+240) := h300.slot
    rw [x300,loc,m298,m296,m294,m292,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 240) (by decide))).trans (saved 1 (by decide))
  generalize st301 : step i301 s301 = s302
  obtain ⟨pc301,l301,fp301,df301,m301,sp301,x301,r301⟩ := exec301 h301.live st301.symm
  have p301 := single ha h301 i301 rfl (by decide) (by decide) st301.symm (xs := [rd (low e+248) 8]) (by change [DataAccess.mk false (s301.regs.get .rsp) 8] = _;rw [h301.slot];rfl)
  have slot301 : s302.regs.get .rsp = sp e 302 := by
    rw [sp301,h301.slot]
    change addr (low e+248) + 8#64 = e.cpu.regs.get .rsp
    rw [lowAddr ha,addr,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have h302 : Ready e a s302 302 := h301.push pc301 l301 fp301 df301 slot301
    (by unfold Frame;rw [m301];exact h301.frame)
  have val301 : s302.regs.get .rbx = e.cpu.regs.get .rbx := by
    have loc : s301.regs.get .rsp = addr (low e+248) := h301.slot
    rw [x301,loc,m300,m298,m296,m294,m292,m285]
    apply BitVec.eq_of_toNat_eq
    exact (readSize_q_u64At s.mem _ _ (fun _ => rfl) (lowFit ha (i := 248) (by decide))).trans (saved 0 (by decide))
  refine ⟨_,h302,((((((p285.join p292).join p294).join p296).join p298).join p300).join p301),by rw [m301,m300,m298,m296,m294,m292,m285],?_,?_⟩
  · rw [r301 _ (by decide) (by decide),r300 _ (by decide) (by decide),r298 _ (by decide) (by decide),r296 _ (by decide) (by decide),r294 _ (by decide) (by decide),r292 _ (by decide) (by decide),r285 _ (by decide)]
  · intro g hg
    simp only [sysvCalleeSaved,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [val301]
    · rw [r301 _ (by decide) (by decide),val300]
    · rw [r301 _ (by decide) (by decide),r300 _ (by decide) (by decide),val298]
    · rw [r301 _ (by decide) (by decide),r300 _ (by decide) (by decide),r298 _ (by decide) (by decide),val296]
    · rw [r301 _ (by decide) (by decide),r300 _ (by decide) (by decide),r298 _ (by decide) (by decide),r296 _ (by decide) (by decide),val294]
    · rw [r301 _ (by decide) (by decide),r300 _ (by decide) (by decide),r298 _ (by decide) (by decide),r296 _ (by decide) (by decide),r294 _ (by decide) (by decide),val292]

end Lantern.X86_64.MerkleRoot
