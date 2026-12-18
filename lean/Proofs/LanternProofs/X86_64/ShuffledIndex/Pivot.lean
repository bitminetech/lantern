import LanternProofs.X86_64.ShuffledIndex.Seed
import LanternProofs.X86_64.ShuffledIndex.Divide
import LanternProofs.X86_64.ShuffledIndex.Scalar4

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


variable {x j : Nat}
theorem Round.carry {k : Nat} (h : Round e m a s i x j) (ht : Ready e a t k)
    (mem : t.mem = s.mem)
    (regs : ∀ g, g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r14 → t.regs.get g = s.regs.get g) :
    Round e m a t k x j :=
  ⟨⟨ht,mem.symm ▸ h.saved,mem.symm ▸ h.original,
    (regs _ (by decide)).trans h.idx,(regs _ (by decide)).trans h.count,
    (regs _ (by decide)).trans h.out⟩,(regs _ (by decide)).trans h.number,mem.symm ▸ h.seed⟩

def divLog (e : Env) := [entry e 128 i128,entry e 133 i133,entry e 135 i135]
def divAcc (e : Env) := [rd (low e+80) 8]

theorem divide (ha : admitted e m a) (h : Round e m a s 128 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (pv : u64At s.mem.read (buf e+40) % n = p) :
    ∃ t, Round e m a t 138 x j ∧ Segment e s t (divLog e) (divAcc e) ∧ t.regs.get .rdx = addr p := by
  let s128 := s
  have h128 : Ready e a s128 128 := h.toReady
  have loc : s128.regs.get .rsp + 72 = addr (low e+80) := by
    rw [h128.slot];exact (BitVec.ofNat_add (low e+8) 72).symm
  generalize st128 : X86.step i128 s128 = s133
  obtain ⟨pc128,l128,fp128,df128,m128,x128,r128⟩ := exec128 h128.live st128.symm
  have p128 := single ha h128 i128 rfl (by decide) (by decide) st128.symm (xs := [rd (low e+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i128,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  have h133 : Ready e a s133 133 := h128.move pc128 l128 fp128 df128 m128 .rax r128 ((r128 _ (by decide)).trans h128.slot)
  generalize st133 : X86.step i133 s133 = s135
  obtain ⟨pc133,l133,fp133,df133,m133,x133,r133⟩ := exec133 h133.live st133.symm
  have p133 := single ha h133 i133 rfl (by decide) (by decide) st133.symm (xs := []) (rfl)
  have h135 : Ready e a s135 135 := h133.move pc133 l133 fp133 df133 m133 .rdx r133 ((r133 _ (by decide)).trans h133.slot)
  have bd : n < 2^64 := by rw [← cnt];exact u64At_lt _ _
  have count : s135.regs.get .rbp = addr n := by
    rw [r133 _ (by decide),r128 _ (by decide),h.count,cnt]
  have nz : s135.regs.get .rbp ≠ 0 := by
    intro z;rw [count] at z
    have := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd] at this
    change n = 0 at this;omega
  have z := exec135 s135 h135.live x133 nz
  generalize st135 : step i135 s135 = s138 at z
  obtain ⟨l135,m135,pc135,fp135,df135,x135,r135⟩ := z
  have p135 := single ha h135 i135 rfl (by decide) (by decide) st135.symm (xs := []) rfl
  have h138 : Ready e a s138 138 := h135.push (n := 3) pc135 l135 fp135 df135
    ((r135 _ (by decide) (by decide)).trans h135.slot) (by unfold Frame;rw [m135];exact h135.frame)
  refine ⟨_,h.carry h138 (by rw [m135,m133,m128]) ?_,(p128.join p133).join p135,?_⟩
  · intro g hg;rcases hg with rfl|rfl|rfl|rfl <;>
      rw [r135 _ (by decide) (by decide),r133 _ (by decide),r128 _ (by decide)]
  · have num : (s135.regs.get .rax).toNat = u64At s.mem.read (buf e+40) := by
      rw [r133 _ (by decide),x128,loc]
      exact readSize_q_u64At _ _ _ (fun _ => rfl) (lowFit ha (i := 80) (by decide))
    rw [x135,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,num,pv]

end Lantern.X86_64.ShuffledIndex
