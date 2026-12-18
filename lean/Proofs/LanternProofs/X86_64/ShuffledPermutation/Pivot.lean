import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Divide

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




open EthLib.Consensus.Shuffle
variable {x j : Nat}
theorem Round.carry (h : Round e m a s i x j) (ht : Ready e a t k)
    (mem : t.mem = s.mem)
    (regs : ∀ g, g = .rbx ∨ g = .r13 ∨ g = .r12 ∨ g = .r14 → t.regs.get g = s.regs.get g) :
    Round e m a t k x j :=
  ⟨ht,⟨mem.symm ▸ h.saved,mem.symm ▸ h.heads,mem.symm ▸ h.bc,
    (regs _ (by decide)).trans h.count,(regs _ (by decide)).trans h.out,
    (regs _ (by decide)).trans h.data,(regs _ (by decide)).trans h.number,mem.symm ▸ h.seed⟩⟩

def testLog (e : Env) (a : Args) := [entry e 178 (i178 a.preset),entry e 182 i182]
theorem testRounds (ha : admitted e m a) (h : Round e m a s 178 x j) (hj : j ≤ rounds a.preset) :
    ∃ t, Round e m a t (if j < rounds a.preset then 188 else 391) x j ∧ t.mem = s.mem ∧
      Segment e s t (testLog e a) [] := by
  let s178 := s
  have h178 : Ready e a s178 178 := h.toReady
  have bound := roundBound a.preset
  generalize st178 : X86.step (i178 a.preset) s178 = s182
  obtain ⟨pc178,l178,fp178,df178,m178,cf178,r178⟩ := exec178 a.preset h178.live st178.symm
  have p178 := single ha h178 (i178 a.preset) rfl (by cases a.preset <;> decide) (by cases a.preset <;> decide) st178.symm (xs := []) (rfl)
  have h182 : Ready e a s182 182 := h178.store pc178 l178 fp178 df178 r178 (by unfold Frame;rw [m178];exact h178.frame) rfl
  obtain ⟨t,ht,p182,mt,rt⟩ := branch182 ha h182 (j < rounds a.preset) (by
    simp only [Cc.eval,cf178,show s178.regs.get .r14 = addr j from h.number,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : j < 2^64),Nat.mod_eq_of_lt (by omega : rounds a.preset < 2^64)];simp)
  have mm := mt.trans m178

  exact ⟨_,h.carry ht mm (by intro g _;rw [rt,r178]),mm,p178.join p182⟩

def divLog (e : Env) := [entry e 222 i222,entry e 227 i227,entry e 229 i229]
def divAcc (e : Env) := [rd (low e+80) 8]

theorem divide (ha : admitted e m a) (h : Round e m a s 222 n j)
    (bd : n < 2^64) (lt : 0 < n) (pv : u64At s.mem.read (buf e+40) % n = p) :
    ∃ t, Round e m a t 232 n j ∧ Segment e s t (divLog e) (divAcc e) ∧ t.mem = s.mem ∧ t.regs.get .rdx = addr p := by
  let s222 := s
  have h222 : Ready e a s222 222 := h.toReady
  have loc : s222.regs.get .rsp + 72 = addr (low e+80) := by
    rw [h222.slot];exact (BitVec.ofNat_add (low e+8) 72).symm
  generalize st222 : X86.step i222 s222 = s227
  obtain ⟨pc222,l222,fp222,df222,m222,x222,r222⟩ := exec222 h222.live st222.symm
  have p222 := single ha h222 i222 rfl (by decide) (by decide) st222.symm (xs := [rd (low e+80) 8]) (by simp [accessOf,dataAccesses,operandAccess,i222,Ea.addr,Ea.offset,rd,Size.bytes];exact loc)
  have h227 : Ready e a s227 227 := h222.move pc222 l222 fp222 df222 m222 .rax r222 ((r222 _ (by decide)).trans h222.slot)
  generalize st227 : X86.step i227 s227 = s229
  obtain ⟨pc227,l227,fp227,df227,m227,x227,r227⟩ := exec227 h227.live st227.symm
  have p227 := single ha h227 i227 rfl (by decide) (by decide) st227.symm (xs := []) (rfl)
  have h229 : Ready e a s229 229 := h227.move pc227 l227 fp227 df227 m227 .rdx r227 ((r227 _ (by decide)).trans h227.slot)
  have count : s229.regs.get .rbx = addr n := by
    rw [r227 _ (by decide),r222 _ (by decide),h.count]
  have nz : s229.regs.get .rbx ≠ 0 := by
    intro z;rw [count] at z
    have := congrArg BitVec.toNat z
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd] at this
    change n = 0 at this;omega
  have z := exec229 s229 h229.live x227 nz
  generalize st229 : step i229 s229 = s232 at z
  obtain ⟨l229,m229,pc229,fp229,df229,x229,r229⟩ := z
  have p229 := single ha h229 i229 rfl (by decide) (by decide) st229.symm (xs := []) rfl
  have h232 : Ready e a s232 232 := h229.push (n := 3) pc229 l229 fp229 df229
    ((r229 _ (by decide) (by decide)).trans h229.slot) (by unfold Frame;rw [m229];exact h229.frame)
  refine ⟨_,h.carry h232 (by rw [m229,m227,m222]) ?_,(p222.join p227).join p229,by rw [m229,m227,m222],?_⟩
  · intro g hg;rcases hg with rfl|rfl|rfl|rfl <;>
      rw [r229 _ (by decide) (by decide),r227 _ (by decide),r222 _ (by decide)]
  · have num : (s229.regs.get .rax).toNat = u64At s.mem.read (buf e+40) := by
      rw [r227 _ (by decide),x222,loc]
      exact readSize_q_u64At _ _ _ (fun _ => rfl) (lowFit ha (i := 80) (by decide))
    rw [x229,count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,num,pv]


end Lantern.X86_64.ShuffledPermutation
