import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Buckets
import LanternProofs.X86_64.ShuffledPermutation.Scalar10
import LanternProofs.X86_64.ShuffledPermutation.Scalar11
import LanternProofs.X86_64.ShuffledPermutation.Scalar12
import LanternProofs.X86_64.ShuffledPermutation.Scalar13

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
open Lantern.Reference.ShuffledIndex (candidate candidateValue candidateBound position positionBound bitLocation indexValue)
variable {x j : Nat}


theorem elemAddr (h : Round e m a s i n j) (ix : s.regs.get .r8 = addr k) :
    s.regs.get .r13 + s.regs.get .r8 * 8 = addr (slot a k) := by
  rw [h.out,ix,slot,Nat.mul_comm 8 k];unfold addr;simp only [BitVec.ofNat_add,BitVec.ofNat_mul];rfl

def flipLog (e : Env) := [entry e 312 i312,entry e 317 i317,entry e 321 i321,entry e 324 i324,entry e 327 i327,entry e 330 i330,entry e 333 i333]
theorem flip (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 312 n j)
    (hk : k < n) (ix : s.regs.get .r8 = addr k) (pv : s.regs.get .r15 = addr p)
    (lt : x < n) (hp : p < n) (val : u64At s.mem.read (slot a k) = x) :
    ∃ t, Round e m a t 337 n j ∧ Segment e s t (flipLog e) [rd (slot a k) 8] ∧
      t.regs.get .rdi = addr (candidate x n p) ∧ t.regs.get .rsi = addr x ∧
      t.regs.get .r8 = addr k ∧ t.regs.get .r15 = addr p ∧ t.mem = s.mem := by
  let s312 := s
  have h312 : Ready e a s312 312 := h.toReady
  have bound := l.limit
  have ptr := elemAddr h ix
  generalize st312 : X86.step i312 s312 = s317
  obtain ⟨pc312,l312,fp312,df312,m312,x312,r312⟩ := exec312 h312.live st312.symm
  have p312 := single ha h312 i312 rfl (by decide) (by decide) st312.symm (xs := [rd (slot a k) 8]) (by simp [accessOf,dataAccesses,operandAccess,i312,Ea.addr,Ea.offset,rd,Size.bytes];exact ptr)
  have h317 : Ready e a s317 317 := h312.move pc312 l312 fp312 df312 m312 .rsi r312 ((r312 _ (by decide)).trans h312.slot)
  generalize st317 : X86.step i317 s317 = s321
  obtain ⟨pc317,l317,fp317,df317,m317,x317,r317⟩ := exec317 h317.live st317.symm
  have p317 := single ha h317 i317 rfl (by decide) (by decide) st317.symm (xs := []) (rfl)
  have h321 : Ready e a s321 321 := h317.move pc317 l317 fp317 df317 m317 .rdi r317 ((r317 _ (by decide)).trans h317.slot)
  generalize st321 : X86.step i321 s321 = s324
  obtain ⟨pc321,l321,fp321,df321,m321,x321,r321⟩ := exec321 h321.live st321.symm
  have p321 := single ha h321 i321 rfl (by decide) (by decide) st321.symm (xs := []) (rfl)
  have h324 : Ready e a s324 324 := h321.move pc321 l321 fp321 df321 m321 .rdi r321 ((r321 _ (by decide)).trans h321.slot)
  generalize st324 : X86.step i324 s324 = s327
  obtain ⟨pc324,l324,fp324,df324,m324,x324,r324⟩ := exec324 h324.live st324.symm
  have p324 := single ha h324 i324 rfl (by decide) (by decide) st324.symm (xs := []) (rfl)
  have h327 : Ready e a s327 327 := h324.move pc324 l324 fp324 df324 m324 .rax r324 ((r324 _ (by decide)).trans h324.slot)
  generalize st327 : X86.step i327 s327 = s330
  obtain ⟨pc327,l327,fp327,df327,m327,x327,r327⟩ := exec327 h327.live st327.symm
  have p327 := single ha h327 i327 rfl (by decide) (by decide) st327.symm (xs := []) (rfl)
  have h330 : Ready e a s330 330 := h327.move pc327 l327 fp327 df327 m327 .rax r327 ((r327 _ (by decide)).trans h327.slot)
  generalize st330 : X86.step i330 s330 = s333
  obtain ⟨pc330,l330,fp330,df330,m330,cf330,r330⟩ := exec330 h330.live st330.symm
  have p330 := single ha h330 i330 rfl (by decide) (by decide) st330.symm (xs := []) (rfl)
  have h333 : Ready e a s333 333 := h330.store pc330 l330 fp330 df330 r330 (by unfold Frame;rw [m330];exact h330.frame) rfl
  generalize st333 : X86.step i333 s333 = s337
  obtain ⟨pc333,l333,fp333,df333,m333,x333,r333⟩ := exec333 h333.live st333.symm
  have p333 := single ha h333 i333 rfl (by decide) (by decide) st333.symm (xs := []) (rfl)
  have h337 : Ready e a s337 337 := h333.move pc333 l333 fp333 df333 m333 .rdi r333 ((r333 _ (by decide)).trans h333.slot)
  have mm : s337.mem = s.mem := by rw [m333,m330,m327,m324,m321,m317,m312]
  have keep := h.carry h337 mm (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r333 _ (by decide),r330,r327 _ (by decide),r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),r312 _ (by decide)])

  have v : s317.regs.get .rsi = addr x := by
    rw [x312,ptr,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (l.slotFit hk),val]
  have tmp : s324.regs.get .rdi = addr (p+n-x) := by
    rw [x321,x317,r317 _ (by decide),v,r312 _ (by decide),r312 _ (by decide),pv,h.count]
    have sub : addr p + addr n = addr (p+n-x) + addr x := by
      rw [← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    rw [sub,BitVec.add_sub_cancel]
  have diff : s330.regs.get .rdi = addr (p+n-x) := by rw [r327 _ (by decide),r324 _ (by decide),tmp]
  have count : s330.regs.get .rbx = addr n := by rw [r327 _ (by decide),r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),r312 _ (by decide),h.count]
  have delta : s330.regs.get .rax = addr (p+n-x)-addr n := by rw [x327,x324,tmp,r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),r312 _ (by decide),h.count]
  refine ⟨_,keep,((((((p312.join p317).join p321).join p324).join p327).join p330).join p333),?_,by rw [r333 _ (by decide),r330,r327 _ (by decide),r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),v],by rw [r333 _ (by decide),r330,r327 _ (by decide),r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),r312 _ (by decide),ix],
    by rw [r333 _ (by decide),r330,r327 _ (by decide),r324 _ (by decide),r321 _ (by decide),r317 _ (by decide),r312 _ (by decide),pv],mm⟩
  rw [x333,r330,cf330,diff,count,delta,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p+n-x < 2^64),Nat.mod_eq_of_lt (by omega : n < 2^64),candidateValue lt hp]
  by_cases small : p+n-x < n
  · simp [small]
  · simp only [small,decide_false,Bool.not_false,ite_true,ite_false]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    omega


end Lantern.X86_64.ShuffledPermutation
