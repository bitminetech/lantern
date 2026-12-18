import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Counter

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




variable {j : Nat}

def incLog (e : Env) := [entry e 302 i302,entry e 307 i307]
def incAcc (e : Env) := [rd (low e+16) 8,wr (low e+16) 8]

theorem increment (l : Layout m a n) (ha : admitted e m a) (h : Round e m a s 302 n j)
    (hk : k < 2^32) (bc : u64At s.mem.read (low e+16) = k) :
    ∃ t, Round e m a t 244 n j ∧ Segment e s t (incLog e) (incAcc e) ∧
      t.regs.get .r15 = s.regs.get .r15 ∧ u64At t.mem.read (low e+16) = k+1 ∧
      ∀ q, Writable a q → t.mem.read q = s.mem.read q := by
  let s302 := s
  have h302 : Ready e a s302 302 := h.toReady
  have loc : s302.regs.get .rsp + 8 = addr (low e+16) := by
    rw [h302.slot];exact (BitVec.ofNat_add (low e+8) 8).symm
  generalize st302 : X86.step i302 s302 = s307
  obtain ⟨pc302,l302,fp302,df302,m302,r302⟩ := exec302 h302.live st302.symm
  have p302 := single ha h302 i302 rfl (by decide) (by decide) st302.symm (xs := incAcc e) (by simp [incAcc,accessOf,dataAccesses,operandAccess,i302,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc)

  rw [loc,readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (lowFit ha (by decide)),bc,
    show addr k + 1 = addr (k+1) from (BitVec.ofNat_add _ 1).symm] at m302
  obtain ⟨fr,w⟩ := stored (k := 16) ha h302.frame _ (by decide) m302
  have h307 : Ready e a s307 307 := h302.store pc302 l302 fp302 df302 r302 fr rfl
  have pc : s307.rip + addr 2 + (-65) = origin e + addr 244 := by
    rw [h307.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have can : canonical (s307.rip + addr 2 + (-65)) = true := by
    rw [pc];exact bytesLoaded_canonical_at (initial ha).1 244 (by rw [bodySize];decide)
  let t := {s307 with rip := origin e + addr 244}
  have eq : t = step i307 s307 := by rw [i307,step_jmp_rel _ h307.live can,pc]
  have p307 := single ha h307 i307 rfl (by decide) (by decide) eq (xs := []) rfl

  have ht : Ready e a t 244 := ⟨rfl,h307.live,h307.slot,h307.fp,h307.df,h307.frame⟩
  obtain ⟨fin,same⟩ := h.counter l ha ht (by intro g _;change s307.regs.get g = _;rw [r302]) w
  exact ⟨_,fin,p302.join p307,by change s307.regs.get .r15 = _;rw [r302],
    w.value.trans (Nat.mod_eq_of_lt (by omega)),same⟩

end Lantern.X86_64.ShuffledPermutation
