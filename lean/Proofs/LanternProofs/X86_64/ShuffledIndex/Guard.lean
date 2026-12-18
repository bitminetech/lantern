import LanternProofs.X86_64.ShuffledIndex.Read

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

private theorem highBits {n : Nat} (hn : n < 2^64) (pos : 0 < n) :
    ((addr n - 1#64) >>> 40 = 0#64) ↔ n ≤ 2^40 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hn]
  change ((2^64 - 1 + n) % 2^64)/2^40 = 0 ↔ _
  omega


def limitLog (e : Env) := [entry e 32 i32,entry e 36 i36,entry e 40 i40]
theorem limit {s32 : Cpu} (ha : admitted e m a) (h32 : Base e m a s32 32 (start m a)) (lt : start m a < total m a) :
    ∃ t, Base e m a t (if total m a ≤ 2^40 then 46 else 271) (start m a) ∧
      Segment e s32 t (limitLog e) [] ∧ t.regs.get .rdx = s32.regs.get .rdx := by
  generalize st32 : X86.step i32 s32 = s36
  obtain ⟨pc32,l32,fp32,df32,m32,x32,r32⟩ := exec32 h32.live st32.symm
  have p32 := single ha h32.toReady i32 rfl (by decide) (by decide) st32.symm (xs := []) (rfl)
  have h36 : Ready e a s36 36 := h32.toReady.move pc32 l32 fp32 df32 m32 .rax r32 ((r32 _ (by decide)).trans h32.slot)
  generalize st36 : X86.step i36 s36 = s40
  obtain ⟨pc36,l36,fp36,df36,m36,zf36,x36,r36⟩ := exec36 h36.live st36.symm
  have p36 := single ha h36 i36 rfl (by decide) (by decide) st36.symm (xs := []) (rfl)
  have h40 : Ready e a s40 40 := h36.move pc36 l36 fp36 df36 m36 .rax r36 ((r36 _ (by decide)).trans h36.slot)
  have check := highBits (GetRandaoMix.u64At_lt m a.count) (Nat.zero_lt_of_lt lt)
  obtain ⟨t,ht,p40,mt,rt⟩ := branch40 ha h40 (total m a ≤ 2^40) (by
    simp [Cc.eval,zf36,x32,h32.count,check,total])
  have mm : t.mem = s32.mem := by rw [mt,m36,m32]
  refine ⟨_,⟨ht,mm.symm ▸ h32.saved,mm.symm ▸ h32.original,?_,?_,?_⟩,((p32.join p36).join p40),?_⟩
  all_goals rw [rt,r36 _ (by decide),r32 _ (by decide)]
  · exact h32.idx
  · exact h32.count
  · exact h32.out

end Lantern.X86_64.ShuffledIndex
