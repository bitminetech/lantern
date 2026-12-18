import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Before
import LanternProofs.X86_64.ComputeCommittee.Arithmetic
import LanternProofs.X86_64.ComputeCommittee.Scalar2

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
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
abbrev BaseReg (d : GPR) := d = .rbx ∨ d = .rbp ∨ d = .r14 ∨ d = .r9

theorem Base.carry (h : Base e m a s i) (ht : Ready e a t j)
    (mem : t.mem = s.mem) (r : ∀ d, BaseReg d → t.regs.get d = s.regs.get d) :
    Base e m a t j :=
  ⟨ht,(r .rbx (by decide)).trans h.input,(r .rbp (by decide)).trans h.seed,
    (r .r14 (by decide)).trans h.work,(r .r9 (by decide)).trans h.out,
    mem.symm ▸ h.saved,mem.symm ▸ h.original,by rw [mem];exact h.count⟩

theorem checkCount (ha : admitted e m a) (h : Base e m a s 38)
    (ct : s.regs.get .rcx = addr (u64At m a.count)) :
    ∃ t, Base e m a t (if u64At m a.count ≠ 0 then 47 else 227) ∧
      Segment e s t [entry e 38 i38,entry e 41 i41] [] ∧ t.regs = s.regs := by
  let s38 := s
  have h38 : Ready e a s38 38 := h.toReady
  generalize st38 : X86.step i38 s38 = s41
  obtain ⟨pc38,l38,fp38,df38,m38,zf38,r38⟩ := exec38 h38.live st38.symm
  have p38 := single ha h38 i38 rfl (by decide) (by decide) st38.symm (xs := []) (rfl)
  have h41 : Ready e a s41 41 := h38.store pc38 l38 fp38 df38 r38 (by unfold Frame;rw [m38];exact h38.frame) rfl

  obtain ⟨t,ht,w,mem,r⟩ := branch41 ha h41 (u64At m a.count ≠ 0) (by
    change s41.flags.zf = true ↔ _
    rw [zf38,beq_iff_eq,show s38.regs.get .rcx = _ from ct,addrZero (GetRandaoMix.u64At_lt m _)]
    exact not_not.symm)
  exact ⟨_,h.carry ht (mem.trans m38) (by intro d _;rw [r,r38]),p38.join w,r.trans r38⟩

theorem checkIndex (ha : admitted e m a) (h : Base e m a s 47)
    (ix : s.regs.get .rsi = addr (u64At m a.index)) (n : s.regs.get .rax = addr (len m a)) :
    ∃ t, Base e m a t (if next m a < 2^64 then 60 else 220) ∧
      Segment e s t [entry e 47 i47,entry e 50 i50,entry e 54 i54] [] ∧ t.regs.get .rsi = addr (next m a) ∧
      t.regs.get .r8 = addr (len m a) ∧ ∀ d, d ≠ .r8 → d ≠ .rsi → t.regs.get d = s.regs.get d := by
  let s47 := s
  have h47 : Ready e a s47 47 := h.toReady
  generalize st47 : X86.step i47 s47 = s50
  obtain ⟨pc47,l47,fp47,df47,m47,x47,r47⟩ := exec47 h47.live st47.symm
  have p47 := single ha h47 i47 rfl (by decide) (by decide) st47.symm (xs := []) (rfl)
  have h50 : Ready e a s50 50 := h47.move pc47 l47 fp47 df47 m47 .r8 r47 ((r47 _ (by decide)).trans h47.slot)
  generalize st50 : X86.step i50 s50 = s54
  obtain ⟨pc50,l50,fp50,zf50,df50,m50,x50,r50⟩ := exec50 h50.live st50.symm
  have p50 := single ha h50 i50 rfl (by decide) (by decide) st50.symm (xs := []) (rfl)
  have h54 : Ready e a s54 54 := h50.move pc50 l50 fp50 df50 m50 .rsi r50 ((r50 _ (by decide)).trans h50.slot)

  have nz : s50.regs.get .rsi + 1 = addr (next m a) := by
    rw [r47 _ (by decide),show s47.regs.get .rsi = _ from ix];exact (BitVec.ofNat_add _ 1).symm
  obtain ⟨t,ht,w,mem,r⟩ := branch54 ha h54 (next m a < 2^64) (by
    change s54.flags.zf = true ↔ _
    rw [zf50,nz,beq_iff_eq];exact nextZero m a)
  have eq (d) (u : d ≠ .r8) (v : d ≠ .rsi) : t.regs.get d = s.regs.get d := by rw [r,r50 _ v,r47 _ u]
  refine ⟨_,h.carry ht (mem.trans (m50.trans m47)) ?_,(p47.join p50).join w,?_,?_,eq⟩
  · rintro d (rfl|rfl|rfl|rfl) <;> exact eq _ (by decide) (by decide)
  · rw [r,x50,nz]
  · rw [r,r50 _ (by decide),x47];exact n

theorem checkProduct (ha : admitted e m a) (h : Base e m a s 60)
    (n : s.regs.get .rax = addr (len m a)) (ix : s.regs.get .rsi = addr (next m a)) (fit : next m a < 2^64) :
    ∃ t, Base e m a t (if product m a < 2^64 then 72 else 220) ∧
      Segment e s t [entry e 60 i60,entry e 63 i63,entry e 66 i66] [] ∧
      (product m a < 2^64 → t.regs.get .rax = addr (product m a) ∧ t.regs.get .rdx = 0) ∧
      ∀ d, d ≠ .rax → d ≠ .rdx → t.regs.get d = s.regs.get d := by
  let s63 := X86.step i60 s
  obtain ⟨live,mm,pc,fp,df,lo,hi,regs⟩ := step_mul_reg .rsi 3 s h.live
  have h63 : Ready e a s63 63 := by
    refine ⟨?_,live,(regs _ (by decide) (by decide)).trans h.slot,fp.trans h.fp,df.trans h.df,?_⟩
    · rw [show s63.rip = _ from pc,h.pc,BitVec.add_assoc];rfl
    · unfold Frame;rw [show s63.mem = _ from mm];exact h.frame
  have p60 := single ha h.toReady i60 rfl (by decide) (by decide) (t := s63) rfl (xs := []) rfl
  have nf : len m a < 2^64 := GetRandaoMix.u64At_lt _ _
  have high : (s63.regs.get .rdx == 0#64) = decide (product m a < 2^64) := by
    rw [show s63.regs.get .rdx = _ from hi,mulPair_hi_zero_iff,n,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt fit];rfl
  generalize st63 : X86.step i63 s63 = s66
  obtain ⟨pc63,l63,fp63,df63,m63,zf63,r63⟩ := exec63 h63.live st63.symm
  have p63 := single ha h63 i63 rfl (by decide) (by decide) st63.symm (xs := []) (rfl)
  have h66 : Ready e a s66 66 := h63.store pc63 l63 fp63 df63 r63 (by unfold Frame;rw [m63];exact h63.frame) rfl

  obtain ⟨t,ht,w,mem,r⟩ := branch66 ha h66 (product m a < 2^64) (by
    change (!s66.flags.zf) = true ↔ _
    rw [zf63,show (0 : Val) = 0#64 from rfl,high];simp)
  have eq (d) (u : d ≠ .rax) (v : d ≠ .rdx) : t.regs.get d = s.regs.get d := by
    rw [r,r63];exact regs _ u v
  refine ⟨_,h.carry ht (mem.trans (m63.trans mm)) ?_,(p60.join p63).join w,?_,eq⟩
  · rintro d (rfl|rfl|rfl|rfl) <;> exact eq _ (by decide) (by decide)
  · intro small
    rw [r,r63]
    refine ⟨?_,beq_iff_eq.mp (high.trans (decide_eq_true small))⟩
    have eprod : (s.regs.get .rax).toNat * (s.regs.get .rsi).toNat = product m a := by
      rw [n,ix,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt nf,Nat.mod_eq_of_lt fit];rfl
    exact lo.trans ((mulPair_fst_toNat _ _ (by rw [eprod];exact small)).trans (congrArg addr eprod))

end Lantern.X86_64.ComputeCommittee
