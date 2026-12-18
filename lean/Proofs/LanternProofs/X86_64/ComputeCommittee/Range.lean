import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Guard
import LanternProofs.X86_64.ComputeCommittee.Scalar3
import LanternProofs.X86_64.ComputeCommittee.Scalar4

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




theorem divide (ha : admitted e m a) (h : Base e m a s 72) (g : Good m a)
    (n : s.regs.get .r8 = addr (len m a)) (mul : s.regs.get .rax = addr (product m a))
    (zero : s.regs.get .rdx = 0) (ct : s.regs.get .rcx = addr (u64At m a.count)) :
    ∃ t, Base e m a t 95 ∧ Segment e s t [entry e 72 i72,entry e 75 i75,entry e 78 i78,entry e 81 i81,entry e 84 i84,entry e 87 i87,entry e 89 i89,entry e 92 i92] [] ∧
      t.regs.get .r8 = addr (len m a) ∧ t.regs.get .r12 = addr (start m a) ∧ t.regs.get .r13 = addr (stop m a) := by
  let s72 := s
  have h72 : Ready e a s72 72 := h.toReady
  have cf := GetRandaoMix.u64At_lt m a.count
  have nz : addr (u64At m a.count) ≠ 0#64 := mt (addrZero cf).mp g.1
  generalize st72 : X86.step i72 s72 = s75
  obtain ⟨pc72,l72,fp72,df72,m72,x72,r72⟩ := exec72 h72.live st72.symm
  have p72 := single ha h72 i72 rfl (by decide) (by decide) st72.symm (xs := []) (rfl)
  have h75 : Ready e a s75 75 := h72.move pc72 l72 fp72 df72 m72 .rsi r72 ((r72 _ (by decide)).trans h72.slot)
  have cc75 : s75.regs.get .rcx = addr (u64At m a.count) := by rw [r72 _ (by decide)];exact ct
  have num75 : s75.regs.get .rax = addr (product m a) := by rw [r72 _ (by decide)];exact mul
  let s78 := X86.step i75 s75
  obtain ⟨live75,m75,pc75,fp75,df75,q75,_,r75⟩ := exec75 s75 h75.live (by rw [r72 _ (by decide)];exact zero) (by rw [cc75];exact nz)
  have h78 : Ready e a s78 78 := by
    refine ⟨?_,live75,(r75 _ (by decide) (by decide)).trans h75.slot,fp75.trans h75.fp,df75.trans h75.df,?_⟩
    · rw [show s78.rip = _ from pc75,h75.pc,BitVec.add_assoc];rfl
    · unfold Frame;rw [show s78.mem = _ from m75];exact h75.frame
  have p75 := single ha h75 i75 rfl (by decide) (by decide) (t := s78) rfl (xs := []) rfl
  have val75 : s78.regs.get .rax = addr (stop m a) := by
    rw [show s78.regs.get .rax = _ from q75,num75,cc75,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (g.2.2),Nat.mod_eq_of_lt cf];rfl
  generalize st78 : X86.step i78 s78 = s81
  obtain ⟨pc78,l78,fp78,df78,m78,x78,r78⟩ := exec78 h78.live st78.symm
  have p78 := single ha h78 i78 rfl (by decide) (by decide) st78.symm (xs := []) (rfl)
  have h81 : Ready e a s81 81 := h78.move pc78 l78 fp78 df78 m78 .r13 r78 ((r78 _ (by decide)).trans h78.slot)
  generalize st81 : X86.step i81 s81 = s84
  obtain ⟨pc81,l81,fp81,df81,m81,x81,r81⟩ := exec81 h81.live st81.symm
  have p81 := single ha h81 i81 rfl (by decide) (by decide) st81.symm (xs := []) (rfl)
  have h84 : Ready e a s84 84 := h81.move pc81 l81 fp81 df81 m81 .rax r81 ((r81 _ (by decide)).trans h81.slot)
  generalize st84 : X86.step i84 s84 = s87
  obtain ⟨pc84,l84,fp84,df84,m84,x84,r84⟩ := exec84 h84.live st84.symm
  have p84 := single ha h84 i84 rfl (by decide) (by decide) st84.symm (xs := []) (rfl)
  have h87 : Ready e a s87 87 := h84.move pc84 l84 fp84 df84 m84 .rax r84 ((r84 _ (by decide)).trans h84.slot)
  generalize st87 : X86.step i87 s87 = s89
  obtain ⟨pc87,l87,fp87,df87,m87,x87,r87⟩ := exec87 h87.live st87.symm
  have p87 := single ha h87 i87 rfl (by decide) (by decide) st87.symm (xs := []) (rfl)
  have h89 : Ready e a s89 89 := h87.move pc87 l87 fp87 df87 m87 .rdx r87 ((r87 _ (by decide)).trans h87.slot)
  have cc89 : s89.regs.get .rcx = addr (u64At m a.count) := by rw [r87 _ (by decide),r84 _ (by decide),r81 _ (by decide),r78 _ (by decide),r75 _ (by decide) (by decide),r72 _ (by decide)];exact ct
  have num89 : s89.regs.get .rax = addr (len m a * u64At m a.index) := by rw [r87 _ (by decide),x84,x81,r78 _ (by decide),r75 _ (by decide) (by decide),x72,show s72.regs.get .rax = _ from mul,r81 _ (by decide),r78 _ (by decide),r75 _ (by decide) (by decide),r72 _ (by decide),show s72.regs.get .r8 = _ from n,difference]
  let s92 := X86.step i89 s89
  obtain ⟨live89,m89,pc89,fp89,df89,q89,_,r89⟩ := exec75 s89 h89.live (x87) (by rw [cc89];exact nz)
  have h92 : Ready e a s92 92 := by
    refine ⟨?_,live89,(r89 _ (by decide) (by decide)).trans h89.slot,fp89.trans h89.fp,df89.trans h89.df,?_⟩
    · rw [show s92.rip = _ from pc89,h89.pc,BitVec.add_assoc];rfl
    · unfold Frame;rw [show s92.mem = _ from m89];exact h89.frame
  have p89 := single ha h89 i89 rfl (by decide) (by decide) (t := s92) rfl (xs := []) rfl
  have val89 : s92.regs.get .rax = addr (start m a) := by
    rw [show s92.regs.get .rax = _ from q89,num89,cc89,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (firstFit g),Nat.mod_eq_of_lt cf];rfl
  generalize st92 : X86.step i92 s92 = s95
  obtain ⟨pc92,l92,fp92,df92,m92,x92,r92⟩ := exec92 h92.live st92.symm
  have p92 := single ha h92 i92 rfl (by decide) (by decide) st92.symm (xs := []) (rfl)
  have h95 : Ready e a s95 95 := h92.move pc92 l92 fp92 df92 m92 .r12 r92 ((r92 _ (by decide)).trans h92.slot)
  refine ⟨_,h.carry h95 ?_ ?_,(((((((p72.join p75).join p78).join p81).join p84).join p87).join p89).join p92),?_,x92.trans val89,?_⟩
  · exact m92.trans (m89.trans (m87.trans (m84.trans (m81.trans (m78.trans (m75.trans m72))))))
  · rintro d (rfl|rfl|rfl|rfl) <;> rw [r92 _ (by decide),r89 _ (by decide) (by decide),r87 _ (by decide),r84 _ (by decide),r81 _ (by decide),r78 _ (by decide),r75 _ (by decide) (by decide),r72 _ (by decide)]
  · rw [r92 _ (by decide),r89 _ (by decide) (by decide),r87 _ (by decide),r84 _ (by decide),r81 _ (by decide),r78 _ (by decide),r75 _ (by decide) (by decide),r72 _ (by decide)];exact n
  · rw [r92 _ (by decide),r89 _ (by decide) (by decide),r87 _ (by decide),r84 _ (by decide),r81 _ (by decide),x78,val75]

theorem test95 (ha : admitted e m a) (h : Base e m a s 95) (g : Good m a)
    (u : s.regs.get .r12 = addr (start m a)) (v : s.regs.get .r13 = addr (stop m a)) :
    ∃ t, Base e m a t (if start m a ≠ stop m a then 100 else 105) ∧
      Segment e s t [entry e 95 i95,entry e 98 i98] [] ∧ t.regs = s.regs := by
  let s95 := s
  have h95 : Ready e a s95 95 := h.toReady
  generalize st95 : X86.step i95 s95 = s98
  obtain ⟨pc95,l95,fp95,df95,m95,cf95,zf95,r95⟩ := exec95 h95.live st95.symm
  have p95 := single ha h95 i95 rfl (by decide) (by decide) st95.symm (xs := []) (rfl)
  have h98 : Ready e a s98 98 := h95.store pc95 l95 fp95 df95 r95 (by unfold Frame;rw [m95];exact h95.frame) rfl
  obtain ⟨t,ht,w,mem,r⟩ := branch98 ha h98 (start m a ≠ stop m a) (by
    change s98.flags.zf = true ↔ _
    rw [zf95,show s95.regs.get .r12 = _ from u,show s95.regs.get .r13 = _ from v,
      beq_iff_eq,show addr (start m a) - addr (stop m a) = 0 ↔ addr (start m a) = addr (stop m a) by bv_omega,
      addrEq (bound g).1 (bound g).2]
    exact not_not.symm)
  exact ⟨_,h.carry ht (mem.trans m95) (by intro k _;rw [r,r95]),p95.join w,r.trans r95⟩

theorem test100 (ha : admitted e m a) (h : Base e m a s 100) (g : Good m a)
    (u : s.regs.get .r8 = addr (len m a)) (v : s.regs.get .r13 = addr (stop m a)) :
    ∃ t, Base e m a t (if len m a ≥ stop m a then 105 else 227) ∧
      Segment e s t [entry e 100 i100,entry e 103 i103] [] ∧ t.regs = s.regs := by
  let s100 := s
  have h100 : Ready e a s100 100 := h.toReady
  generalize st100 : X86.step i100 s100 = s103
  obtain ⟨pc100,l100,fp100,df100,m100,cf100,r100⟩ := exec100 h100.live st100.symm
  have p100 := single ha h100 i100 rfl (by decide) (by decide) st100.symm (xs := []) (rfl)
  have h103 : Ready e a s103 103 := h100.store pc100 l100 fp100 df100 r100 (by unfold Frame;rw [m100];exact h100.frame) rfl
  obtain ⟨t,ht,w,mem,r⟩ := branch103 ha h103 (len m a ≥ stop m a) (by
    change s103.flags.cf = true ↔ _
    rw [cf100,show s100.regs.get .r8 = _ from u,show s100.regs.get .r13 = _ from v,
      decide_eq_true_eq,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show len m a < 2^64 from GetRandaoMix.u64At_lt _ _),Nat.mod_eq_of_lt (bound g).2]
    omega)
  exact ⟨_,h.carry ht (mem.trans m100) (by intro k _;rw [r,r100]),p100.join w,r.trans r100⟩

end Lantern.X86_64.ComputeCommittee
