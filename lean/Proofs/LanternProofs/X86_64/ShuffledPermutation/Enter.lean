import LanternProofs.X86_64.ShuffledPermutation.Scalar0
import LanternProofs.X86_64.ShuffledPermutation.Ready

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

def setup (e : Env) := [entry e 0 i0,entry e 1 i1,entry e 2 i2,entry e 4 i4,entry e 6 i6,entry e 8 i8,entry e 10 i10]
def savedAcc (e : Env) := [wr (low e+168) 8,wr (low e+160) 8,wr (low e+152) 8,wr (low e+144) 8,wr (low e+136) 8,wr (low e+128) 8]

theorem opening (ha : admitted e m a) :
    ∃ t, Ready e a t 14 ∧ Segment e e.cpu t (setup e) (savedAcc e) ∧
      Saved e t.mem.read ∧ Original e m t.mem.read ∧ ∀ g, g ≠ .rsp → t.regs.get g = e.cpu.regs.get g := by
  let s0 := e.cpu
  have h0 : Ready e a s0 0 := Ready.init ha
  have reg0 (g) (_ : g ≠ .rsp) : s0.regs.get g = e.cpu.regs.get g := rfl
  have save0 : Saved e s0.mem.read 0 := by intro j hj;omega
  have orig0 : Original e m s0.mem.read := fun q _ => ha.2.1.memory q
  generalize st0 : step i0 s0 = s1
  obtain ⟨pc0,l0,fp0,df0,m0,x0,r0⟩ := exec0 h0.live st0.symm
  have loc0 : s0.regs.get .rsp - 8 = addr (low e+168) := by
    rw [h0.slot]
    change e.cpu.regs.get .rsp - 8#64 = addr (low e+168)
    simp only [lowAddr ha,addr,BitVec.ofNat_add];bv_omega
  have p0 := single ha h0 i0 rfl (by decide) (by decide) st0.symm (xs := [wr (low e+168) 8]) (by change [DataAccess.mk true (s0.regs.get .rsp-8) 8] = _;rw [loc0])
  rw [loc0,reg0 _ (by decide)] at m0
  obtain ⟨fr0,z0⟩ := stored (k := 168) ha h0.frame _ (by decide) m0
  have h1 : Ready e a s1 1 := h0.push pc0 l0 fp0 df0 (x0.trans loc0) fr0
  have reg1 (g) (hg : g ≠ .rsp) : s1.regs.get g = e.cpu.regs.get g := (r0 _ hg).trans (reg0 g hg)
  have save1 : Saved e s1.mem.read 1 := save0.more ha (by decide) z0
  have orig1 : Original e m s1.mem.read :=
    fun q ns => (z0.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig0 q ns)
  generalize st1 : step i1 s1 = s2
  obtain ⟨pc1,l1,fp1,df1,m1,x1,r1⟩ := exec1 h1.live st1.symm
  have loc1 : s1.regs.get .rsp - 8 = addr (low e+160) := by
    rw [h1.slot]
    change addr (low e+168) - 8#64 = addr (low e+160)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have p1 := single ha h1 i1 rfl (by decide) (by decide) st1.symm (xs := [wr (low e+160) 8]) (by change [DataAccess.mk true (s1.regs.get .rsp-8) 8] = _;rw [loc1])
  rw [loc1,reg1 _ (by decide)] at m1
  obtain ⟨fr1,z1⟩ := stored (k := 160) ha h1.frame _ (by decide) m1
  have h2 : Ready e a s2 2 := h1.push pc1 l1 fp1 df1 (x1.trans loc1) fr1
  have reg2 (g) (hg : g ≠ .rsp) : s2.regs.get g = e.cpu.regs.get g := (r1 _ hg).trans (reg1 g hg)
  have save2 : Saved e s2.mem.read 2 := save1.more ha (by decide) z1
  have orig2 : Original e m s2.mem.read :=
    fun q ns => (z1.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig1 q ns)
  generalize st2 : step i2 s2 = s4
  obtain ⟨pc2,l2,fp2,df2,m2,x2,r2⟩ := exec2 h2.live st2.symm
  have loc2 : s2.regs.get .rsp - 8 = addr (low e+152) := by
    rw [h2.slot]
    change addr (low e+160) - 8#64 = addr (low e+152)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have p2 := single ha h2 i2 rfl (by decide) (by decide) st2.symm (xs := [wr (low e+152) 8]) (by change [DataAccess.mk true (s2.regs.get .rsp-8) 8] = _;rw [loc2])
  rw [loc2,reg2 _ (by decide)] at m2
  obtain ⟨fr2,z2⟩ := stored (k := 152) ha h2.frame _ (by decide) m2
  have h4 : Ready e a s4 4 := h2.push pc2 l2 fp2 df2 (x2.trans loc2) fr2
  have reg4 (g) (hg : g ≠ .rsp) : s4.regs.get g = e.cpu.regs.get g := (r2 _ hg).trans (reg2 g hg)
  have save4 : Saved e s4.mem.read 3 := save2.more ha (by decide) z2
  have orig4 : Original e m s4.mem.read :=
    fun q ns => (z2.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig2 q ns)
  generalize st4 : step i4 s4 = s6
  obtain ⟨pc4,l4,fp4,df4,m4,x4,r4⟩ := exec4 h4.live st4.symm
  have loc4 : s4.regs.get .rsp - 8 = addr (low e+144) := by
    rw [h4.slot]
    change addr (low e+152) - 8#64 = addr (low e+144)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have p4 := single ha h4 i4 rfl (by decide) (by decide) st4.symm (xs := [wr (low e+144) 8]) (by change [DataAccess.mk true (s4.regs.get .rsp-8) 8] = _;rw [loc4])
  rw [loc4,reg4 _ (by decide)] at m4
  obtain ⟨fr4,z4⟩ := stored (k := 144) ha h4.frame _ (by decide) m4
  have h6 : Ready e a s6 6 := h4.push pc4 l4 fp4 df4 (x4.trans loc4) fr4
  have reg6 (g) (hg : g ≠ .rsp) : s6.regs.get g = e.cpu.regs.get g := (r4 _ hg).trans (reg4 g hg)
  have save6 : Saved e s6.mem.read 4 := save4.more ha (by decide) z4
  have orig6 : Original e m s6.mem.read :=
    fun q ns => (z4.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig4 q ns)
  generalize st6 : step i6 s6 = s8
  obtain ⟨pc6,l6,fp6,df6,m6,x6,r6⟩ := exec6 h6.live st6.symm
  have loc6 : s6.regs.get .rsp - 8 = addr (low e+136) := by
    rw [h6.slot]
    change addr (low e+144) - 8#64 = addr (low e+136)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have p6 := single ha h6 i6 rfl (by decide) (by decide) st6.symm (xs := [wr (low e+136) 8]) (by change [DataAccess.mk true (s6.regs.get .rsp-8) 8] = _;rw [loc6])
  rw [loc6,reg6 _ (by decide)] at m6
  obtain ⟨fr6,z6⟩ := stored (k := 136) ha h6.frame _ (by decide) m6
  have h8 : Ready e a s8 8 := h6.push pc6 l6 fp6 df6 (x6.trans loc6) fr6
  have reg8 (g) (hg : g ≠ .rsp) : s8.regs.get g = e.cpu.regs.get g := (r6 _ hg).trans (reg6 g hg)
  have save8 : Saved e s8.mem.read 5 := save6.more ha (by decide) z6
  have orig8 : Original e m s8.mem.read :=
    fun q ns => (z6.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig6 q ns)
  generalize st8 : step i8 s8 = s10
  obtain ⟨pc8,l8,fp8,df8,m8,x8,r8⟩ := exec8 h8.live st8.symm
  have loc8 : s8.regs.get .rsp - 8 = addr (low e+128) := by
    rw [h8.slot]
    change addr (low e+136) - 8#64 = addr (low e+128)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have p8 := single ha h8 i8 rfl (by decide) (by decide) st8.symm (xs := [wr (low e+128) 8]) (by change [DataAccess.mk true (s8.regs.get .rsp-8) 8] = _;rw [loc8])
  rw [loc8,reg8 _ (by decide)] at m8
  obtain ⟨fr8,z8⟩ := stored (k := 128) ha h8.frame _ (by decide) m8
  have h10 : Ready e a s10 10 := h8.push pc8 l8 fp8 df8 (x8.trans loc8) fr8
  have reg10 (g) (hg : g ≠ .rsp) : s10.regs.get g = e.cpu.regs.get g := (r8 _ hg).trans (reg8 g hg)
  have save10 : Saved e s10.mem.read 6 := save8.more ha (by decide) z8
  have orig10 : Original e m s10.mem.read :=
    fun q ns => (z8.frame q (fun hw => ns (localByte ha (by decide) hw))).trans (orig8 q ns)
  generalize st10 : step i10 s10 = s14
  obtain ⟨pc10,l10,fp10,df10,m10,x10,r10⟩ := exec10 h10.live st10.symm
  have p10 := single ha h10 i10 rfl (by decide) (by decide) st10.symm (xs := []) (rfl)
  have slot : s14.regs.get .rsp = sp e 14 := by
    rw [x10,h10.slot]
    change addr (low e+128) - 120#64 = addr (low e+8)
    simp only [addr,BitVec.ofNat_add];bv_omega
  have h14 : Ready e a s14 14 := h10.move pc10 l10 fp10 df10 m10 .rsp r10 slot
  exact ⟨s14,h14,((((((p0.join p1).join p2).join p4).join p6).join p8).join p10),m10.symm ▸ save10,m10.symm ▸ orig10,
    fun g hg => (r10 _ hg).trans (reg10 g hg)⟩

end Lantern.X86_64.ShuffledPermutation
