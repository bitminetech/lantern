import LanternProofs.X86_64.MerkleBranch.Stage1
import LanternProofs.X86_64.MerkleBranch.Stage2
import LanternProofs.X86_64.MerkleBranch.Stage3
import LanternProofs.X86_64.MerkleBranch.Stage0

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

variable {x y idx cur : Nat} {v : Reference.MerkleBranch.Root}

def copies (e : Env) := [entry e 65 i65,entry e 68 i68,entry e 73 i73,entry e 76 i76,entry e 81 i81,entry e 85 i85,entry e 90 i90,entry e 94 i94,entry e 99 i99,entry e 103 i103,entry e 108 i108,entry e 112 i112,entry e 117 i117,entry e 121 i121,entry e 126 i126,entry e 130 i130,entry e 135 i135]
def copyAcc (e : Env) (x y : Nat) :=
  [rd (x+0) 8,wr (low e+64) 8,
   rd (y+0) 8,wr (low e+96) 8,
   rd (x+8) 8,wr (low e+72) 8,
   rd (y+8) 8,wr (low e+104) 8,
   rd (x+16) 8,wr (low e+80) 8,
   rd (y+16) 8,wr (low e+112) 8,
   rd (x+24) 8,wr (low e+88) 8,
   rd (y+24) 8,wr (low e+120) 8,wr (low e+128) 8]

theorem copyAll (ha : admitted e m a) (h : Ready e a s 65)
    (l : Source e a x) (r : Source e a y) (first : s.regs.get .rdi = addr x) (second : s.regs.get .rsi = addr y) :
    ∃ t, Ready e a t 144 ∧ Segment e s t (copies e) (copyAcc e x y) ∧
      PairReady t.mem.read (buf e) (rootAt s.mem.read x) (rootAt s.mem.read y) ∧
      (∀ q, ¬Within (buf e+24) 72 q → t.mem.read q = s.mem.read q) ∧ Keep s t := by
  have c0 : Copying e a s.mem.read s x y 65 0 := ⟨h,first,second,stageStart ..⟩
  obtain ⟨s73,c1,w0,k0⟩ := stage0 ha c0 l
  obtain ⟨s81,c2,w1,k1⟩ := stage1 ha c1 r
  obtain ⟨s90,c3,w2,k2⟩ := stage2 ha c2 l
  obtain ⟨s99,c4,w3,k3⟩ := stage3 ha c3 r
  obtain ⟨s108,c5,w4,k4⟩ := stage4 ha c4 l
  obtain ⟨s117,c6,w5,k5⟩ := stage5 ha c5 r
  obtain ⟨s126,c7,w6,k6⟩ := stage6 ha c6 l
  obtain ⟨s135,c8,w7,k7⟩ := stage7 ha c7 r
  have h135 : Ready e a s135 135 := c8.ready
  have loc : s135.regs.get .rsp + 120 = addr (low e+128) := by
    rw [h135.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  generalize st135 : step i135 s135 = s144
  obtain ⟨pc135,l135,fp135,df135,m135,r135⟩ := exec135 h135.live st135.symm
  have p135 := single ha h135 i135 rfl (by decide) (by decide) st135.symm (xs := [wr (low e+128) 8]) (by simp [accessOf,dataAccesses,operandAccess,i135,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc] at m135
  obtain ⟨fr,w⟩ := stored (k := 128) ha h135.frame _ (by decide) m135
  obtain ⟨pair,frame⟩ := c8.partialPair.finish (lowFit ha (i := 40) (by decide)) w
  have path := (((((((w0.join w1).join w2).join w3).join w4).join w5).join w6).join w7).join p135
  have keep := ((((((k0.trans k1).trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
  exact ⟨_,h135.store pc135 l135 fp135 df135 r135 fr rfl,path,pair,frame,
    fun g hg => by rw [r135];exact keep g hg⟩

end Lantern.X86_64.MerkleBranch
