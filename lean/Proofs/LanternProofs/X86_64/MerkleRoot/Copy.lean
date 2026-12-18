import LanternProofs.X86_64.MerkleRoot.Stage1
import LanternProofs.X86_64.MerkleRoot.Stage2
import LanternProofs.X86_64.MerkleRoot.Stage3
import LanternProofs.X86_64.MerkleRoot.Stage0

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

variable {x y idx cur : Nat} {v : Reference.MerkleRoot.Root}

def copies (e : Env) := [entry e 114 i114,entry e 117 i117,entry e 122 i122,entry e 125 i125,entry e 130 i130,entry e 134 i134,entry e 139 i139,entry e 143 i143,entry e 148 i148,entry e 152 i152,entry e 157 i157,entry e 161 i161,entry e 166 i166,entry e 170 i170,entry e 175 i175,entry e 179 i179,entry e 184 i184]
def copyAcc (e : Env) (x y : Nat) :=
  [rd (x+0) 8,wr (low e+64) 8,
   rd (y+0) 8,wr (low e+96) 8,
   rd (x+8) 8,wr (low e+72) 8,
   rd (y+8) 8,wr (low e+104) 8,
   rd (x+16) 8,wr (low e+80) 8,
   rd (y+16) 8,wr (low e+112) 8,
   rd (x+24) 8,wr (low e+88) 8,
   rd (y+24) 8,wr (low e+120) 8,wr (low e+128) 8]

theorem copyAll (ha : admitted e m a) (h : Ready e a s 114)
    (l : Source e a x) (r : Source e a y) (first : s.regs.get .rdi = addr x) (second : s.regs.get .rsi = addr y) :
    ∃ t, Ready e a t 193 ∧ Segment e s t (copies e) (copyAcc e x y) ∧
      PairReady t.mem.read (buf e) (rootAt s.mem.read x) (rootAt s.mem.read y) ∧
      (∀ q, ¬Within (buf e+24) 72 q → t.mem.read q = s.mem.read q) ∧ Keep s t := by
  have c0 : Copying e a s.mem.read s x y 114 0 := ⟨h,first,second,stageStart ..⟩
  obtain ⟨s122,c1,w0,k0⟩ := stage0 ha c0 l
  obtain ⟨s130,c2,w1,k1⟩ := stage1 ha c1 r
  obtain ⟨s139,c3,w2,k2⟩ := stage2 ha c2 l
  obtain ⟨s148,c4,w3,k3⟩ := stage3 ha c3 r
  obtain ⟨s157,c5,w4,k4⟩ := stage4 ha c4 l
  obtain ⟨s166,c6,w5,k5⟩ := stage5 ha c5 r
  obtain ⟨s175,c7,w6,k6⟩ := stage6 ha c6 l
  obtain ⟨s184,c8,w7,k7⟩ := stage7 ha c7 r
  have h184 : Ready e a s184 184 := c8.ready
  have loc : s184.regs.get .rsp + 120 = addr (low e+128) := by
    rw [h184.slot];exact (BitVec.ofNat_add (low e+8) 120).symm
  generalize st184 : step i184 s184 = s193
  obtain ⟨pc184,l184,fp184,df184,m184,r184⟩ := exec184 h184.live st184.symm
  have p184 := single ha h184 i184 rfl (by decide) (by decide) st184.symm (xs := [wr (low e+128) 8]) (by simp [accessOf,dataAccesses,operandAccess,i184,Ea.addr,Ea.offset,wr,Size.bytes];exact loc)
  rw [loc] at m184
  obtain ⟨fr,w⟩ := stored (k := 128) ha h184.frame _ (by decide) m184
  obtain ⟨pair,frame⟩ := c8.partialPair.finish (lowFit ha (i := 40) (by decide)) w
  have path := (((((((w0.join w1).join w2).join w3).join w4).join w5).join w6).join w7).join p184
  have keep := ((((((k0.trans k1).trans k2).trans k3).trans k4).trans k5).trans k6).trans k7
  exact ⟨_,h184.store pc184 l184 fp184 df184 r184 fr rfl,path,pair,frame,
    fun g hg => by rw [r184];exact keep g hg⟩

end Lantern.X86_64.MerkleRoot
