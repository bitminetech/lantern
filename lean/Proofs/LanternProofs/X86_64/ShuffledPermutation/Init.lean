import LanternProofs.ShuffledPermutationHeaders
import LanternProofs.X86_64.ShuffledPermutation.Output
import LanternProofs.X86_64.ShuffledPermutation.Scalar5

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




structure Prepared (e : Env) (a : Args) (s : Cpu) (n : Nat) : Prop extends Output e a s n where
  out : s.regs.get .r13 = addr (a.out+24)

def prepLog (e : Env) := [entry e 116 i116,entry e 120 i120]
theorem prepare (ha : admitted e m a) (h116 : Ready e a s116 116)
    (h : Output e a s116 n) (out : s116.regs.get .r13 = addr a.out) :
    ∃ t, Ready e a t 122 ∧ Segment e s116 t (prepLog e) [] ∧
      Prepared e a t n ∧ t.regs.get .rax = addr 0 := by
  generalize st116 : X86.step i116 s116 = s120
  obtain ⟨pc116,l116,fp116,df116,m116,x116,r116⟩ := exec116 h116.live st116.symm
  have p116 := single ha h116 i116 rfl (by decide) (by decide) st116.symm (xs := []) (rfl)
  have h120 : Ready e a s120 120 := h116.move pc116 l116 fp116 df116 m116 .r13 r116 ((r116 _ (by decide)).trans h116.slot)
  generalize st120 : X86.step i120 s120 = s122
  obtain ⟨pc120,l120,fp120,df120,m120,x120,r120⟩ := exec120 h120.live st120.symm
  have p120 := single ha h120 i120 rfl (by decide) (by decide) st120.symm (xs := []) (rfl)
  have h122 : Ready e a s122 122 := h120.move pc120 l120 fp120 df120 m120 .rax r120 ((r120 _ (by decide)).trans h120.slot)
  have mm : s122.mem = s116.mem := m120.trans m116
  refine ⟨_,h122,p116.join p120,⟨⟨by rw [mm];exact h.saved,by rw [mm];exact h.heads,
    by rw [mm];exact h.bc,?_,?_,?_⟩,?_⟩,x120⟩
  · rw [r120 _ (by decide),r116 _ (by decide),h.count]
  · rw [r120 _ (by decide),r116 _ (by decide),h.seed]
  · rw [r120 _ (by decide),r116 _ (by decide),h.work]
  · rw [r120 _ (by decide),x116,out];exact (BitVec.ofNat_add _ 24).symm

def initLog (e : Env) := [entry e 122 i122,entry e 127 i127,entry e 130 i130,entry e 133 i133]
def initAcc (a : Args) (k : Nat) := [wr (slot a k) 8]

theorem initStep (l : Layout m a n) (ha : admitted e m a)
    (h122 : Ready e a s122 122) (h : Prepared e a s122 n)
    (hk : k < n) (ix : s122.regs.get .rax = addr k) (init : Init a s122.mem.read k) :
    ∃ t, Ready e a t (if k+1 < n then 122 else 135) ∧
      Segment e s122 t (initLog e) (initAcc a k) ∧ Prepared e a t n ∧
      t.regs.get .rax = addr (k+1) ∧ Init a t.mem.read (k+1) := by
  have small := l.limit
  have ptr : s122.regs.get .r13 + s122.regs.get .rax * 8 = addr (slot a k) := by
    rw [h.out,ix,slot,Nat.mul_comm 8 k];unfold addr;simp only [BitVec.ofNat_add,BitVec.ofNat_mul];rfl
  generalize st122 : X86.step i122 s122 = s127
  obtain ⟨pc122,l122,fp122,df122,m122,r122⟩ := exec122 h122.live st122.symm
  have p122 := single ha h122 i122 rfl (by decide) (by decide) st122.symm (xs := [wr (slot a k) 8]) (by simp [accessOf,dataAccesses,operandAccess,i122,Ea.addr,Ea.offset,wr,Size.bytes];exact ptr)

  rw [ptr] at m122
  obtain ⟨fr,sv,wr⟩ := outputStore ha h122 h.saved (l.slotFit hk)
    (fun _ z => l.slotRange hk z) m122 (x := k)
    (by rw [ix,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)])
  have h127 : Ready e a s127 127 := h122.store pc122 l122 fp122 df122 r122 fr rfl
  generalize st127 : X86.step i127 s127 = s130
  obtain ⟨pc127,l127,fp127,df127,m127,x127,r127⟩ := exec127 h127.live st127.symm
  have p127 := single ha h127 i127 rfl (by decide) (by decide) st127.symm (xs := []) (rfl)
  have h130 : Ready e a s130 130 := h127.move pc127 l127 fp127 df127 m127 .rax r127 ((r127 _ (by decide)).trans h127.slot)
  generalize st130 : X86.step i130 s130 = s133
  obtain ⟨pc130,l130,fp130,df130,m130,cf130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by decide) (by decide) st130.symm (xs := []) (rfl)
  have h133 : Ready e a s133 133 := h130.store pc130 l130 fp130 df130 r130 (by unfold Frame;rw [m130];exact h130.frame) rfl

  have next : s130.regs.get .rax = addr (k+1) := by
    rw [x127,r122,ix];exact (BitVec.ofNat_add _ 1).symm
  obtain ⟨t,ht,p133,mt,rt⟩ := branch133 ha h133 (¬ k+1 < n) (by
    simp [Cc.eval,cf130,next,r127 _ (by decide : GPR.rbx ≠ .rax),r122,h.count,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n < 2^64 by omega),Nat.mod_eq_of_lt (show k+1 < 2^64 by omega)];omega)
  rw [ite_not] at ht
  have same : t.mem = s127.mem := by rw [mt,m130,m127]
  have reg (g) (ng : g ≠ GPR.rax) : t.regs.get g = s122.regs.get g := by
    rw [rt,r130,r127 g ng,r122]
  refine ⟨_,ht,((p122.join p127).join p130).join p133,
    ⟨⟨by rw [same];exact sv,by rw [same];exact h.heads.write l hk wr,?_,?_,?_,?_⟩,?_⟩,
    by rw [rt,r130,next],by rw [same];exact init.step l hk wr⟩
  · rw [same]
    exact (wordEq (lowFit ha (by decide)) (fun q hq => wr.frame q fun hw =>
      (ha.2.1.stackApart q (inStack ha (localByte ha (by decide) hq))).2.2
        (.inr (l.slotRange hk hw)))).trans h.bc
  · exact (reg _ (by decide)).trans h.count
  · exact (reg _ (by decide)).trans h.seed
  · exact (reg _ (by decide)).trans h.work
  · exact (reg _ (by decide)).trans h.out

def identityLog (e : Env) (k : Nat) := (List.range k).flatMap (fun _ => initLog e)
def identityAcc (a : Args) (k : Nat) := (List.range k).flatMap (initAcc a)

theorem initLoop (l : Layout m a n) (ha : admitted e m a)
    (start : Ready e a s 122) (h : Prepared e a s n)
    (pos : 0 < n) (ix : s.regs.get .rax = addr 0) (le : k ≤ n) :
    ∃ t, Ready e a t (if k < n then 122 else 135) ∧
      Segment e s t (identityLog e k) (identityAcc a k) ∧ Prepared e a t n ∧
      t.regs.get .rax = addr k ∧ Init a t.mem.read k := by
  induction k with
  | zero =>
    rw [ite_eq_left pos]
    exact ⟨_,start,⟨.nil _,by simp [identityLog],rfl,by simp [identityLog,obs,observe]⟩,h,ix,by intro j hj;omega⟩
  | succ k ih =>
    obtain ⟨t,ht,path,pre,idx,arr⟩ := ih (by omega)
    rw [ite_eq_left (show k < n by omega)] at ht
    obtain ⟨r,hr,step,fin,val,xs⟩ := initStep l ha ht pre (by omega) idx arr
    simp only [identityLog,identityAcc,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,hr,path.join step,fin,val,xs⟩

end Lantern.X86_64.ShuffledPermutation
