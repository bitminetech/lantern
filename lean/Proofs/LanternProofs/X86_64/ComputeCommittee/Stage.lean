import LanternProofs.ComputeCommitteeBounds
import LanternProofs.X86_64.ComputeCommittee.Resume
import LanternProofs.X86_64.ComputeCommittee.Scalar6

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
def setupLog (e : Env) := [entry e 145 i145,entry e 150 i150,entry e 155 i155,entry e 160 i160,entry e 163 i163,entry e 166 i166]
def setupAcc (e : Env) := [wr (low e+48) 8]

theorem shuffle (l : Layout m a) (hi : j < width m a) (ha : admitted e m a) (p : Loop e m a s 145 j) :
    ∃ b t f log, Loop e m a f 176 j ∧ f.regs.get .rax = 0#64 ∧ u64At f.mem.read (buf e+16) = selected m a j ∧
      Segment e s b (setupLog e) (setupAcc e) ∧ ChildTrace e a m j b t f log := by
  let s145 := s
  have h145 : Ready e a s145 145 := p.toReady
  have small := curLt (m := m) (a := a) ⟨l.valid.1,l.valid.2.1⟩ hi.le
  have loc145 : s145.regs.get .rsp + 40 = addr (low e+48) := by
    rw [h145.slot];exact (BitVec.ofNat_add (low e+8) 40).symm
  generalize st145 : X86.step i145 s145 = s150
  obtain ⟨pc145,l145,fp145,df145,m145,r145⟩ := exec145 h145.live st145.symm
  have p145 := single ha h145 i145 rfl (by decide) (by decide) st145.symm (xs := [wr (low e+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i145,Ea.addr,Ea.offset,wr,Size.bytes];exact loc145)
  rw [loc145] at m145
  obtain ⟨fr145,w145⟩ := stored (k := 48) ha h145.frame _ (by decide) m145
  have h150 : Ready e a s150 150 := h145.store pc145 l145 fp145 df145 r145 fr145 rfl
  generalize st150 : X86.step i150 s150 = s155
  obtain ⟨pc150,l150,fp150,df150,m150,x150,r150⟩ := exec150 h150.live st150.symm
  have p150 := single ha h150 i150 rfl (by decide) (by decide) st150.symm (xs := []) (rfl)
  have h155 : Ready e a s155 155 := h150.move pc150 l150 fp150 df150 m150 .rdi r150 ((r150 _ (by decide)).trans h150.slot)
  generalize st155 : X86.step i155 s155 = s160
  obtain ⟨pc155,l155,fp155,df155,m155,x155,r155⟩ := exec155 h155.live st155.symm
  have p155 := single ha h155 i155 rfl (by decide) (by decide) st155.symm (xs := []) (rfl)
  have h160 : Ready e a s160 160 := h155.move pc155 l155 fp155 df155 m155 .rsi r155 ((r155 _ (by decide)).trans h155.slot)
  generalize st160 : X86.step i160 s160 = s163
  obtain ⟨pc160,l160,fp160,df160,m160,x160,r160⟩ := exec160 h160.live st160.symm
  have p160 := single ha h160 i160 rfl (by decide) (by decide) st160.symm (xs := []) (rfl)
  have h163 : Ready e a s163 163 := h160.move pc160 l160 fp160 df160 m160 .rdx r160 ((r160 _ (by decide)).trans h160.slot)
  generalize st163 : X86.step i163 s163 = s166
  obtain ⟨pc163,l163,fp163,df163,m163,x163,r163⟩ := exec163 h163.live st163.symm
  have p163 := single ha h163 i163 rfl (by decide) (by decide) st163.symm (xs := []) (rfl)
  have h166 : Ready e a s166 166 := h163.move pc163 l163 fp163 df163 m163 .rcx r163 ((r163 _ (by decide)).trans h163.slot)
  generalize st166 : X86.step i166 s166 = s171
  obtain ⟨pc166,l166,fp166,df166,m166,x166,r166⟩ := exec166 h166.live st166.symm
  have p166 := single ha h166 i166 rfl (by decide) (by decide) st166.symm (xs := []) (rfl)
  have h171 : Ready e a s171 171 := h166.move pc166 l166 fp166 df166 m166 .r8 r166 ((r166 _ (by decide)).trans h166.slot)

  have prep : Prepared e a s171 := by
    refine ⟨h171,?_,?_,?_,?_,?_⟩
    · rw [r166 _ (by decide),r163 _ (by decide),r160 _ (by decide),r155 _ (by decide),x150,h150.slot];exact (BitVec.ofNat_add (low e+8) 40).symm
    · rw [r166 _ (by decide),r163 _ (by decide),r160 _ (by decide),x155,h155.slot];exact (BitVec.ofNat_add (low e+8) 32).symm
    · rw [r166 _ (by decide),r163 _ (by decide),x160,r155 _ (by decide),r150 _ (by decide),r145,show s145.regs.get .rbp = _ from p.seed]
    · rw [r166 _ (by decide),x163,r160 _ (by decide),r155 _ (by decide),r150 _ (by decide),r145,show s145.regs.get .r14 = _ from p.work]
    · rw [x166,h166.slot];exact (BitVec.ofNat_add (low e+8) 48).symm

  obtain ⟨t,h⟩ := callStep ha prep
  have keep : Keep s s171 := (show Keep s s150 from fun g hg => by rw [r145])
    |>.update .rdi (by simp [sysvCalleeSaved]) r150 |>.update .rsi (by simp [sysvCalleeSaved]) r155 |>.update .rdx (by simp [sysvCalleeSaved]) r160
    |>.update .rcx (by simp [sysvCalleeSaved]) r163 |>.update .r8 (by simp [sysvCalleeSaved]) r166
  have eq (q : Val) (sep : ¬Within (low e) 8 q) : t.mem.read q = s150.mem.read q := by
    rw [h.mem _ sep,m166,m163,m160,m155,m150]
  have val := w145.value
  rw [show s145.regs.get .r12 = _ from p.cursor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
  obtain ⟨f,log,q,ok,out,tr⟩ := p.runChild l hi ha h (keep.trans h.regs) h.frame
    ((wordEq (lowFit ha (i := 48) (n := 8) (by decide))
      (fun _ z => eq _ (by unfold Within at *;omega))).trans val) (by
      intro q hq
      have frame (n0 : ¬Within (low e) 8 q) (n1 : ¬Within (low e+48) 8 q) :=
        (eq q n0).trans (w145.frame q n1)
      rcases hq with r|r|ns
      · apply frame <;> unfold Within at * <;> omega
      · apply frame <;> unfold Within buf at * <;> omega
      · exact frame (fun sk => ns (localByte ha (i := 0) (by decide) sk)) (fun sk => ns (localByte ha (by decide) sk)))
  exact ⟨_,_,_,_,q,ok,out,(((((p145.join p150).join p155).join p160).join p163).join p166),tr⟩

end Lantern.X86_64.ComputeCommittee
