import LanternProofs.X86_64.ConsolidationUpdate.Select
import LanternProofs.X86_64.ConsolidationUpdate.Arithmetic
import LanternProofs.X86_64.ConsolidationUpdate.Scalar4

namespace Lantern.Proofs.X86_64.ConsolidationUpdate

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ChurnUpdate
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ChurnUpdate
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

theorem addrDiff {d f : Nat} (le : f ≤ d) : addr d - addr f = addr (d-f) := by
  have z : addr (d-f) + addr f = addr d := by rw [addr,addr,← BitVec.ofNat_add,Nat.sub_add_cancel le]
  exact (congrArg (fun y => y - addr f) z.symm).trans (BitVec.add_sub_cancel _ _)

theorem addrZero {d : Nat} (fit : d < 2^64) : addr d = 0#64 ↔ d = 0 := by
  rw [← BitVec.toNat_inj,val fit];rfl


theorem Ready.pair (h : Ready e a s i) (pc : t.rip = s.rip + 3#64) (live : t.ms = none)
    (df : t.flags.df = s.flags.df) (mem : t.mem = s.mem)
    (regs : ∀ g, g ≠ .rax → g ≠ .rdx → t.regs.get g = s.regs.get g)
    (slot : sp e i = sp e (i+3)) : Ready e a t (i+3) := by
  refine ⟨?_,live,(regs .rsp (by decide) (by decide)).trans (h.slot.trans slot),?_,df.trans h.df,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];exact congrArg (origin e + ·) (BitVec.ofNat_add i 3).symm
  · intro g hg
    exact (regs g (by intro he;subst g;simp [sysvCalleeSaved] at hg)
      (by intro he;subst g;simp [sysvCalleeSaved] at hg)).trans (h.kept g hg)
  · unfold Frame;rw [mem];exact h.frame

theorem diffLt {u v : Nat} (hu : u < 2^64) : u-v-1 < 2^64 := by omega

def moreLog (e : Env) := [entry e 127 i127, entry e 130 i130, entry e 133 i133, entry e 136 i136, entry e 138 i138, entry e 141 i141, entry e 144 i144, entry e 147 i147]
theorem divide (ha : admitted e m a) (hb : (x m a).Bounded) (h : Data e m a s 127)
    (ep : s.regs.get .rsi = addr (x m a).epoch) (av : s.regs.get .rcx = addr (x m a).available)
    (gt : (x m a).available < (x m a).amount) (nz : (x m a).rate ≠ 0) :
    ∃ t, Segment e s t (moreLog e) [] ∧
      Data e m a t (if 2^64 ≤ (x m a).advanced then 196 else 149) ∧
      t.regs.get .rsi = addr (x m a).advanced ∧ t.regs.get .rcx = addr (x m a).available ∧
      t.regs.get .rax = addr (x m a).more := by
  let s127 := s
  have h127 : Ready e a s127 127 := h.ready
  generalize st127 : step i127 s127 = s130
  obtain ⟨pc127,l127,df127,m127,x127,r127⟩ := exec127 h127.live st127.symm
  have p127 := single ha h127 i127 rfl (by decide) (by decide) st127.symm (xs:=[]) rfl
  have h130 : Ready e a s130 130 := h127.move pc127 l127 df127 m127 .rax (by simp [sysvCalleeSaved]) r127 (by rw [r127 _ (by decide)];exact h127.slot)
  generalize st130 : step i130 s130 = s133
  obtain ⟨pc130,l130,df130,m130,x130,r130⟩ := exec130 h130.live st130.symm
  have p130 := single ha h130 i130 rfl (by decide) (by decide) st130.symm (xs:=[]) rfl
  have h133 : Ready e a s133 133 := h130.move pc130 l130 df130 m130 .rax (by simp [sysvCalleeSaved]) r130 (by rw [r130 _ (by decide)];exact h130.slot)
  generalize st133 : step i133 s133 = s136
  obtain ⟨pc133,l133,df133,m133,x133,r133⟩ := exec133 h133.live st133.symm
  have p133 := single ha h133 i133 rfl (by decide) (by decide) st133.symm (xs:=[]) rfl
  have h136 : Ready e a s136 136 := h133.move pc133 l133 df133 m133 .rax (by simp [sysvCalleeSaved]) r133 (by rw [r133 _ (by decide)];exact h133.slot)
  generalize st136 : step i136 s136 = s138
  obtain ⟨pc136,l136,df136,m136,x136,r136⟩ := exec136 h136.live st136.symm
  have p136 := single ha h136 i136 rfl (by decide) (by decide) st136.symm (xs:=[]) rfl
  have h138 : Ready e a s138 138 := h136.move pc136 l136 df136 m136 .rdx (by simp [sysvCalleeSaved]) r136 (by rw [r136 _ (by decide)];exact h136.slot)

  have lim : s138.regs.get .rdi = addr (x m a).rate := by rw [r136 .rdi (by decide),r133 .rdi (by decide),r130 .rdi (by decide),r127 .rdi (by decide),h.limit]
  have div := exec138 s138 h138.live x136 (by rw [lim];exact mt (addrZero hb.rate).mp nz)
  dsimp only at div
  generalize st138 : step i138 s138 = s141 at div
  obtain ⟨l138,m138,pc138,df138,x138,_,r138⟩ := div
  have p138 := single ha h138 i138 rfl (by decide) (by decide) st138.symm (xs:=[]) rfl
  have h141 : Ready e a s141 141 := h138.pair pc138 l138 df138 m138 r138 rfl
  generalize st141 : step i141 s141 = s144
  obtain ⟨pc141,l141,df141,m141,x141,r141⟩ := exec141 h141.live st141.symm
  have p141 := single ha h141 i141 rfl (by decide) (by decide) st141.symm (xs:=[]) rfl
  have h144 : Ready e a s144 144 := h141.move pc141 l141 df141 m141 .rax (by simp [sysvCalleeSaved]) r141 (by rw [r141 _ (by decide)];exact h141.slot)
  generalize st144 : step i144 s144 = s147
  obtain ⟨pc144,l144,df144,m144,cf144,x144,r144⟩ := exec144 h144.live st144.symm
  have p144 := single ha h144 i144 rfl (by decide) (by decide) st144.symm (xs:=[]) rfl
  have h147 : Ready e a s147 147 := h144.move pc144 l144 df144 m144 .rsi (by simp [sysvCalleeSaved]) r144 (by rw [r144 _ (by decide)];exact h144.slot)

  have hi : s144.regs.get .rax = addr (x m a).more := by
    rw [x141,x138,lim,val hb.rate,r136 .rax (by decide),x133,x130,x127,h.amount,
      r127 .rcx (by decide),av,addrDiff (Nat.le_of_lt gt),
      show (1 : Val) = addr 1 from rfl,addrDiff (Nat.sub_pos_of_lt gt),val (diffLt hb.amount)]
    exact (BitVec.ofNat_add _ 1).symm
  have hi' : s144.regs.get .rsi = addr (x m a).epoch := by rw [r141 .rsi (by decide),r138 .rsi (by decide) (by decide),r136 .rsi (by decide),r133 .rsi (by decide),r130 .rsi (by decide),r127 .rsi (by decide),ep]
  obtain ⟨t,ht,p147,m147,r147⟩ := branch147 ha h147 (2^64 ≤ (x m a).advanced) (by
    change s147.flags.cf = true ↔ _
    rw [cf144,hi',hi,val ((x m a).epochLt hb),val ((x m a).moreLt hb gt),decide_eq_true_eq]
    rfl)
  exact ⟨t,(((((((p127.join p130).join p133).join p136).join p138).join p141).join p144).join p147),⟨⟨ht,by rw [m147,m144,m141,m138,m136,m133,m130,m127];exact h.original,by rw [r147,r144 .r9 (by decide),r141 .r9 (by decide),r138 .r9 (by decide) (by decide),r136 .r9 (by decide),r133 .r9 (by decide),r130 .r9 (by decide),r127 .r9 (by decide),h.verdict]⟩,by rw [m147,m144,m141,m138,m136,m133,m130,m127];exact h.out,by rw [r147,r144 .r8 (by decide),r141 .r8 (by decide),r138 .r8 (by decide) (by decide),r136 .r8 (by decide),r133 .r8 (by decide),r130 .r8 (by decide),r127 .r8 (by decide),h.state],by rw [r147,r144 .r11 (by decide),r141 .r11 (by decide),r138 .r11 (by decide) (by decide),r136 .r11 (by decide),r133 .r11 (by decide),r130 .r11 (by decide),r127 .r11 (by decide),h.amount],by rw [r147,r144 .rdi (by decide),r141 .rdi (by decide),r138 .rdi (by decide) (by decide),r136 .rdi (by decide),r133 .rdi (by decide),r130 .rdi (by decide),r127 .rdi (by decide),h.limit]⟩,
    by rw [r147,x144,hi',hi];exact (BitVec.ofNat_add _ _).symm,
    by rw [r147,r144 .rcx (by decide),r141 .rcx (by decide),r138 .rcx (by decide) (by decide),r136 .rcx (by decide),r133 .rcx (by decide),r130 .rcx (by decide),r127 .rcx (by decide),av],by rw [r147,r144 .rax (by decide),hi]⟩

end Lantern.Proofs.X86_64.ConsolidationUpdate
