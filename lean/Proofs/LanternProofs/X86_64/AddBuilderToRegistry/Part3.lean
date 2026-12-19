import LanternProofs.AddBuilderToRegistry
import LanternProofs.X86_64.AddBuilderToRegistry.Basic

namespace Lantern.Proofs.X86_64.AddBuilderToRegistry

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.AddBuilderToRegistry
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.AddBuilderToRegistry
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)
def log3 (e : Env) (_a : Args) := [
    entry e 156 i156,
    entry e 160 i160,
    entry e 164 i164,
    entry e 169 i169,
    entry e 173 i173,
    entry e 178 i178,
    entry e 182 i182,
    entry e 187 i187]
def data3 (_e : Env) (m : Lantern.Reference.Memory) (a : Args) : List DataAccess := [
    rd (a.recipient+0) 1,
    wr (target m a+49) 1,
    rd (a.recipient+1) 1,
    wr (target m a+50) 1,
    rd (a.recipient+2) 1,
    wr (target m a+51) 1,
    rd (a.recipient+3) 1,
    wr (target m a+52) 1]

theorem run3 (ha : admitted e m a) (he : Entry m a)
    (h : Ready e a s 156) (bank : Bank m a 8 s.mem.read)
    (grcx : s.regs.get .rcx = addr (a.recipient))
    (gr8 : s.regs.get .r8 = addr (a.amount))
    (gr9 : s.regs.get .r9 = addr (a.slot))
    (grax : s.regs.get .rax = addr (target m a)) :
    ∃ t, Ready e a t 191 ∧
      Segment e s t (log3 e a) (data3 e m a) ∧
      Bank m a 12 t.mem.read ∧
      t.regs.get .rcx = addr (a.recipient) ∧
      t.regs.get .r8 = addr (a.amount) ∧
      t.regs.get .r9 = addr (a.slot) ∧
      t.regs.get .rax = addr (target m a) := by
  let s156 := s
  have h156 : Ready e a s156 156 := h
  have b156 : Bank m a 8 s156.mem.read := bank
  have fit156 : Fits (a.recipient+0) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span156 (q : Reference.Address) (hq : Within (a.recipient+0) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st156 : step i156 s156 = s160
  obtain ⟨pc156,l156,df156,m156,d156,r156⟩ := exec156 h156.live st156.symm
  have loc156 : s156.regs.get .rcx = addr (a.recipient+0) := by rw [grcx];rfl
  rw [loc156] at d156
  have p156 := single ha h156 i156 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st156.symm
    (xs:=[rd (a.recipient+0) 1]) (by simp [accessOf,dataAccesses,operandAccess,i156,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc156)
  have h160 : Ready e a s160 160 := h156.move pc156 l156 df156 m156 .r10 (by simp [sysvCalleeSaved])
    r156 (by rw [r156 _ (by decide)];exact h156.slot)
  have x156 : s160.regs.get .r10 = addr (u8At m (a.recipient+0)) := by exact d156.trans ((byte64 _ _).trans (congrArg addr (b156.input he fit156 span156)))
  have b160 : Bank m a 8 s160.mem.read := by rw [m156]; exact b156
  generalize st160 : step i160 s160 = s164
  obtain ⟨pc160,l160,df160,m160,r160⟩ := exec160 h160.live st160.symm
  have loc160 : s160.regs.get .rax + 49 = addr (target m a+49) := by rw [r156 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 49).symm
  rw [loc160] at m160
  have p160 := single ha h160 i160 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st160.symm
    (xs:=[wr (target m a+49) 1]) (by simp [accessOf,dataAccesses,operandAccess,i160,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc160)
  obtain ⟨fr160,wr160⟩ := publishByte (t:=s164) h160.frame (fit he b160.ready (off:=49) (n:=1) (by decide))
    (output he b160.ready (by decide)) (n:=u8At m (a.recipient+0)) (byteBound _ _) (by rw [m160,x156])
  have h164 : Ready e a s164 164 := h160.store pc160 l160 df160 r160 fr160 rfl
  have b164 := record b160 he (by decide) wr160
  have fit164 : Fits (a.recipient+1) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span164 (q : Reference.Address) (hq : Within (a.recipient+1) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st164 : step i164 s164 = s169
  obtain ⟨pc164,l164,df164,m164,d164,r164⟩ := exec164 h164.live st164.symm
  have loc164 : s164.regs.get .rcx + 1 = addr (a.recipient+1) := by rw [r160,r156 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 1).symm
  rw [loc164] at d164
  have p164 := single ha h164 i164 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st164.symm
    (xs:=[rd (a.recipient+1) 1]) (by simp [accessOf,dataAccesses,operandAccess,i164,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc164)
  have h169 : Ready e a s169 169 := h164.move pc164 l164 df164 m164 .r10 (by simp [sysvCalleeSaved])
    r164 (by rw [r164 _ (by decide)];exact h164.slot)
  have x164 : s169.regs.get .r10 = addr (u8At m (a.recipient+1)) := by exact d164.trans ((byte64 _ _).trans (congrArg addr (b164.input he fit164 span164)))
  have b169 : Bank m a 9 s169.mem.read := by rw [m164]; exact b164
  generalize st169 : step i169 s169 = s173
  obtain ⟨pc169,l169,df169,m169,r169⟩ := exec169 h169.live st169.symm
  have loc169 : s169.regs.get .rax + 50 = addr (target m a+50) := by rw [r164 .rax (by decide),r160,r156 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 50).symm
  rw [loc169] at m169
  have p169 := single ha h169 i169 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st169.symm
    (xs:=[wr (target m a+50) 1]) (by simp [accessOf,dataAccesses,operandAccess,i169,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc169)
  obtain ⟨fr169,wr169⟩ := publishByte (t:=s173) h169.frame (fit he b169.ready (off:=50) (n:=1) (by decide))
    (output he b169.ready (by decide)) (n:=u8At m (a.recipient+1)) (byteBound _ _) (by rw [m169,x164])
  have h173 : Ready e a s173 173 := h169.store pc169 l169 df169 r169 fr169 rfl
  have b173 := record b169 he (by decide) wr169
  have fit173 : Fits (a.recipient+2) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span173 (q : Reference.Address) (hq : Within (a.recipient+2) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st173 : step i173 s173 = s178
  obtain ⟨pc173,l173,df173,m173,d173,r173⟩ := exec173 h173.live st173.symm
  have loc173 : s173.regs.get .rcx + 2 = addr (a.recipient+2) := by rw [r169,r164 .rcx (by decide),r160,r156 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 2).symm
  rw [loc173] at d173
  have p173 := single ha h173 i173 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st173.symm
    (xs:=[rd (a.recipient+2) 1]) (by simp [accessOf,dataAccesses,operandAccess,i173,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc173)
  have h178 : Ready e a s178 178 := h173.move pc173 l173 df173 m173 .r10 (by simp [sysvCalleeSaved])
    r173 (by rw [r173 _ (by decide)];exact h173.slot)
  have x173 : s178.regs.get .r10 = addr (u8At m (a.recipient+2)) := by exact d173.trans ((byte64 _ _).trans (congrArg addr (b173.input he fit173 span173)))
  have b178 : Bank m a 10 s178.mem.read := by rw [m173]; exact b173
  generalize st178 : step i178 s178 = s182
  obtain ⟨pc178,l178,df178,m178,r178⟩ := exec178 h178.live st178.symm
  have loc178 : s178.regs.get .rax + 51 = addr (target m a+51) := by rw [r173 .rax (by decide),r169,r164 .rax (by decide),r160,r156 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 51).symm
  rw [loc178] at m178
  have p178 := single ha h178 i178 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st178.symm
    (xs:=[wr (target m a+51) 1]) (by simp [accessOf,dataAccesses,operandAccess,i178,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc178)
  obtain ⟨fr178,wr178⟩ := publishByte (t:=s182) h178.frame (fit he b178.ready (off:=51) (n:=1) (by decide))
    (output he b178.ready (by decide)) (n:=u8At m (a.recipient+2)) (byteBound _ _) (by rw [m178,x173])
  have h182 : Ready e a s182 182 := h178.store pc178 l178 df178 r178 fr178 rfl
  have b182 := record b178 he (by decide) wr178
  have fit182 : Fits (a.recipient+3) 1 := by
    have := he.recipientFit
    unfold Fits at *
    omega
  have span182 (q : Reference.Address) (hq : Within (a.recipient+3) 1 q) : Input a q := by
    right; right; left; unfold Within at *;omega
  generalize st182 : step i182 s182 = s187
  obtain ⟨pc182,l182,df182,m182,d182,r182⟩ := exec182 h182.live st182.symm
  have loc182 : s182.regs.get .rcx + 3 = addr (a.recipient+3) := by rw [r178,r173 .rcx (by decide),r169,r164 .rcx (by decide),r160,r156 .rcx (by decide),grcx];exact (BitVec.ofNat_add (a.recipient) 3).symm
  rw [loc182] at d182
  have p182 := single ha h182 i182 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st182.symm
    (xs:=[rd (a.recipient+3) 1]) (by simp [accessOf,dataAccesses,operandAccess,i182,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc182)
  have h187 : Ready e a s187 187 := h182.move pc182 l182 df182 m182 .r10 (by simp [sysvCalleeSaved])
    r182 (by rw [r182 _ (by decide)];exact h182.slot)
  have x182 : s187.regs.get .r10 = addr (u8At m (a.recipient+3)) := by exact d182.trans ((byte64 _ _).trans (congrArg addr (b182.input he fit182 span182)))
  have b187 : Bank m a 11 s187.mem.read := by rw [m182]; exact b182
  generalize st187 : step i187 s187 = s191
  obtain ⟨pc187,l187,df187,m187,r187⟩ := exec187 h187.live st187.symm
  have loc187 : s187.regs.get .rax + 52 = addr (target m a+52) := by rw [r182 .rax (by decide),r178,r173 .rax (by decide),r169,r164 .rax (by decide),r160,r156 .rax (by decide),grax];exact (BitVec.ofNat_add (target m a) 52).symm
  rw [loc187] at m187
  have p187 := single ha h187 i187 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st187.symm
    (xs:=[wr (target m a+52) 1]) (by simp [accessOf,dataAccesses,operandAccess,i187,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc187)
  obtain ⟨fr187,wr187⟩ := publishByte (t:=s191) h187.frame (fit he b187.ready (off:=52) (n:=1) (by decide))
    (output he b187.ready (by decide)) (n:=u8At m (a.recipient+3)) (byteBound _ _) (by rw [m187,x182])
  have h191 : Ready e a s191 191 := h187.store pc187 l187 df187 r187 fr187 rfl
  have b191 := record b187 he (by decide) wr187
  exact ⟨_,
    h191,
    (((((((p156.join p160).join p164).join p169).join p173).join p178).join p182).join p187),
    b191,
    (by rw [r187, r182 .rcx (by decide), r178, r173 .rcx (by decide), r169, r164 .rcx (by decide), r160, r156 .rcx (by decide), grcx]),
    (by rw [r187, r182 .r8 (by decide), r178, r173 .r8 (by decide), r169, r164 .r8 (by decide), r160, r156 .r8 (by decide), gr8]),
    (by rw [r187, r182 .r9 (by decide), r178, r173 .r9 (by decide), r169, r164 .r9 (by decide), r160, r156 .r9 (by decide), gr9]),
    (by rw [r187, r182 .rax (by decide), r178, r173 .rax (by decide), r169, r164 .rax (by decide), r160, r156 .rax (by decide), grax])⟩

end Lantern.Proofs.X86_64.AddBuilderToRegistry
