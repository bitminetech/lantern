import LanternProofs.X86_64.ComputeDomain.Opening

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

def moves (e : Env) := setup e ++ [entry e 13 i13,entry e 16 i16,entry e 19 i19,entry e 22 i22]
structure Before (e : Env) (a : Args) (s : Cpu) : Prop where
  ready : Ready e a s 27
  path : Segment e e.cpu s (moves e) (savedAcc e)
  saved : Saved e a s.mem.read
  mem : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q
  version : s.regs.get .rdi = addr a.version
  genesis : s.regs.get .rsi = addr a.genesis
  work : s.regs.get .rdx = addr a.work
  out : s.regs.get .rcx = addr (dst e)
  other : ∀ g, g = .r8 ∨ g = .r9 → s.regs.get g = e.cpu.regs.get g

theorem prepare (ha : admitted e m a) : ∃ s, Before e a s := by
  obtain ⟨s13,h13,w,save,mem,keep⟩ := opening ha
  generalize st13 : step i13 s13 = s16
  obtain ⟨pc13,l13,fp13,df13,m13,x13,regs13⟩ := exec13 h13.live st13.symm
  have h16 : Ready e a s16 16 := h13.move pc13 l13 fp13 df13 m13 .rdi
    (by simp [sysvCalleeSaved]) regs13 ((regs13 _ (by decide)).trans h13.slot)
  have w13 := single ha h13 i13 rfl (by decide) (by decide) st13.symm (xs := []) rfl
  generalize st16 : step i16 s16 = s19
  obtain ⟨pc16,l16,fp16,df16,m16,x16,regs16⟩ := exec16 h16.live st16.symm
  have h19 : Ready e a s19 19 := h16.move pc16 l16 fp16 df16 m16 .rsi
    (by simp [sysvCalleeSaved]) regs16 ((regs16 _ (by decide)).trans h16.slot)
  have w16 := single ha h16 i16 rfl (by decide) (by decide) st16.symm (xs := []) rfl
  generalize st19 : step i19 s19 = s22
  obtain ⟨pc19,l19,fp19,df19,m19,x19,regs19⟩ := exec19 h19.live st19.symm
  have h22 : Ready e a s22 22 := h19.move pc19 l19 fp19 df19 m19 .rdx
    (by simp [sysvCalleeSaved]) regs19 ((regs19 _ (by decide)).trans h19.slot)
  have w19 := single ha h19 i19 rfl (by decide) (by decide) st19.symm (xs := []) rfl
  generalize st22 : step i22 s22 = s27
  obtain ⟨pc22,l22,fp22,df22,m22,x22,regs22⟩ := exec22 h22.live st22.symm
  have h27 : Ready e a s27 27 := h22.move pc22 l22 fp22 df22 m22 .rcx
    (by simp [sysvCalleeSaved]) regs22 ((regs22 _ (by decide)).trans h22.slot)
  have w22 := single ha h22 i22 rfl (by decide) (by decide) st22.symm (xs := []) rfl

  refine ⟨s27,h27,(((w.join w13).join w16).join w19).join w22,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [m22,m19,m16,m13];exact save
  · rw [m22,m19,m16,m13];exact mem
  · rw [regs22 _ (by decide),regs19 _ (by decide),regs16 _ (by decide),x13,keep _ (by decide)]
    exact ha.2.1.argValues 1 (by simp [argsList])
  · rw [regs22 _ (by decide),regs19 _ (by decide),x16,regs13 _ (by decide),keep _ (by decide)]
    exact ha.2.1.argValues 2 (by simp [argsList])
  · rw [regs22 _ (by decide),x19,regs16 _ (by decide),regs13 _ (by decide),keep _ (by decide)]
    exact ha.2.1.argValues 3 (by simp [argsList])

  · rw [x22,h22.slot]
    exact (BitVec.ofNat_add (low e+8) 16).symm
  · intro g hg
    rcases hg with rfl|rfl <;> rw [regs22 _ (by decide),regs19 _ (by decide),regs16 _ (by decide),
      regs13 _ (by decide),keep _ (by decide)]

end Lantern.X86_64.ComputeDomain
