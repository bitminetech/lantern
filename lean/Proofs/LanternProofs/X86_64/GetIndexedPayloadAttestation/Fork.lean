import LanternProofs.PayloadIndexArithmetic
import LanternProofs.X86_64.GetIndexedPayloadAttestation.CpuLemmas

namespace Lantern.Proofs.X86_64.GetIndexedPayloadAttestation

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.GetIndexedPayloadAttestation
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}
def forkLog (e : Env) (a : Args) : Log := [
    entry e 16 (i16 a.preset),
    entry e 20 i20,
    entry e 24 i24,
    entry e 28 i28,
    entry e 31 (i31 a.preset),
    entry e 35 (i35 a.preset),
    entry e 39 i39,
    entry e 42 i42]

def forkData (_e : Env) (a : Args) : List DataAccess := [
    rd (body a+32) 8,
    rd (a.state+48) 8,
    rd (a.config+112) 8]


theorem runFork (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 16)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.vote))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (if epoch a < a.forkEpoch then 259 else 48) ∧
      Segment e s t (forkLog e a) (forkData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rdi = addr (a.state) ∧
      t.regs.get .rsi = addr (a.vote) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r8 = addr (a.requested) ∧
      t.regs.get .r9 = addr (nowEpoch a) ∧
      t.regs.get .rax = addr (epoch a) := by
  let s16 := s
  have h16 : Ready e a s16 16 := h
  have b16 : s16.mem.read = s.mem.read := rfl
  generalize st16 : step (i16 a.preset) s16 = s20
  obtain ⟨pc16,l16,df16,m16,d16,r16⟩ := exec16 a.preset h16.live st16.symm
  have loc16 : s16.regs.get .rsi + (if a.preset = .mainnet then 96 else 40) = addr (body a+32) := by rw [grsi];exact requestedAddr a
  erw [loc16] at d16
  have p16 := single ha h16 (i16 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st16.symm
    (xs:=[rd (body a+32) 8]) (by generalize a.preset = pr at loc16 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i16,Ea.addr,Ea.offset,rd,wr,Size.bytes,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc16 ⊢ <;> exact loc16)
  have h20 : Ready e a s20 20 := h16.move pc16 l16 df16 m16 .r8 (by simp [sysvCalleeSaved])
    r16 (by rw [r16 _ (by decide)];exact h16.slot)
  have x16 : s20.regs.get .r8 = addr (a.requested) := by exact d16.trans (readWord (s:=s16) (payloadSpan he (i:=4) (by decide)).fit (show u64At s16.mem.read (body a+32) = a.requested from by rw [b16,orig];exact he.requested))
  have b20 : s20.mem.read = s.mem.read := by rw [m16]
  generalize st20 : step i20 s20 = s24
  obtain ⟨pc20,l20,df20,m20,d20,r20⟩ := exec20 h20.live st20.symm
  have loc20 : s20.regs.get .rdi + 48 = addr (a.state+48) := by rw [r16 .rdi (by decide),grdi];apply plusAddr (y:=48);omega
  erw [loc20] at d20
  have p20 := single ha h20 i20 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st20.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i20,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc20)
  have h24 : Ready e a s24 24 := h20.move pc20 l20 df20 m20 .r9 (by simp [sysvCalleeSaved])
    r20 (by rw [r20 _ (by decide)];exact h20.slot)
  have x20 : s24.regs.get .r9 = addr (a.current) := by exact d20.trans (readWord (s:=s20) (currentSpan he).fit (show u64At s20.mem.read (a.state+48) = a.current from by rw [b20,orig];exact he.current))
  have b24 : s24.mem.read = s.mem.read := by rw [m20];exact b20
  generalize st24 : step i24 s24 = s28
  obtain ⟨pc24,l24,df24,m24,d24,r24⟩ := exec24 h24.live st24.symm
  have loc24 : s24.regs.get .rdx + 112 = addr (a.config+112) := by rw [r20 .rdx (by decide),r16 .rdx (by decide),grdx];apply plusAddr (y:=112);omega
  erw [loc24] at d24
  have p24 := single ha h24 i24 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st24.symm
    (xs:=[rd (a.config+112) 8]) (by simp [accessOf,dataAccesses,operandAccess,i24,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc24)
  have h28 : Ready e a s28 28 := h24.move pc24 l24 df24 m24 .r10 (by simp [sysvCalleeSaved])
    r24 (by rw [r24 _ (by decide)];exact h24.slot)
  have x24 : s28.regs.get .r10 = addr (a.forkEpoch) := by exact d24.trans (readWord (s:=s24) (forkSpan he).fit (show u64At s24.mem.read (a.config+112) = a.forkEpoch from by rw [b24,orig];exact he.forkEpoch))
  have b28 : s28.mem.read = s.mem.read := by rw [m24];exact b24
  generalize st28 : step i28 s28 = s31
  obtain ⟨pc28,l28,df28,m28,d28,r28⟩ := exec28 h28.live st28.symm
  have p28 := single ha h28 i28 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st28.symm (xs:=[]) rfl
  have h31 : Ready e a s31 31 := h28.move pc28 l28 df28 m28 .rax (by simp [sysvCalleeSaved])
    r28 (by rw [r28 _ (by decide)];exact h28.slot)
  have x28 : s31.regs.get .rax = addr (a.requested) := by rw [d28,r24 .r8 (by decide),r20 .r8 (by decide),x16]
  have b31 : s31.mem.read = s.mem.read := by rw [m28];exact b28
  generalize st31 : step (i31 a.preset) s31 = s35
  obtain ⟨pc31,l31,df31,m31,d31,r31⟩ := exec31 a.preset h31.live st31.symm
  have p31 := single ha h31 (i31 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st31.symm (xs:=[]) rfl
  have h35 : Ready e a s35 35 := h31.move pc31 l31 df31 m31 .rax (by simp [sysvCalleeSaved])
    r31 (by rw [r31 _ (by decide)];exact h31.slot)
  have x31 : s35.regs.get .rax = addr (epoch a) := by rw [d31,x28];exact Lantern.Reference.GetPtc.quotient a.preset (requestedLt he)
  have b35 : s35.mem.read = s.mem.read := by rw [m31];exact b31
  generalize st35 : step (i35 a.preset) s35 = s39
  obtain ⟨pc35,l35,df35,m35,d35,r35⟩ := exec35 a.preset h35.live st35.symm
  have p35 := single ha h35 (i35 a.preset) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st35.symm (xs:=[]) rfl
  have h39 : Ready e a s39 39 := h35.move pc35 l35 df35 m35 .r9 (by simp [sysvCalleeSaved])
    r35 (by rw [r35 _ (by decide)];exact h35.slot)
  have x35 : s39.regs.get .r9 = addr (nowEpoch a) := by rw [d35,r31 .r9 (by decide),r28 .r9 (by decide),r24 .r9 (by decide),x20];exact Lantern.Reference.GetPtc.quotient a.preset (currentLt he)
  have b39 : s39.mem.read = s.mem.read := by rw [m35];exact b35
  generalize st39 : step i39 s39 = s42
  obtain ⟨pc39,l39,df39,m39,cf39,zf39,r39⟩ := exec39 h39.live st39.symm
  have p39 := single ha h39 i39 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st39.symm (xs:=[]) rfl
  have h42 : Ready e a s42 42 := h39.store pc39 l39 df39 r39 (by unfold Frame;rw [m39];exact h39.frame) rfl
  have b42 : s42.mem.read = s.mem.read := by rw [m39];exact b39
  obtain ⟨s48,h48,p42,m42,r42⟩ := branch42 ha h42 (epoch a < a.forkEpoch) (by
      simp only [Cc.eval,cf39,decide_eq_true_eq];erw [r35 .rax (by decide),x31,r35 .r10 (by decide),r31 .r10 (by decide),r28 .r10 (by decide),x24,addrVal (epochLt he),addrVal (forkLt he)])
  have b48 : s48.mem.read = s.mem.read := by rw [m42];exact b42
  exact ⟨_,
    h48,
    (((((((p16.join p20).join p24).join p28).join p31).join p35).join p39).join p42),
    b48,
    (by rw [r42, r39, r35 .rdi (by decide), r31 .rdi (by decide), r28 .rdi (by decide), r24 .rdi (by decide), r20 .rdi (by decide), r16 .rdi (by decide), grdi]),
    (by rw [r42, r39, r35 .rsi (by decide), r31 .rsi (by decide), r28 .rsi (by decide), r24 .rsi (by decide), r20 .rsi (by decide), r16 .rsi (by decide), grsi]),
    (by rw [r42, r39, r35 .rcx (by decide), r31 .rcx (by decide), r28 .rcx (by decide), r24 .rcx (by decide), r20 .rcx (by decide), r16 .rcx (by decide), grcx]),
    (by rw [r42, r39, r35 .r8 (by decide), r31 .r8 (by decide), r28 .r8 (by decide), r24 .r8 (by decide), r20 .r8 (by decide), x16]),
    (by rw [r42, r39, x35]),
    (by rw [r42, r39, r35 .rax (by decide), x31])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
