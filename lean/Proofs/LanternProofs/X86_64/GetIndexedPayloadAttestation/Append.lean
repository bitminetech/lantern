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
def appendLog (e : Env) (_a : Args) (_j : Nat) (_k : Nat) : Log := [
    entry e 129 i129,
    entry e 132 i132,
    entry e 135 i135]

def appendData (_e : Env) (a : Args) (j : Nat) (k : Nat) : List DataAccess := [
    rd (seat a (pos a j k)) 8,
    wr (cell a (selected a (pos a j k)).length) 8]


theorem runAppend (ha : admitted e m a) (he : Entry m a)
    (read : Unchanged m a s.mem.read)
    (en : sufficient a)
    (hit : available a)
    (hj : j < groups a.preset)
    (hk : k < bits a.preset)
    (yes : chosen a (pos a j k) = true)
    (h : Ready e a s 129)
    (grdi : s.regs.get .rdi = addr (seat a (pos a j k)))
    (grsi : s.regs.get .rsi = addr (maskAddr a j))
    (grdx : s.regs.get .rdx = addr (cell a (selected a (pos a j k)).length))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (groups a.preset - j))
    (gr8 : s.regs.get .r8 = addr (mask a j k))
    (gr9 : s.regs.get .r9 = addr (bits a.preset - k)) :
    ∃ t, Ready e a t 139 ∧
      Segment e s t (appendLog e a j k) (appendData e a j k) ∧
      Wrote s.mem.read t.mem.read (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) ∧
      t.regs.get .rdi = addr (seat a (pos a j k)) ∧
      t.regs.get .rsi = addr (maskAddr a j) ∧
      t.regs.get .rdx = addr (cell a ((selected a (pos a j k)).length+1)) ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .r10 = addr (groups a.preset - j) ∧
      t.regs.get .r8 = addr (mask a j k) ∧
      t.regs.get .r9 = addr (bits a.preset - k) := by
  let s129 := s
  have h129 : Ready e a s129 129 := h
  have b129 : s129.mem.read = s.mem.read := rfl
  generalize st129 : step i129 s129 = s132
  obtain ⟨pc129,l129,df129,m129,d129,r129⟩ := exec129 h129.live st129.symm
  have loc129 : s129.regs.get .rdi = addr (seat a (pos a j k)) := by rw [grdi]
  erw [loc129] at d129
  have p129 := single ha h129 i129 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st129.symm
    (xs:=[rd (seat a (pos a j k)) 8]) (by simp [accessOf,dataAccesses,operandAccess,i129,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc129)
  have h132 : Ready e a s132 132 := h129.move pc129 l129 df129 m129 .r11 (by simp [sysvCalleeSaved])
    r129 (by rw [r129 _ (by decide)];exact h129.slot)
  have x129 : s132.regs.get .r11 = addr ((a.members (pos a j k)).toNat) := by exact d129.trans (readWord (s:=s129) (seatSpan he hit (posLt hj hk)).fit (show u64At s129.mem.read (seat a (pos a j k)) = (a.members (pos a j k)).toNat from by rw [b129];exact read.readSeat he hit (posLt hj hk)))
  have b132 : s132.mem.read = s.mem.read := by rw [m129]
  generalize st132 : step i132 s132 = s135
  obtain ⟨pc132,l132,df132,m132,r132⟩ := exec132 h132.live st132.symm
  have loc132 : s132.regs.get .rdx = addr (cell a (selected a (pos a j k)).length) := by rw [r129 .rdx (by decide),grdx]
  erw [loc132] at m132
  have p132 := single ha h132 i132 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st132.symm
    (xs:=[wr (cell a (selected a (pos a j k)).length) 8]) (by simp [accessOf,dataAccesses,operandAccess,i132,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc132)
  obtain ⟨fr132,data132,same132⟩ := publish (t:=s135) h132.frame (cellSpan he en hit (posLt hj hk) yes).fit
    (cellSpan he en hit (posLt hj hk) yes).wr (n:=(a.members (pos a j k)).toNat) (a.members (pos a j k)).toNat_lt (by rw [m132,x129])
  have wr132 : Wrote s132.mem.read s135.mem.read (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) := ⟨data132.2,same132⟩
  have h135 : Ready e a s135 135 := h132.store pc132 l132 df132 r132 fr132 rfl
  rw [b132] at wr132
  have b135 := wr132
  generalize st135 : step i135 s135 = s139
  obtain ⟨pc135,l135,df135,m135,d135,r135⟩ := exec135 h135.live st135.symm
  have p135 := single ha h135 i135 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st135.symm (xs:=[]) rfl
  have h139 : Ready e a s139 139 := h135.move pc135 l135 df135 m135 .rdx (by simp [sysvCalleeSaved])
    r135 (by rw [r135 _ (by decide)];exact h135.slot)
  have x135 : s139.regs.get .rdx = addr (cell a ((selected a (pos a j k)).length+1)) := by rw [d135,r132,r129 .rdx (by decide),grdx];exact plusAddr _ 8 _ (by unfold cell;omega)
  have b139 : Wrote s.mem.read s139.mem.read (cell a (selected a (pos a j k)).length) 8 ((a.members (pos a j k)).toNat) := by rw [m135];exact b135
  exact ⟨_,
    h139,
    ((p129.join p132).join p135),
    b139,
    (by rw [r135 .rdi (by decide), r132, r129 .rdi (by decide), grdi]),
    (by rw [r135 .rsi (by decide), r132, r129 .rsi (by decide), grsi]),
    x135,
    (by rw [r135 .rcx (by decide), r132, r129 .rcx (by decide), grcx]),
    (by rw [r135 .r10 (by decide), r132, r129 .r10 (by decide), gr10]),
    (by rw [r135 .r8 (by decide), r132, r129 .r8 (by decide), gr8]),
    (by rw [r135 .r9 (by decide), r132, r129 .r9 (by decide), gr9])⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
