import LanternProofs.X86_64.GetIndexedPayloadAttestation.WalkCopy
import LanternProofs.X86_64.GetIndexedPayloadAttestation.WalkGroups
import LanternProofs.PayloadIndexSchedule
import LanternProofs.X86_64.GetIndexedPayloadAttestation.Safe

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def Exit (m : Lantern.Reference.Memory) (a : Args) (t : Cpu) : EndAt → Prop
  | .sort => sufficient a ∧ available a ∧ Copied m a t.mem.read 18 ∧
      t.regs.get .rdi = addr (a.out+168) ∧
      t.regs.get .rsi = addr (a.out+16)
  | _ => Unchanged m a t.mem.read ∧ Result m a (t.regs.get .rax).toNat t.mem.read

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path)
    (orig : s.mem.read = m)
    (h : Ready e a s 0)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grsi : s.regs.get .rsi = addr (a.vote))
    (grdx : s.regs.get .rdx = addr (a.config))
    (grcx : s.regs.get .rcx = addr (a.out)) :
    ∃ t, Ready e a t (returnAt last) ∧
      Segment e s t (eventsLog e a (path)) (eventsData e a (path)) ∧
      Exit m a t last := by
  obtain ⟨s1,h1,p1,b1,v1_rdi,v1_rsi,v1_rdx,v1_rcx⟩ := runRoom ha he orig h grdi grsi grdx grcx
  cases sched with
  | small no =>
    rw [ite_eq_left no] at h1
    obtain ⟨s2,h2,p2,b2,v2_rax⟩ := runShort ha h1
    exact ⟨s2,h2,p1.join (p2),by simp only [Exit];rw [b2,b1,orig,v2_rax];exact ⟨fun _ _ => rfl,short (Nat.not_le_of_lt no)⟩⟩
  | early en low =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r8,v2_r9,v2_rax⟩ := runFork ha he o1 h1 v1_rdi v1_rsi v1_rdx v1_rcx
    rw [ite_eq_left low] at h2
    obtain ⟨s3,h3,p3,b3,v3_rax⟩ := runInvalid ha h2
    exact ⟨s3,h3,p1.join (p2.join (p3)),by simp only [Exit];rw [b3,b2,b1,orig,v3_rax];exact ⟨fun _ _ => rfl,invalid he en (fun h => Nat.not_le_of_lt low h.1)⟩⟩
  | stale en late out =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r8,v2_r9,v2_rax⟩ := runFork ha he o1 h1 v1_rdi v1_rsi v1_rdx v1_rcx
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rcx,v3_r8,v3_rax⟩ := runWindow ha he h2 v2_rdi v2_rsi v2_rcx v2_r8 v2_r9 v2_rax
    rw [ite_eq_left out] at h3
    obtain ⟨s4,h4,p4,b4,v4_rax⟩ := runInvalid ha h3
    exact ⟨s4,h4,p1.join (p2.join (p3.join (p4))),by simp only [Exit];rw [b4,b3,b2,b1,orig,v4_rax];exact ⟨fun _ _ => rfl,invalid he en (fun h => out h.2)⟩⟩
  | sort en hit =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem.read = m := by rw [b1,orig]
    obtain ⟨s2,h2,p2,b2,v2_rdi,v2_rsi,v2_rcx,v2_r8,v2_r9,v2_rax⟩ := runFork ha he o1 h1 v1_rdi v1_rsi v1_rdx v1_rcx
    have late := hit.1
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨s3,h3,p3,b3,v3_rdi,v3_rsi,v3_rcx,v3_r8,v3_rax⟩ := runWindow ha he h2 v2_rdi v2_rsi v2_rcx v2_r8 v2_r9 v2_rax
    rw [ite_eq_right (fun h => h hit.2)] at h3
    obtain ⟨s4,h4,p4,b4,v4_rdi,v4_rsi,v4_rdx,v4_rcx,v4_r10⟩ := runSetup ha he hit h3 v3_rdi v3_rsi v3_rcx v3_r8 v3_rax
    have r4 : Progress m a s4.mem.read (pos a 0 0) := by
      rw [b4,b3,b2,b1,orig,show pos a 0 0 = 0 by simp [pos]]
      exact begin _ _
    obtain ⟨s5,h5,p5,b5,v5_rdi,v5_rsi,v5_rdx,v5_rcx,v5_r10⟩ := walkGroups ha he en hit (j:=0) (n:=groups a.preset) (by omega) r4
      (by rw [ite_eq_left (sizes a).1];exact h4) (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_rdi) v4_rsi (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_rdx) v4_rcx v4_r10
    rw [posDone] at b5 v5_rdx
    obtain ⟨s6,h6,p6,b6,v6_rsi,v6_rdx,v6_rcx⟩ := runHeader ha he en hit h5 v5_rsi v5_rdx v5_rcx
    obtain ⟨s7,h7,p7,b7,v7_rdi,v7_rsi,v7_rdx,v7_rcx,v7_r10⟩ := runLength ha he en hit h6 v6_rsi v6_rdx v6_rcx
    have r7 := b5.headers he en hit b6 b7
    obtain ⟨s8,h8,p8,b8,v8_rdi,v8_rsi,v8_rdx,v8_rcx,v8_r10⟩ := walkCopy ha he en hit (idx:=0) (n:=6) rfl r7
      (by rw [ite_eq_left (by decide : 0 < 6)];exact h7) v7_rdi v7_rsi v7_rdx v7_rcx v7_r10
    obtain ⟨s9,h9,p9,b9,v9_rdi,v9_rsi⟩ := runTail ha h8 v8_rdi v8_rcx
    rw [successful,appLog,appData,appLog,appData,appLog,appData,appLog,appData]
    exact ⟨s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),⟨en,hit,by rw [b9];exact b8,v9_rdi,v9_rsi⟩⟩

end Lantern.Proofs.X86_64.GetIndexedPayloadAttestation
