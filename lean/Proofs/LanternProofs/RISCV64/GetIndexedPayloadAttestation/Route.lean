import LanternProofs.RISCV64.GetIndexedPayloadAttestation.WalkCopy
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.WalkGroups
import LanternProofs.PayloadIndexSchedule
import LanternProofs.RISCV64.GetIndexedPayloadAttestation.Safe

noncomputable section
namespace Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.GetIndexedPayloadAttestation
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.Proofs.GetIndexedPayloadAttestation

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.GetPtc (count width slotsPerEpoch)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {j : Nat}

variable {path : Tape}

def Exit (m : Lantern.Reference.Memory) (a : Args) (t : CPU) : EndAt → Prop
  | .sort => sufficient a ∧ available a ∧ Copied m a t.mem 18 ∧
      t.reg 10 = addr (a.out+168) ∧
      t.reg 11 = addr (a.out+16)
  | _ => Unchanged m a t.mem ∧ Result m a (t.reg 10).toNat t.mem

theorem route (ha : admitted e m a) (he : Entry m a) {last : EndAt} {path : Tape}
    (sched : Schedule a last path)
    (orig : s.mem = m)
    (h : Ready e a.preset 0 u s)
    (keep : Held e s)
    (g10 : s.reg 10 = addr (a.state))
    (g11 : s.reg 11 = addr (a.vote))
    (g12 : s.reg 12 = addr (a.config))
    (g13 : s.reg 13 = addr (a.out)) :
    ∃ v t, Ready e a.preset (returnAt last) v t ∧
      Segment e u s v t (eventsLog e a (path)) ∧
      Exit m a t last ∧
      Held e t := by
  obtain ⟨u1,s1,h1,p1,b1,k1,v1_10,v1_11,v1_12,v1_13⟩ := runRoom ha he orig h keep g10 g11 g12 g13
  cases sched with
  | small no =>
    rw [ite_eq_left no] at h1
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10⟩ := runShort ha h1 k1
    exact ⟨u2,s2,h2,p1.join (p2),by simp only [Exit];rw [b2,b1,orig,v2_10];exact ⟨fun _ _ => rfl,short (Nat.not_le_of_lt no)⟩,k2⟩
  | early en low =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_14,v2_15,v2_17⟩ := runFork ha he o1 h1 k1 v1_10 v1_11 v1_12 v1_13
    rw [ite_eq_left low] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10⟩ := runInvalid ha h2 k2
    exact ⟨u3,s3,h3,p1.join (p2.join (p3)),by simp only [Exit];rw [b3,b2,b1,orig,v3_10];exact ⟨fun _ _ => rfl,invalid he en (fun h => Nat.not_le_of_lt low h.1)⟩,k3⟩
  | stale en late out =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_14,v2_15,v2_17⟩ := runFork ha he o1 h1 k1 v1_10 v1_11 v1_12 v1_13
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_13,v3_14,v3_17⟩ := runWindow ha he h2 k2 v2_10 v2_11 v2_13 v2_14 v2_15 v2_17
    rw [ite_eq_left out] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10⟩ := runInvalid ha h3 k3
    exact ⟨u4,s4,h4,p1.join (p2.join (p3.join (p4))),by simp only [Exit];rw [b4,b3,b2,b1,orig,v4_10];exact ⟨fun _ _ => rfl,invalid he en (fun h => out h.2)⟩,k4⟩
  | sort en hit =>
    rw [ite_eq_right (Nat.not_lt_of_ge en)] at h1
    have o1 : s1.mem = m := by rw [b1,orig]
    obtain ⟨u2,s2,h2,p2,b2,k2,v2_10,v2_11,v2_13,v2_14,v2_15,v2_17⟩ := runFork ha he o1 h1 k1 v1_10 v1_11 v1_12 v1_13
    have late := hit.1
    rw [ite_eq_right (Nat.not_lt_of_ge late)] at h2
    obtain ⟨u3,s3,h3,p3,b3,k3,v3_10,v3_11,v3_13,v3_14,v3_17⟩ := runWindow ha he h2 k2 v2_10 v2_11 v2_13 v2_14 v2_15 v2_17
    rw [ite_eq_right (fun h => h hit.2)] at h3
    obtain ⟨u4,s4,h4,p4,b4,k4,v4_10,v4_11,v4_12,v4_13,v4_16⟩ := runSetup ha he hit h3 k3 v3_10 v3_11 v3_13 v3_14 v3_17
    have r4 : Progress m a s4.mem (pos a 0 0) := by
      rw [b4,b3,b2,b1,orig,show pos a 0 0 = 0 by simp [pos]]
      exact begin _ _
    obtain ⟨u5,s5,h5,p5,b5,k5,v5_10,v5_11,v5_12,v5_13,v5_16⟩ := walkGroups ha he en hit (j:=0) (n:=groups a.preset) (by omega) r4
      (by rw [ite_eq_left (sizes a).1];exact h4) k4 (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_10) v4_11 (by rw [show pos a 0 0 = 0 by simp [pos]];exact v4_12) v4_13 v4_16
    rw [posDone] at b5 v5_12
    obtain ⟨u6,s6,h6,p6,b6,k6,v6_11,v6_12,v6_13⟩ := runHeader ha he en hit h5 k5 v5_11 v5_12 v5_13
    obtain ⟨u7,s7,h7,p7,b7,k7,v7_10,v7_11,v7_12,v7_13,v7_16⟩ := runLength ha he en hit h6 k6 v6_11 v6_12 v6_13
    have r7 := b5.headers he en hit b6 b7
    obtain ⟨u8,s8,h8,p8,b8,k8,v8_10,v8_11,v8_12,v8_13,v8_16⟩ := walkCopy ha he en hit (idx:=0) (n:=6) rfl r7
      (by rw [ite_eq_left (by decide : 0 < 6)];exact h7) k7 v7_10 v7_11 v7_12 v7_13 v7_16
    obtain ⟨u9,s9,h9,p9,b9,k9,v9_10,v9_11⟩ := runTail ha h8 k8 v8_10 v8_13
    rw [successful,appLog,appLog,appLog,appLog]
    exact ⟨u9,s9,h9,p1.join (p2.join (p3.join (p4.join (p5.join (p6.join (p7.join (p8.join (p9)))))))),⟨en,hit,by rw [b9];exact b8,v9_10,v9_11⟩,k9⟩

end Lantern.Proofs.RISCV64.GetIndexedPayloadAttestation
