import LanternProofs.RISCV64.StorePrune.WordOps

noncomputable section
namespace Lantern.Proofs.RISCV64.StorePrune

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.StorePrune
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)


open Lantern.RISCV64.lantern_get_seed (isRetInst)
open Lantern.Reference.GetCommitteeCountPerSlot (Before Stored sameRead)
variable {e : Setup} {m : Lantern.Reference.Memory} {a : Args} {s t : Final} {p i j k n : Nat}
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false


def Remaining (e : Setup) (m : Lantern.Reference.Memory) (a : Args) (f i j k n : Nat) (s : Final) :=
  if n = 0 then Fixed e m a f i j s else Cursor e m a f i j k n s

theorem runWord {f : Nat} {b : Lantern.Reference.Memory}
    (ha : Admitted e m a) (he : Entry m a) (ok : required a ≤ a.room)
    (hi : i < a.blocks) (lt : j < i) (size : k+(n+1) = stride a.preset/8)
    (start : Cursor e m a f i j k (n+1) s) (inv : Lantern.Reference.StorePrune.Prefix b (bytes s) a i j (8 * k)) :
    ∃ t, Remaining e m a f i j (k+1) n t ∧ Piece e a s t ([rwEvent e 290 false (row a i+8 * k) 8, rwEvent e 294 true (row a j+8 * k) 8, quiet e 298, quiet e 300, quiet e 302, quiet e 304]) 6 ∧
      Lantern.Reference.StorePrune.Prefix b (bytes t) a i j (8 * (k+1)) := by
  have sz := wordsFit a
  have lim : 8 * k + 8 ≤ stride a.preset := by omega
  have al : 8 * k % 8 = 0 := by omega
  have rp := nodeRead he hi lim al
  have wp := nodeWrite he ok (Nat.lt_trans lt hi) lim al
  obtain ⟨h,g9,g19,g18,g21,g31,g20,g22,g23,g7,g28,g12,g30,g16,g29⟩ := start
  obtain ⟨s290,h290,l290,w290⟩ := op290 ha h rp (by rw [g30];exact addAddr _ 0)
  have b290 : s290.cpu.mem = s.cpu.mem := w290.mem
  obtain ⟨s294,h294,l294,w294,write⟩ := op294 ha h290 wp (by rw [((w290.other 16 (by decide)).trans (g16))];exact addAddr _ 0) (GetCurrentStoreEpoch.u64At_lt _ _) w290.value
  unfold bytes at write;rw [b290] at write
  obtain ⟨s298,h298,l298,w298⟩ := op298 ha h294
  have g298v : s298.cpu.reg 30 = addr (row a i+8 * (k+1)) := by
    rw [w298.value,((w294 30).trans (((w290.other 30 (by decide)).trans (g30)))),wordNext]
  have b298 : s298.cpu.mem = s294.cpu.mem := w298.mem
  obtain ⟨s300,h300,l300,w300⟩ := op300 ha h298
  have g300v : s300.cpu.reg 16 = addr (row a j+8 * (k+1)) := by
    rw [w300.value,((w298.other 16 (by decide)).trans (((w294 16).trans (((w290.other 16 (by decide)).trans (g16)))))),wordNext]
  have b300 : s300.cpu.mem = s294.cpu.mem := ((w300.mem).trans (b298))
  obtain ⟨s302,h302,l302,w302⟩ := op302 ha h300
  have g302v : s302.cpu.reg 29 = addr (n) := by
    rw [w302.value,((w300.other 29 (by decide)).trans (((w298.other 29 (by decide)).trans (((w294 29).trans (((w290.other 29 (by decide)).trans (g29)))))))),prevIndex]
  have b302 : s302.cpu.mem = s294.cpu.mem := ((w302.mem).trans (b300))
  obtain ⟨s304,h304,l304,w304,m304⟩ := op304 ha h302 (n ≠ 0) (by
    rw [g302v];exact not_congr (addrEq (x:=n) (p:=0) (by omega) (by decide)))
  have b304 : s304.cpu.mem = s294.cpu.mem := ((m304).trans (b302))
  have wrote : Stored (bytes s) (bytes s304) (row a j+8 * k) 8 (u64At (bytes s) (row a i+8 * k)) := by
    unfold bytes;rw [b304];exact write
  refine ⟨s304,?_,?_,?_⟩
  · unfold Remaining
    by_cases zero : n = 0
    · rw [ite_eq_left zero]
      rw [ite_eq_right (not_not_intro zero)] at h304
      exact ⟨h304,
        ((w304 9).trans (((w302.other 9 (by decide)).trans (((w300.other 9 (by decide)).trans (((w298.other 9 (by decide)).trans (((w294 9).trans (((w290.other 9 (by decide)).trans (g9)))))))))))),
        ((w304 19).trans (((w302.other 19 (by decide)).trans (((w300.other 19 (by decide)).trans (((w298.other 19 (by decide)).trans (((w294 19).trans (((w290.other 19 (by decide)).trans (g19)))))))))))),
        ((w304 18).trans (((w302.other 18 (by decide)).trans (((w300.other 18 (by decide)).trans (((w298.other 18 (by decide)).trans (((w294 18).trans (((w290.other 18 (by decide)).trans (g18)))))))))))),
        ((w304 21).trans (((w302.other 21 (by decide)).trans (((w300.other 21 (by decide)).trans (((w298.other 21 (by decide)).trans (((w294 21).trans (((w290.other 21 (by decide)).trans (g21)))))))))))),
        ((w304 31).trans (((w302.other 31 (by decide)).trans (((w300.other 31 (by decide)).trans (((w298.other 31 (by decide)).trans (((w294 31).trans (((w290.other 31 (by decide)).trans (g31)))))))))))),
        ((w304 20).trans (((w302.other 20 (by decide)).trans (((w300.other 20 (by decide)).trans (((w298.other 20 (by decide)).trans (((w294 20).trans (((w290.other 20 (by decide)).trans (g20)))))))))))),
        ((w304 22).trans (((w302.other 22 (by decide)).trans (((w300.other 22 (by decide)).trans (((w298.other 22 (by decide)).trans (((w294 22).trans (((w290.other 22 (by decide)).trans (g22)))))))))))),
        ((w304 23).trans (((w302.other 23 (by decide)).trans (((w300.other 23 (by decide)).trans (((w298.other 23 (by decide)).trans (((w294 23).trans (((w290.other 23 (by decide)).trans (g23)))))))))))),
        ((w304 7).trans (((w302.other 7 (by decide)).trans (((w300.other 7 (by decide)).trans (((w298.other 7 (by decide)).trans (((w294 7).trans (((w290.other 7 (by decide)).trans (g7)))))))))))),
        ((w304 28).trans (((w302.other 28 (by decide)).trans (((w300.other 28 (by decide)).trans (((w298.other 28 (by decide)).trans (((w294 28).trans (((w290.other 28 (by decide)).trans (g28)))))))))))),
        ((w304 12).trans (((w302.other 12 (by decide)).trans (((w300.other 12 (by decide)).trans (((w298.other 12 (by decide)).trans (((w294 12).trans (((w290.other 12 (by decide)).trans (g12))))))))))))⟩
    · rw [ite_eq_right zero]
      rw [ite_eq_left zero] at h304
      exact ⟨h304,
        ((w304 9).trans (((w302.other 9 (by decide)).trans (((w300.other 9 (by decide)).trans (((w298.other 9 (by decide)).trans (((w294 9).trans (((w290.other 9 (by decide)).trans (g9)))))))))))),
        ((w304 19).trans (((w302.other 19 (by decide)).trans (((w300.other 19 (by decide)).trans (((w298.other 19 (by decide)).trans (((w294 19).trans (((w290.other 19 (by decide)).trans (g19)))))))))))),
        ((w304 18).trans (((w302.other 18 (by decide)).trans (((w300.other 18 (by decide)).trans (((w298.other 18 (by decide)).trans (((w294 18).trans (((w290.other 18 (by decide)).trans (g18)))))))))))),
        ((w304 21).trans (((w302.other 21 (by decide)).trans (((w300.other 21 (by decide)).trans (((w298.other 21 (by decide)).trans (((w294 21).trans (((w290.other 21 (by decide)).trans (g21)))))))))))),
        ((w304 31).trans (((w302.other 31 (by decide)).trans (((w300.other 31 (by decide)).trans (((w298.other 31 (by decide)).trans (((w294 31).trans (((w290.other 31 (by decide)).trans (g31)))))))))))),
        ((w304 20).trans (((w302.other 20 (by decide)).trans (((w300.other 20 (by decide)).trans (((w298.other 20 (by decide)).trans (((w294 20).trans (((w290.other 20 (by decide)).trans (g20)))))))))))),
        ((w304 22).trans (((w302.other 22 (by decide)).trans (((w300.other 22 (by decide)).trans (((w298.other 22 (by decide)).trans (((w294 22).trans (((w290.other 22 (by decide)).trans (g22)))))))))))),
        ((w304 23).trans (((w302.other 23 (by decide)).trans (((w300.other 23 (by decide)).trans (((w298.other 23 (by decide)).trans (((w294 23).trans (((w290.other 23 (by decide)).trans (g23)))))))))))),
        ((w304 7).trans (((w302.other 7 (by decide)).trans (((w300.other 7 (by decide)).trans (((w298.other 7 (by decide)).trans (((w294 7).trans (((w290.other 7 (by decide)).trans (g7)))))))))))),
        ((w304 28).trans (((w302.other 28 (by decide)).trans (((w300.other 28 (by decide)).trans (((w298.other 28 (by decide)).trans (((w294 28).trans (((w290.other 28 (by decide)).trans (g28)))))))))))),
        ((w304 12).trans (((w302.other 12 (by decide)).trans (((w300.other 12 (by decide)).trans (((w298.other 12 (by decide)).trans (((w294 12).trans (((w290.other 12 (by decide)).trans (g12)))))))))))),
        ((w304 30).trans (((w302.other 30 (by decide)).trans (((w300.other 30 (by decide)).trans (g298v)))))),
        ((w304 16).trans (((w302.other 16 (by decide)).trans (g300v)))),
        ((w304 29).trans (g302v))⟩
  · constructor
    · exact (l290.join (l294.join (l298.join (l300.join (l302.join l304)))))
    ·
      apply localSafe
      all_goals simp only [quiet,eventAt,rwEvent,calls,All,List.flatMap_cons,List.flatMap_nil,
        List.filterMap_cons,List.filterMap_nil,Option.map_none,List.cons_append,List.nil_append,
        List.forall_mem_cons,List.forall_mem_nil,and_true]
      all_goals repeat' with_reducible apply And.intro
      all_goals first
        | exact fun _ h => False.elim (List.not_mem_nil h)
        | (unfold depth;with_reducible exact depthFrame ha)
        | with_reducible exact readAllowed rp
        | with_reducible exact writeAllowed wp
    · simp only [List.length_cons,List.length_nil];decide
    · exact keepBytes wp wrote
  · rw [show 8 * (k+1) = 8 * k + 8 by omega]
    exact Lantern.Reference.StorePrune.Prefix.append he hi lt al lim inv wrote

end Lantern.Proofs.RISCV64.StorePrune
