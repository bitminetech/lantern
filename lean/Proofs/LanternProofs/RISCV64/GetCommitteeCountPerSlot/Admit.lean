import LanternProofs.GetCommitteeCountPerSlot.Iteration
import LanternProofs.GetCommitteeCountPerSlot.Dispatch
import LanternProofs.RISCV64.GetCommitteeCountPerSlot.Grants


noncomputable section
namespace Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Reference.GetCommitteeCountPerSlot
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
variable {e : Setup} {a : Args} {m : Lantern.Reference.Memory}
  {s t r : CPU} {u v w : SailMachine} {i j p n : Nat}


structure Calling (e : Setup) (u : SailMachine) (s : CPU) : Prop where
  board : ScalarBoard u
  agree : StateAgrees ramWindowPred u s
  sp : s.reg 2 = addr (frame e)
  even : (s.reg 1).toNat % 2 = 0
  loaded : Loaded e.layout e.pr s

theorem ram (ha : Admitted e m a) (fit : Fits p n) (pos : 0 < n)
    (inside : ∀ t, Within p n t → Readable a t ∨ stack e.env t) : RAMWindow (addr p) n := by
  have atByte (k : Nat) (hk : k < n) : 0x80000000 ≤ p+k ∧ p+k+1 ≤ 0x100000000 := by
    have id : (addr (p+k)).toNat = p+k := Nat.mod_eq_of_lt (by unfold Fits at fit;omega)
    have hr : ramWindowPred (addr (p+k)) 1 = true := by
      rcases inside (addr (p+k)) (by unfold Within;rw [id];omega) with r|st
      · exact ha.entry.readPerm _ r
      · exact (ha.entry.stackPerm _ st).1
    have w : RAMWindow (addr (p+k)) 1 := of_decide_eq_true hr
    unfold RAMWindow at w
    rwa [id] at w
  have lo := atByte 0 pos
  have hi := atByte (n-1) (by omega)
  unfold RAMWindow
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold Fits at fit;omega : p < 2^64)]
  omega

theorem tempRAM (ha : Admitted e m a) (pos : 0 < n)
    (lo : area e ≤ p) (hi : p+n ≤ area e+240) : RAMWindow (addr p) n := by
  have ft := (space ha).fit
  exact ram ha (by unfold Fits at *;omega) pos fun q h =>
    .inr ((space ha).temp q (by unfold Within at *;omega))

theorem permitSeed (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e u s) (pc : s.pc = e.layout.seed)
    (args : Registers (seedEnv e.layout e.pr u s).toEnv (GetSeed.argsList (seedArgs a (area e)))) :
    Lantern.RISCV64.lantern_get_seed.machine.admissible (seedEnv e.layout e.pr u s)
      s.mem (seedArgs a (area e)) := by
  refine ⟨?_,?_⟩
  · change Lantern.RISCV64.lantern_get_seed.fixEnv (seedEnv e.layout e.pr u s) a.preset
    rw [← ha.preset];exact seedImage _ _ _ ha.linked
  · exact permit ha (seedEnv e.layout e.pr u s).toEnv c.board c.agree
      ha.entry.placed c.loaded.seed
      pc c.sp c.even (by decide : 736 ≤ 736) rfl rfl (fun _ h => h)
      (by decide : 4 ≤ 8) args (seedFit he (room ha he)) (seedAccess a (area e) s.mem)

theorem permitKey (ha : Admitted e m a) (he : Entry m a)
    (c : Calling e u s) (pc : s.pc = e.layout.key)
    (args : Registers (keyEnv e.layout e.pr u s) (CommitteeKey.argsList (keyArgs m a (area e)))) :
    Lantern.RISCV64.lantern_committee_key.machine.admissible (keyEnv e.layout e.pr u s)
      s.mem (keyArgs m a (area e)) := by
  have eq : s.pc = (keyEnv e.layout e.pr u s).base + addr (keyEnv e.layout e.pr u s).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨?_,?_,?_⟩
  · change lantern_committee_key.Image a.preset (keyEnv e.layout e.pr u s)
    rw [← ha.preset];exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => of_decide_eq_true h,rfl⟩
  · exact permit ha (keyEnv e.layout e.pr u s) c.board c.agree
      c.loaded.key c.loaded.key.mapped
      eq c.sp c.even (by decide : 0 ≤ 736) rfl rfl (keyExtent ha).2
      (by decide : 3 ≤ 8) args (keyFit he (room ha he)) (keyAccess he (area e))
  · exact tempRAM (p := area e) ha (by decide : 0 < 96) (Nat.le_refl _) (by omega)

theorem permitFind (ha : Admitted e m a) (he : Entry m a)
    (hc : Cache m a)
    (c : Calling e u s) (pc : s.pc = e.layout.find)
    (args : Registers (findEnv e.layout u s) (CommitteeFind.argsList (probe a (area e+96)))) :
    Lantern.RISCV64.lantern_committee_find.machine.admissible (findEnv e.layout u s)
      s.mem (probe a (area e+96)) := by
  have eq : s.pc = (findEnv e.layout u s).base + addr (findEnv e.layout u s).entryOffset := by
    rw [pc];exact (BitVec.add_zero _).symm
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ h => of_decide_eq_true h,rfl⟩,?_,?_,?_,?_⟩
  · exact permit ha (findEnv e.layout u s) c.board c.agree
      c.loaded.find c.loaded.find.mapped
      eq c.sp c.even (by decide : 0 ≤ 736) rfl rfl (findExtent ha).2
      (by decide : 3 ≤ 8) args (findFit hc (room ha he)) (findAccess hc (area e))

  · change RAMWindow (addr (a.cache+24)) (4*stride a)
    have lim := hc.room
    have ft := hc.extent
    apply ram ha (by unfold Fits at *;omega) (by unfold stride;omega)
    exact fun _ h => .inl (.inr (.inr (.inr (by unfold Within at *;omega))))
  · exact tempRAM (p := area e+96) ha (by decide : 0 < 128) (by omega) (by omega)
  · exact tempRAM (p := area e+96+128) ha (by decide : 0 < 8) (by omega) (by omega)

end Lantern.Proofs.RISCV64.GetCommitteeCountPerSlot
