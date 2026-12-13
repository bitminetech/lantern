import LanternProofs.ARM64.lantern_pubkey_cache_init.Prefix

namespace Lantern.Proofs.ARM64.lantern_pubkey_cache_init

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.PubkeyCacheInit
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers
open Lantern.Proofs.ARM64.Helpers.Mem
open lantern_pubkey_cache_size (Addr put execMovZ)

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

inductive Exit where
  | fitted
  | overflow
  | short

def Exit.start : Exit → Nat
  | .fitted => 33
  | .overflow => 35
  | .short => 37

def Exit.status : Exit → Nat
  | .fitted => 0
  | .overflow => 4
  | .short => 1

def Exit.events (e : Env) (x : Exit) : List Event := [plain e (4 * x.start), plain e (4 * (x.start + 1))]

theorem Exit.lookupValue (p : Preset) (x : Exit) :
    (instrs p)[x.start]! = movZ 0 (BitVec.ofNat 16 x.status) := by cases p <;> cases x <;> rfl

theorem Exit.lookupReturn (p : Preset) (x : Exit) :
    (instrs p)[x.start + 1]! = .ret (argReg 30) := by cases p <;> cases x <;> rfl

structure ReturnedWith (e : Env) (s : State) (m : Arm64.Memory) (x : Exit) where
  final : State
  steps : DWalk e.prog e.mkEvent 0 s final (x.events e)
  abi : Returned e final ∧ floatingState final = floatingState e.state
  status : (final.readReg64 (argReg 0)).toNat = x.status
  memory : final.mem = m

theorem replayReturn {e : Env} {m : Reference.Memory} {a : Args} {s : State} {mem : Arm64.Memory}
    (ha : admitted e m a) (x : Exit) (hs : Local e s mem x.start) :
    Nonempty (ReturnedWith e s mem x) := by
  let v := BitVec.ofNat 16 x.status
  let t := put s 0 (v.zeroExtend 64)
  let final := t.setPC (ret e)
  have ht : Local e t mem (x.start + 1) := localPut hs 0 (by decide) _
  have hidx : x.start < 39 := by cases x <;> decide
  have hidx' : x.start + 1 < 39 := by cases x <;> decide
  have hreg (k : Nat) (hk : 18 ≤ k) (hk' : k ≤ 30) :
      t.readReg64 (argReg k) = e.state.readReg64 (argReg k) := by
    have kword : (BitVec.ofNat 5 k).toNat = k :=
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 5)
    change t.readReg64 (.gpr (BitVec.ofNat 5 k)) = _
    exact ht.frame.saved (BitVec.ofNat 5 k) (by rw [kword]; exact hk) (by rw [kword]; exact hk')
  have hr : e.prog.evalInst (.ret (argReg 30)) t = final := by
    rw [programEval ha.1]
    change t.setPC (t.readReg64 (argReg 30)) = t.setPC (ret e)
    rw [hreg 30 (by decide) (by decide)]
    rfl
  have hwalk : DWalk e.prog e.mkEvent 0 t final [plain e (4 * (x.start + 1))] := by
    rw [← eventAt (ins := .ret (argReg 30)) ht (acc := []) rfl rfl, ← ha.1.event, ← hr]
    have hf := (fetch ha.1 (s := t) (ht.mem.symm ▸ ht.loaded) ⟨x.start + 1, hidx'⟩ ht.pc).trans
      (congrArg some (x.lookupReturn a.preset))
    exact .last ht.frame.running hf rfl (by rw [hr]; exact ht.frame.running)
  refine ⟨⟨final, ?_, ⟨⟨rfl, ht.frame.sp, ?_, ?_⟩, ht.frame.floating⟩, ?_, ht.mem⟩⟩
  · exact (takeStep ha.1 hs hidx (x.lookupValue a.preset) rfl rfl (execMovZ _ _ _) (acc := []) rfl rfl).extend hwalk
  · intro k hk hk'
    exact hreg k (by omega) (by omega)
  · exact hreg 18 (by decide) (by decide)
  · change (t.readReg64 (argReg 0)).toNat = _
    rw [putRead (k := 0) (by decide)]
    cases x <;> decide

end Lantern.Proofs.ARM64.lantern_pubkey_cache_init
