import LanternProofs.RISCV64.MerkleBranch.Call

noncomputable section
namespace Lantern.Proofs.RISCV64.MerkleBranch

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.MerkleBranch
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open lantern_sha256_at.Steps (shaOffset CodeLoaded)
open lantern_sha256_at (shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args}
theorem inLocal (ha : admitted e m a) {q : Addr} (hq : Within (low e) 128 q) : stack e q :=
  localByte ha (i := 0) (n := 128) (by decide) hq

theorem Call.admissible (ha : admitted e m a) (h : Call e v t) (orig : Original e m t.mem) :
    Lantern.RISCV64.lantern_sr_hash.machine.admissible (sub e v t) t.mem (pair (low e)) := by
  have pl := ha.1.placed.mp ha.2.placed
  have same (q : Addr) (im : image e q) : t.mem q = e.cpu.mem q :=
    (orig q (fun sk => (ha.2.stackApart q sk).1 im)).trans (ha.2.memory q).symm
  have ld := lantern_sha256_at.sameImage (e := e) (mem' := t.mem) pl (ha.1.code.mp ha.2.imageRead).1 same
  have fx : lantern_sha256_at.fixEnv (sub e v t) :=
    ⟨rfl,ha.1.aligned,ha.1.disp,ha.1.base,rfl,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,rfl⟩
  have incl (q : Addr) (hq : stack (sub e v t) q) := childStack ha h.sp hq
  have lowLt := lowFit ha
  unfold Fits at lowLt
  have rd (q) (r : SrHash.spec.readable t.mem (pair (low e)) q) : Within (low e) 128 q := by
    have := pairRead r;unfold Within at *;omega
  refine ⟨Lantern.RISCV64.lantern_sr_hash.bodyChecked,fx,h.live.board,h.live.agree,ha.2.placed,ld,
    fun _ => rfl,?_,show 4 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base + 0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 4 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.header
    | 3 => exact h.out
    | _+4 => omega
  · intro x hx
    change x ∈ [low e+24,low e+88,low e,low e+96] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · change (t.reg 2).toNat % 16 = 0
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    exact lowAligned ha
  · change 0x80000000 + 496 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat ≤ 0x100000000
    have := ha.2.stackRAM
    simp only [sub,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    unfold low
    omega
  · change (t.reg 1).toNat % 2 = 0
    rw [h.ra,pcNat h.live.code (by decide)]
    have := h.live.code.aligned
    omega
  · intro q hq
    obtain ⟨sk,sep⟩ := incl q hq
    have apart : ¬Within (low e) 128 q := by unfold Within at *;omega
    exact ⟨(ha.2.stackApart q sk).1,fun hr => apart (rd q hr),fun hw => apart (pairWrite (b := t.mem) hw)⟩
  · exact fun q hw => (ha.2.stackApart q (inLocal ha (pairWrite (b := t.mem) hw))).1
  · exact fun q hq => ha.2.stackPerm _ (incl q hq).1
  · exact fun q hr => (ha.2.stackPerm _ (inLocal ha (rd q hr))).1
  · exact fun q hw => ha.2.stackPerm _ (inLocal ha (pairWrite (b := t.mem) hw))

structure HashRun (e : Env) (v : SailMachine) (t : CPU) (f : Final) (l : List Event) : Prop where
  call : Call e v t
  env : lantern_sha256_at.RunEnv (sub e v t) t.mem (pair (low e))
  path : lantern_sha256_at.SailWalk e.base (shaAddress e) e.textBytes v t f.sail f.cpu l
  result : SrHash.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_sr_hash.stepBound
    (stack (sub e v t)) t.mem (pair (low e)) (project (sub e v t) f.cpu l)
  ret : Lantern.RISCV64.lantern_sr_hash.machine.returned (sub e v t) f

theorem Call.run (ha : admitted e m a) (h : Call e v t) (orig : Original e m t.mem)
    (ent : SrHash.entry t.mem (pair (low e))) :
    ∃ f l, HashRun e v t f l := by
  have adm := h.admissible ha orig
  obtain ⟨⟨f,run,l,w,rfl⟩,all⟩ := Lantern.RISCV64.lantern_sr_hash.equal (sub e v t)
    t.mem (pair (low e)) ent adm
  obtain ⟨g,r⟩ := all f _ ⟨l,w,rfl⟩
  exact ⟨f,l,h,⟨adm.2.1,adm.2.2,ent.1⟩,w,g,r⟩

end Lantern.Proofs.RISCV64.MerkleBranch
