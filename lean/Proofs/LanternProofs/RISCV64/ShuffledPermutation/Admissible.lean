import LanternProofs.RISCV64.ShuffledPermutation.Common

noncomputable section
namespace Lantern.Proofs.RISCV64.ShuffledPermutation

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models Lantern.Models.RISCV64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.RISCV64.Contract Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData Lantern.Proofs.RISCV64.SailData.Mem

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

open lantern_store_size (cStatus returnInst addi bytePermissions alu shift loadRoom br)
open ProduceInSlashing (readAt lwu jump)
open Lantern.Proofs.RISCV64.StateCopySize (publish return32)
open Lantern.Proofs.RISCV64.SeenIndex (store32Mem)
open Lantern.RISCV64.lantern_sha256_short (shaOffset CodeLoaded shaAddress)

variable {e : Env} {s t r : CPU} {u v w : SailMachine} {i j p n k : Nat}
  {m b : Lantern.Reference.Memory} {a : Args} {pr : Preset}


theorem sameCode (ha : admitted e m a) (orig : Frame e a m t.mem) :
    CodeLoaded e.base e.textBytes t.mem := by
  have hp := ha.1.placed.mp ha.2.placed
  have loaded := (ha.1.code.mp ha.2.imageRead).1
  have same (q : Addr) (im : image e q) : t.mem q = e.cpu.mem q :=
    (orig q (fun hw => ha.2.dataApart q hw im) (fun sk => (ha.2.stackApart q sk).1 im)).trans (ha.2.memory q).symm
  refine ⟨loaded.room, fun j hj => ?_, fun j hj => ?_⟩
  · have fits : j < e.textBytes := by
      have := loaded.room
      unfold Lantern.RISCV64.lantern_sha256_short.codeSize at hj
      omega
    rw [same _ (lantern_sha256_at.callerOffsetWithin e hp fits)]
    exact loaded.caller j hj
  · have fits : shaOffset e.textBytes + j < e.textBytes := by
      have := loaded.room
      unfold shaOffset Lantern.RISCV64.lantern_sha256_short.shaImageSize at this hj ⊢
      omega
    rw [same _ (lantern_sha256_at.callerOffsetWithin e hp fits)]
    exact loaded.sha j hj


theorem inLocal (ha : admitted e m a) {q : Addr} (hq : Within (low e) 80 q) : stack e q :=
  localByte ha (i := 0) (n := 80) (by decide) hq

theorem Call.admissible (ha : admitted e m a) (dest : Destination e a p) (h : Call e a n p v t) (orig : Frame e a m t.mem)
    (len : u64At t.mem (low e+72) = n) (small : n ≤ 40) :
    Lantern.RISCV64.lantern_sha256_short.machine.admissible (sub e v t) t.mem (hashArgs (low e) p) := by
  have ld := sameCode (t := t) ha orig
  have fx : Lantern.RISCV64.lantern_sha256_short.fixEnv (sub e v t) :=
    ⟨rfl,⟨ha.1.aligned,ha.1.disp⟩,ha.1.base,rfl,rfl,rfl,ha.1.placed,rfl,ha.1.read,ha.1.write,rfl⟩
  have incl (q : Addr) (hq : stack (sub e v t) q) := childStack ha h.sp hq
  have lowLt := lowFit ha
  unfold Fits at lowLt
  have rd (q) (r : Sha256Short.spec.readable t.mem (hashArgs (low e) p) q) : Within (low e) 80 q :=
    hashRead len small r
  have wr (q) (r : Sha256Short.spec.writable t.mem (hashArgs (low e) p) q) :
      Within (low e) 80 q ∨ Writable a q := by
    rcases dest.kind q r with z|z
    · left;unfold buf Within at *;omega
    · exact .inr (.inl z.1)
  refine ⟨fx,h.live.board,h.live.agree,ha.2.placed,ld,
    fun _ => rfl,?_,show 3 ≤ 8 by decide,?_,?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · change t.pc = e.base + 0#64
    rw [h.pc,BitVec.add_zero]
  · intro i hi
    have ih : i < 3 := hi
    match i with
    | 0 => exact h.first
    | 1 => exact h.count
    | 2 => exact h.out
    | _+3 => omega
  · intro x hx
    have := dest.fit
    unfold Fits at this
    change x ∈ [low e,low e+72,p] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · change (t.reg 2).toNat % 16 = 0
    rw [h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    exact lowAligned ha
  · change 0x80000000 + 624 ≤ (t.reg 2).toNat ∧ (t.reg 2).toNat ≤ 0x100000000
    have := ha.2.stackRAM
    simp only [sub,h.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : low e < 2^64)]
    unfold low
    omega
  · change (t.reg 1).toNat % 2 = 0
    rw [h.ra,pcNat h.live.code (by unfold back;split <;> decide)]
    have : back n % 2 = 0 := by unfold back;split <;> decide
    have := h.live.code.aligned
    omega
  · intro q hq
    obtain ⟨sk,sep⟩ := incl q hq
    have apart : ¬Within (low e) 80 q := by unfold Within at *;omega
    exact ⟨(ha.2.stackApart q sk).1,fun hr => apart (rd q hr),fun hw => (wr q hw).elim apart (ha.2.stackApart q sk).2.2⟩
  · exact fun q hw => (wr q hw).elim (fun z => (ha.2.stackApart q (inLocal ha z)).1) (ha.2.dataApart q)
  · exact fun q hq => ha.2.stackPerm _ (incl q hq).1
  · exact fun q hr => (ha.2.stackPerm _ (inLocal ha (rd q hr))).1
  · exact fun q hw => (wr q hw).elim (fun z => ha.2.stackPerm _ (inLocal ha z)) (ha.2.writePerm q)


structure HashRun (e : Env) (a : Args) (n p : Nat) (v : SailMachine) (t : CPU) (f : Final) (l : List Event) : Prop where
  dest : Destination e a p
  call : Call e a n p v t
  len : u64At t.mem (low e+72) = n
  entry : Sha256Short.entry t.mem (hashArgs (low e) p)
  adm : Lantern.RISCV64.lantern_sha256_short.machine.admissible (sub e v t) t.mem (hashArgs (low e) p)
  path : Lantern.RISCV64.lantern_sha256_short.SailWalk e.textBytes e.base (shaAddress e) v t f.sail f.cpu l
  result : Sha256Short.spec.Guarantees .riscv64 Lantern.RISCV64.lantern_sha256_short.stepBound
    (stack (sub e v t)) t.mem (hashArgs (low e) p) (project (sub e v t) f.cpu l)
  ret : Returned (sub e v t) f
  sys : SystemRegistersAgree v f.sail

theorem Call.run (ha : admitted e m a) (dest : Destination e a p) (h : Call e a n p v t) (orig : Frame e a m t.mem)
    (len : u64At t.mem (low e+72) = n) (small : n ≤ 40) :
    ∃ f l, HashRun e a n p v t f l := by
  have adm := h.admissible ha dest orig len small
  have ent := hashEntry (localFit ha (i := 0) (n := 80) (by decide)) (by have := lowAligned ha;omega) len small dest.fit dest.align dest.sep
  obtain ⟨⟨f,run,l,w,rfl⟩,all⟩ := Lantern.RISCV64.lantern_sha256_short.equal (sub e v t) t.mem (hashArgs (low e) p) ent adm
  obtain ⟨g,r⟩ := all f _ ⟨l,w,rfl⟩
  exact ⟨f,l,dest,h,len,ent,adm,w,g,r,Lantern.RISCV64.lantern_sha256_short.exec_full_platform ent adm (f := f)
    (run := project (sub e v t) f.cpu l) ⟨l,w,rfl⟩⟩

end Lantern.Proofs.RISCV64.ShuffledPermutation
