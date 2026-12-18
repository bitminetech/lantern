import LanternProofs.X86_64.SrLayout.Scalar
namespace Lantern.X86_64.SrLayout

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SrLayout Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 9600000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

theorem atLeast (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  change (!Cc.b.eval (Flags.sub .q _ _ _)) = _
  rw [ccBelow]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,BitVec.lt_def,Nat.not_lt,decide_eq_true_eq]

theorem atMost (a b : Val) (f : Flags) :
    Cc.eval .be (Flags.sub .q a b f) = decide (a.toNat ≤ b.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem testZero (a : Val) (bit : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q a bit f) = decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

variable {j p v : Nat} {t u : Cpu}

theorem testNe (x : Val) (b : Bool) (f : Flags) :
    Cc.eval .ne (Flags.logic .q x b f) = decide (x ≠ 0) := by
  change (!Cc.e.eval _) = _
  rw [testZero];simp

theorem cmpNe (x y : Val) (f : Flags) :
    Cc.eval .ne (Flags.sub .q x y f) = decide (x ≠ y) := by
  simp [Cc.eval, Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem selectLow (x y : Val) :
    (if decide (x < y) then (0 : Val) else x-y) = if x.toNat < y.toNat then 0 else x-y := by
  simp [BitVec.lt_def]

theorem selectHigh (x y : Val) :
    (if decide (y.toNat < x.toNat) then y else x) = if x.toNat < y.toNat then x else y := by
  simp only [decide_eq_true_eq]
  split <;> split <;> first | rfl | bv_omega

structure Ready (e : Env) (a : Args) (i : Nat) (s : Cpu) : Prop where
  atPc : At e s i s.mem
  guard : Guard (frameMemory e).read a s.mem.read

theorem Ready.same (h : Ready e a i s) (step : At e t j s.mem) :
    Ready e a j t ∧ t.mem = s.mem := by
  exact ⟨⟨by rw [step.memory];exact step,by rw [step.memory];exact h.guard⟩,step.memory⟩

theorem Ready.store (h : Ready e a i s) (g : Grant a true p) (lt : v < 2^64)
    (step : At e t j (s.mem.writeSize .q (addr p) (addr v))) :
    Ready e a j t ∧ Put a s.mem.read t.mem.read p v := by
  have out := writeSize_q_unchanged s.mem p (addr v) g.fits
  rw [← step.memory] at out
  refine ⟨⟨by rw [step.memory];exact step,⟨?_⟩⟩,g,⟨lt,?_⟩,fun q _ => out q⟩
  · intro q hw
    exact (out q (fun hq => hw (g.inside q hq))).trans (h.guard.outside q hw)
  · rw [step.memory];exact (readLE_write8 _ _ _ g.fits).trans (addrNat lt)

theorem Ready.read (h : Ready e a i s) (ha : admitted e m a) (he : Entry m a)
    (g : Grant a false p) (val : u64At m p = v) : s.mem.readSize .q (addr p) = addr v := by
  have same : u64At s.mem.read p = u64At m p := by
    apply SaturatingSub.u64At_of_sameBytes
    intro k hk
    have rd := g.inside _ (byteIn g.fits hk)
    exact (h.guard.outside _ (he.apart rd)).trans (frameRead ha rd)
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) g.fits,same,val]

def data : Touch → List DataAccess
  | .none => []
  | .read p => [⟨false,addr p,8⟩]
  | .write p => [⟨true,addr p,8⟩]

def entryAt (e : Env) (x : Tick) := (e.base+addr x.1,(instrAt x.1).getD i80)
def dataLog (xs : List Tick) := xs.flatMap fun x => data x.2
def Prefix (e : Env) (m : Memory) (a : Args) (s t : Cpu) (xs : List Tick) :=
  ∀ ⦃rest acc⦄, Runs e m a t rest acc →
    Runs e m a s (xs.map (entryAt e) ++ rest) (dataLog xs ++ acc)

theorem Prefix.join {xs ys : List Tick} (x : Prefix e m a s t xs) (y : Prefix e m a t u ys) :
    Prefix e m a s u (xs++ys) := by
  intro rest acc run
  simp only [List.map_append,List.append_assoc,dataLog,List.flatMap_append]
  exact x (y run)

theorem atom (ha : admitted e m a) (h : Ready e a i s) {op : Instr} (code : instrAt i = some op)
    (fits : i + op.len ≤ 261) (ht : t = step op s) (nr : isReturn op = false) (nc : isCall op = false)
    (nm : callName e s op = none) (k : Touch) (acc : accessOf op s = data k) :
    Prefix e m a s t [(i,k)] := by
  intro rest items run
  have w := prepend ha h.atPc.live h.atPc.pc (loaded ha h.atPc h.guard) code fits ht nr nc nm acc
    (heightAt h.atPc.sp (by decide)) run
  simpa only [entryAt,List.map_cons,List.map_nil,List.cons_append,List.nil_append,code,Option.getD_some,
    dataLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using w

end Lantern.X86_64.SrLayout
