import LanternProofs.X86_64.BeaconStateCopy.Scalar
namespace Lantern.X86_64.BeaconStateCopy

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.BeaconStateCopy
open Lantern.Reference.StateCopySize (Cursor Scan Part tableBytes cap addrPlus addrMinus addrMul addrNat leftShift rightShift notZero)
open Lantern.Reference.StateCopySize (byteIn)
open Lantern.Proofs.BeaconStateCopy Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (putRegSame putRegOther setRegSame setRegOther setSp put returned retStep retInst)

theorem ccBelow (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q, BitVec.lt_def]

theorem carry (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q x y f) = decide (2^64 ≤ x.toNat + y.toNat) := by
  simp [Cc.eval,Flags.add,Flags.addCF,Size.bits,uval_q]

theorem testZero (a : Val) (bit : Bool) (f : Flags) :
    Cc.eval .e (Flags.logic .q a bit f) = decide (a = 0) := by
  simp [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,trunc_q]
  exact Bool.eq_iff_iff.mpr (by simp)

variable {j p v : Nat} {t u : Cpu}

structure Ready (e : Env) (a : Args) (i : Nat) (s : Cpu) : Prop where
  atPc : At e s i s.mem
  guard : Guard e.cpu.mem.read a s.mem.read

theorem Ready.same (h : Ready e a i s) (step : At e t j s.mem) :
    Ready e a j t ∧ t.mem = s.mem := by
  exact ⟨⟨by rw [step.memory];exact step,by rw [step.memory];exact h.guard⟩,step.memory⟩

theorem Ready.read (h : Ready e a i s) (ha : admitted e m a) (he : Entry m a)
    (g : StateCopySize.Grant a.plan false p) (val : u64At m p = v) : s.mem.readSize .q (addr p) = addr v := by
  have same : u64At s.mem.read p = u64At m p := by
    apply SaturatingSub.u64At_of_sameBytes
    intro k hk
    have rd := g.inside _ (byteIn g.fits hk)
    exact (h.guard.outside _ (separate he (.inl rd))).trans (ha.2.memory _)
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) g.fits,same,val]

theorem Ready.readSpan (h : Ready e a i s) (ha : admitted e m a) (he : Entry m a)
    (g : Grant a false p 8) (val : u64At m p = v) : s.mem.readSize .q (addr p) = addr v := by
  have same : u64At s.mem.read p = u64At m p := by
    apply SaturatingSub.u64At_of_sameBytes
    intro k hk
    have rd := g.inside _ (byteIn g.fits hk)
    exact (h.guard.outside _ (separate he rd)).trans (ha.2.memory _)
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) g.fits,same,val]


def data : Touch → List DataAccess
  | .none => []
  | .read p => [⟨false,addr p,8⟩]
  | .write p => [⟨true,addr p,8⟩]
  | .byte wr p => [⟨wr,addr p,1⟩]
  | .pair wr p => [⟨wr,addr p,16⟩,⟨wr,addr (p+16),16⟩]
  | .repeatMove src dst n => [⟨false,addr src,n⟩,⟨true,addr dst,n⟩]

def entryAt (e : Env) (a : Args) (x : Tick) := (e.base+addr x.1,(instrAt (displacement e a) x.1).getD i47)
def dataLog (xs : List Tick) := xs.flatMap fun x => data x.2
def Prefix (e : Env) (m : Memory) (a : Args) (s t : Cpu) (xs : List Tick) :=
  ∀ ⦃rest acc⦄, Runs e m a t rest acc →
    Runs e m a s (xs.map (entryAt e a) ++ rest) (dataLog xs ++ acc)

theorem Prefix.join {xs ys : List Tick} (x : Prefix e m a s t xs) (y : Prefix e m a t u ys) :
    Prefix e m a s u (xs++ys) := by
  intro rest acc run
  simp only [List.map_append,List.append_assoc,dataLog,List.flatMap_append]
  exact x (y run)

theorem atom (ha : admitted e m a) (h : Ready e a i s) {op : Instr} (code : instrAt (displacement e a) i = some op)
    (fits : i + op.len ≤ 278) (ht : t = step op s) (nr : isReturn op = false) (nc : isCall op = false)
    (nm : callName e s op = none) (k : Touch) (acc : accessOf op s = data k) :
    Prefix e m a s t [(i,k)] := by
  intro rest items run
  have w := prepend ha h.atPc.live h.atPc.pc (loaded ha h.atPc h.guard) code fits ht nr nc nm acc
    (heightAt h.atPc.sp) run
  simpa only [entryAt,List.map_cons,List.map_nil,List.cons_append,List.nil_append,code,Option.getD_some,
    dataLog,List.flatMap_cons,List.flatMap_nil,List.append_nil] using w

end Lantern.X86_64.BeaconStateCopy
