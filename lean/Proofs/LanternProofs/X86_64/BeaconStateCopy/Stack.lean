import LanternProofs.X86_64.lantern_node_eth1_check.Frame
import LanternProofs.X86_64.BeaconStateCopy.Program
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
  (putRegSame putRegOther setRegSame setRegOther setSp put)

theorem encodedFetch {e : Env} {s : Cpu} {off : Nat} {i : Instr}
    (h : Image e a) (hl : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    (pc : s.rip = e.base + addr off) (hi : (instrAt (displacement e a)) off = some i)
    (fits : off + i.len ≤ (imageBytes (displacement e a)).size) : e.fetch s = some i := by
  rw [h.fetch]
  exact fetchAt_of_loaded (imageBytes (displacement e a)) (instrAt (displacement e a)) e.base s off i hl pc hi fits (by have := bodySize (displacement e a); omega)


abbrev Log := List (Val × Instr)

def Runs (e : Env) (m : Memory) (a : Args) (s : Cpu) (tr : Log) (acc : List DataAccess) : Prop :=
  ∃ f, Run e.fetch s tr f ∧ closes 0 tr = true ∧ machine.returned e f ∧ f.ms = none ∧
    contract.result m a (f.regs.get .rax).toNat f.mem.read ∧
    (∀ q, ¬Writable a q → ¬stack e q → f.mem.read q = m q) ∧
    accessList (observe s (tr.map Prod.snd)) = acc ∧ calls e (observe s (tr.map Prod.snd)) = [] ∧
    (∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp+8-x.1.regs.get .rsp).toNat ≤ 8)

def Fragment (e : Env) (m : Memory) (a : Args) (s b : Cpu) (off : Nat) (op : Instr)
    (items : List DataAccess) : Prop :=
  ∀ ⦃rest acc⦄, Runs e m a b rest acc →
    Runs e m a s ((e.base+addr off, op)::rest) (items ++ acc)

theorem prepend {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {s t : Cpu} {i : Nat} (live : s.ms = none) (pc : s.rip = e.base + addr i)
    (bytes : bytesLoaded (imageBytes (displacement e a)) e.base s.mem)
    {op : Instr} (found : instrAt (displacement e a) i = some op)
    (fits : i + op.len ≤ 278) (ht : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    {items : List DataAccess} (acc : accessOf op s = items)
    (height : (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 8) :
    Fragment e m a s t i op items := by
  intro rest remaining tail
  obtain ⟨f,walk,closed,abi,liveF,status,frame,data,callsTail,sp⟩ := tail
  have obs : observe s (((e.base+addr i,op)::rest).map Prod.snd) =
      (s,op)::observe t (rest.map Prod.snd) := by
    rw [ht]; rfl
  refine ⟨f,?_,?_,abi,liveF,status,frame,?_,?_,?_⟩
  · rw [← pc]
    refine .step live (encodedFetch ha.1 bytes pc found (by rw [bodySize]; exact fits)) ?_
    rw [← ht]; exact walk
  · simp only [closes, nr,nc, Bool.false_eq_true,ite_false,closed]
  · rw [obs]
    change accessOf op s ++ accessList _ = _
    rw [acc,data]
  · rw [obs]
    simp only [calls,List.filterMap_cons,nm]
    exact callsTail
  · intro x hx; rw [obs,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact height
    · exact sp x hx

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.offset] using h.2.pc

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (imageBytes (displacement e a)) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem preserveLoaded {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {mem mem' : Mem} (same : ∀ q, code e q → mem'.read q = mem.read q)
    (load : bytesLoaded (imageBytes (displacement e a)) e.base mem) :
    bytesLoaded (imageBytes (displacement e a)) e.base mem' := by
  refine ⟨load.1, fun k => ⟨(load.2 k).1, ?_⟩⟩
  rw [same _ ?_]
  · exact (load.2 k).2
  · unfold code
    rw [ha.1.size]
    have hk := k.isLt
    have hf := load.1
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hk

structure Guard (b : Memory) (a : Args) (c : Memory) : Prop where
  outside : ∀ q, ¬Writable a q → c q = b q

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = sp e
  live : s.ms = none
  memory : s.mem = mem
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

theorem loaded {mem : Mem} (ha : admitted e m a) (h : At e s i mem)
    (fr : Guard e.cpu.mem.read a mem.read) :
    bytesLoaded (imageBytes (displacement e a)) e.base s.mem := by
  rw [h.memory]
  apply preserveLoaded ha (load := loadBytes ha)
  exact fun q hq => fr.outside q (fun hw => ha.2.dataApart q hw hq)

theorem heightAt (h : s.regs.get .rsp = sp e) :
    (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 8 := by
  rw [h,sp,BitVec.add_comm,BitVec.add_sub_cancel]
  decide

end Lantern.X86_64.BeaconStateCopy
