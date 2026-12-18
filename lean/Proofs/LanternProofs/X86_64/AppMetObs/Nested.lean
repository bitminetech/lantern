import LanternProofs.X86_64.AppMetObs.Program
namespace Lantern.X86_64.AppMetObs

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppMetObs Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

open Lantern.Proofs.X86_64.lantern_metrics_observe
  (linkedCode instructions Placement path footprint pathPublic footprintPublic pathNoCalls
   pathCloses pathLength chosenPublic replay footprintPermitted)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

theorem addrSlot (e : Env) (n j : Nat) (hb : e.bound = 24) (hn : n ≤ 16) (hj : j < 8) :
    stack e (slot e n + addr j) := by
  unfold stack stackLow slot
  rw [hb]
  change (sp e - addr n + addr j - (sp e + 8 - 24)).toNat < 24
  have hn' : (addr n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj' : (addr j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.offset] using h.2.pc

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (imageBytes (displacement e a)) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem stackAway {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 16) (q : Val) (hq : ¬stack e q) :
    ∀ j < 8, q ≠ slot e n + addr j := by
  intro j hj h
  exact hq (h ▸ addrSlot e n j ha.1.bound (by omega) hj)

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

theorem heightAt {n : Nat} (hs : s.regs.get .rsp = slot e n) (hn : n ≤ 16) :
    (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 24 := by
  rw [hs]
  change (sp e + 8 - slot e n).toNat ≤ 24
  rw [stackHeight e n (by omega)]; omega

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e 8
  live : s.ms = none
  memory : s.mem = mem
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

def nested (e : Env) (a : Args) (s : Cpu) : Env :=
  { e with cpu := s, base := a.target, textSize := 75,
           entryOffset := 0, bound := 8, valid := True,
           fetch := fetchAt (linkedCode a.target a.plan) (instructions a.target a.plan) a.target,
           loaded := bytesLoaded (linkedCode a.target a.plan) a.target }

def view (e : Env) (a : Args) := nested e a {e.cpu with regs := e.cpu.regs.set .rsp (slot e 16)}

theorem viewSp : (view e a).cpu.regs.get .rsp = slot e 16 := Regs.get_set_same e.cpu.regs .rsp (slot e 16)

theorem fetchInside {s t : Cpu} {op : Instr}
    (hit : (nested e a s).fetch t = some op) : innerCode a t.rip := by
  change fetchAt (linkedCode a.target a.plan) (instructions a.target a.plan) a.target t = _ at hit
  unfold fetchAt at hit
  dsimp only at hit
  split at hit
  next i hi =>
    split at hit
    next fit =>
      have pos : 0 < i.len := by
        unfold instructions Lantern.Proofs.X86_64.lantern_metrics_observe.instrAt at hi
        split at hi <;> cases hi <;> first | decide | (change 0 < 7; decide)
      have len := fit.1
      rw [Lantern.Proofs.X86_64.lantern_metrics_observe.linkedCode_size] at len
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) len
    next => contradiction
  next => contradiction

theorem fetchChild (ha : admitted e m a) (u t : Cpu) (op : Instr)
    (hit : (nested e a u).fetch t = some op) : e.fetch t = some op := by
  have absent := ha.1.separate t.rip (fetchInside hit)
  unfold code at absent
  rw [ha.1.size] at absent
  rw [ha.1.fetch,linkedFetch,ite_eq_right absent]
  exact hit

theorem childStack {s : Cpu} (ha : admitted e m a)
    (rsp : s.regs.get .rsp = slot e 16) {q} (hq : stack (nested e a s) q) :
    stack e q ∧ ∀ j < 8, q ≠ sp e + addr j := by
  change (q - (s.regs.get .rsp + 8#64 - 8#64)).toNat < 8 at hq
  rw [rsp] at hq
  unfold slot at hq
  constructor
  · unfold stack stackLow
    rw [ha.1.bound]
    change (q - (sp e + 8#64 - 24#64)).toNat < 24
    bv_omega
  · intro j hj
    have : (addr j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    bv_omega

theorem innerLoaded (ha : admitted e m a) {mem : Mem} (h : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q) :
    bytesLoaded (linkedCode a.target a.plan) a.target mem := by
  apply bytesLoaded_of_agree ha.1.sub
  intro k
  have inside : innerCode a (a.target + addr k.val) := by
    have small : k.val < 75 := by simpa [Lantern.Proofs.X86_64.lantern_metrics_observe.linkedCode_size] using k.isLt
    unfold innerCode
    rw [BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact small
  exact h _ (ha.1.apart _ inside).1

theorem slotNat (ha : admitted e m a) : (slot e 16).toNat + 16 = (sp e).toNat := by
  have := ha.2.stackFits.1
  rw [ha.1.bound] at this
  change ((e.cpu.regs.get .rsp)-16#64).toNat + 16 = (e.cpu.regs.get .rsp).toNat
  bv_omega

theorem childValid (ha : admitted e m a) (_he : Entry m a)
    (fr : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    (live : s.ms = none) (pc : s.rip = a.target) (df : s.flags.df = false)
    (rsp : s.regs.get .rsp = slot e 16) (ra : s.mem.readSize .q (slot e 16) = e.base+addr 9)
    (idx : s.regs.get .rdi = addr a.plan.histogram) (ptr : s.regs.get .rsi = addr a.plan.selector)
    (out : s.regs.get .rdx = addr a.plan.value) :
    Lantern.Proofs.X86_64.lantern_metrics_observe.admitted (nested e a s) s.mem.read a.plan := by
  have slotEq := slotNat ha
  have align := ha.2.aligned
  have low : 24 ≤ (sp e).toNat + 8 := ha.1.bound ▸ ha.2.stackFits.1
  have room := ha.2.stackFits.2
  unfold sp at slotEq low
  constructor
  · refine ⟨ha.1.variant,rfl,rfl,rfl,ha.1.placement,?_,?_,?_,ha.1.tables⟩
    · exact congrArg (fun v => bytesLoaded (linkedCode v a.plan) v)
        (show a.target = (nested e a s).base from rfl)
    · exact congrArg (fun v => fetchAt (linkedCode v a.plan) (instructions v a.plan) v)
        (show a.target = (nested e a s).base from rfl)
    intro p hp
    exact ha.1.canonicalData p (hp.imp_right (fun h => (childStack ha rsp h).1))
  refine ⟨True.intro,?_,live,?_,fun _ => rfl,
    by change 3 ≤ 6;decide,ha.2.argFit,?_,df,?_,?_,?_,?_,?_,ha.1.perm,?_,ha.2.readPerm,ha.2.writePerm⟩
  · change bytesLoaded (linkedCode a.target a.plan) a.target s.mem
    exact innerLoaded ha fr
  · change s.rip = a.target + 0#64;rw [pc,BitVec.add_zero]
  · intro j hj
    change j < 3 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [rsp];omega
  · change 8 ≤ (s.regs.get .rsp).toNat+8 ∧ (s.regs.get .rsp).toNat+8 ≤ 2^64
    rw [rsp];omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [rsp,ra];exact ((loadBytes ha).2 ⟨9,by rw [bodySize]; decide⟩).1
  · intro q hq
    have st := (childStack ha rsp hq).1
    exact ⟨fun h => (ha.1.apart _ h).1 st,(ha.2.stackApart q st).2⟩
  · exact fun q hw h => (ha.1.apart q h).2 hw
  · exact fun q h => ha.2.stackPerm q (childStack ha rsp h).1

end Lantern.X86_64.AppMetObs
