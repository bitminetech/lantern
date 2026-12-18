import LanternProofs.X86_64.StateCacheSize.Program
namespace Lantern.X86_64.StateCacheSize

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StateCacheSize Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

open Lantern.Proofs.X86_64.BalanceChurn
  (bytesLoaded_of_agree readSize_q_writeN_self run_mono step_call_rel run_append closes_call_compose)

theorem addrSlot (e : Env) (n j : Nat) (hb : e.bound = 128) (hn : n ≤ 120) (hj : j < 8) :
    stack e (slot e n + addr j) := by
  unfold stack stackLow slot
  rw [hb]
  change (sp e - addr n + addr j - (sp e + 8 - 128)).toNat < 128
  have hn' : (addr n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hj' : (addr j).toNat = j := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  bv_omega

theorem pcStart {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    e.cpu.rip = e.base := by simpa [h.1.offset] using h.2.pc

theorem loadBytes {e : Env} {a : Args} {m : Memory} (h : admitted e m a) :
    bytesLoaded (imageBytes (displacement e a)) e.base e.cpu.mem := by
  rw [← h.1.loaded]; exact h.2.loaded

theorem stackAway {e : Env} {a : Args} {m : Memory} (ha : admitted e m a)
    (n : Nat) (hn : n ≤ 88) (q : Val) (hq : ¬stack e q) :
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

theorem heightAt {n : Nat} (hs : s.regs.get .rsp = slot e n) (hn : n ≤ 88) :
    (e.cpu.regs.get .rsp+8-s.regs.get .rsp).toNat ≤ 128 := by
  rw [hs]
  change (sp e + 8 - slot e n).toNat ≤ 128
  rw [stackHeight e n hn]; omega

structure At (e : Env) (s : Cpu) (off : Nat) (mem : Mem) : Prop where
  pc : s.rip = e.base + addr off
  sp : s.regs.get .rsp = slot e 24
  live : s.ms = none
  memory : s.mem = mem
  fp : floatingState s = floatingState e.cpu
  df : s.flags.df = e.cpu.flags.df

def nested (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, base := target e, textSize := SrLayout.imageBytes.size,
           entryOffset := 0, bound := 96, valid := True,
           fetch := fetchAt SrLayout.imageBytes SrLayout.instrAt (target e),
           loaded := bytesLoaded SrLayout.imageBytes (target e) }

def view (e : Env) := nested e {e.cpu with regs := e.cpu.regs.set .rsp (slot e 32)}

theorem viewSp : (view e).cpu.regs.get .rsp = slot e 32 := Regs.get_set_same e.cpu.regs .rsp (slot e 32)

theorem fetchChild (ha : admitted e m a) (u t : Cpu) (op : Instr)
    (hit : (nested e u).fetch t = some op) : e.fetch t = some op := by
  have inside : innerCode e t.rip := by
    change fetchAt _ _ _ _ = _ at hit
    unfold fetchAt at hit
    dsimp only at hit
    split at hit
    next i hi =>
      split at hit
      next fit =>
        have pos : 0 < i.len := by
          have all : ∀ x ∈ SrLayout.program, 0 < x.2.1.len := by decide
          unfold SrLayout.instrAt at hi
          cases eq : SrLayout.program.find? (·.1 == (t.rip-target e).toNat) with
          | none => rw [eq] at hi;contradiction
          | some v =>
            rw [eq,Option.map_some] at hi
            rw [← Option.some.inj hi]
            exact all v (List.mem_of_find?_eq_some eq)
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right pos) fit.1
      next => contradiction
    next => contradiction
  have absent : ¬ (t.rip - e.base).toNat < (imageBytes (displacement e a)).size := by
    change (t.rip - (e.base-272#64)).toNat < 261 at inside
    rw [bodySize];bv_omega
  rw [ha.1.fetch,linkedFetch,ite_eq_right absent]
  exact hit

theorem childStack {s : Cpu} (ha : admitted e m a)
    (rsp : s.regs.get .rsp = slot e 32) {q} (hq : stack (nested e s) q) :
    stack e q ∧ ∀ j < 8, q ≠ sp e + addr j := by
  change (q - (s.regs.get .rsp + 8#64 - 96#64)).toNat < 96 at hq
  rw [rsp] at hq
  unfold slot at hq
  constructor
  · unfold stack stackLow
    rw [ha.1.bound]
    change (q - (sp e + 8#64 - 128#64)).toNat < 128
    bv_omega
  · intro j hj
    have : (addr j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    bv_omega

theorem innerLoaded (ha : admitted e m a) {mem : Mem} (h : ∀ q, ¬stack e q → mem.read q = e.cpu.mem.read q) :
    bytesLoaded SrLayout.imageBytes (target e) mem := by
  apply bytesLoaded_of_agree ha.1.sub
  intro k
  have inside : innerCode e (target e + addr k.val) := by
    have small : k.val < 261 := k.isLt
    unfold innerCode
    rw [BitVec.add_comm, BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact k.isLt
  exact h _ (ha.1.apart _ inside).1

theorem slotNat (ha : admitted e m a) : (slot e 32).toNat + 32 = (sp e).toNat := by
  have := ha.2.stackFits.1
  rw [ha.1.bound] at this
  change ((e.cpu.regs.get .rsp)-32#64).toNat + 32 = (e.cpu.regs.get .rsp).toNat
  bv_omega

theorem childValid (ha : admitted e m a) (he : Entry m a)
    (fr : ∀ q, ¬stack e q → s.mem.read q = e.cpu.mem.read q)
    (live : s.ms = none) (pc : s.rip = target e) (df : s.flags.df = false)
    (rsp : s.regs.get .rsp = slot e 32) (ra : s.mem.readSize .q (slot e 32) = e.base+addr 21)
    (idx : s.regs.get .rdi = addr a.validators) (ptr : s.regs.get .rsi = addr a.table)
    (out : s.regs.get .rdx = addr a.size) (zero : s.regs.get .rcx = 0) :
    SrLayout.admitted (nested e s) s.mem.read a.plan := by
  have slotEq := slotNat ha
  have align := ha.2.aligned
  have low : 128 ≤ (sp e).toNat + 8 := ha.1.bound ▸ ha.2.stackFits.1
  have room := ha.2.stackFits.2
  change (sp e).toNat % 16 = 8 at align
  change (sp e).toNat + 8 ≤ 2^64 at room
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,True.intro,innerLoaded ha fr,live,?_,fun _ => rfl,
    by change 4 ≤ 6;decide,?_,?_,df,?_,?_,?_,?_,?_,ha.1.perm,?_,?_,?_⟩
  · change s.rip = target e + 0#64;rw [pc,BitVec.add_zero]
  · intro n hn
    change n ∈ Lantern.Reference.SrLayout.argsList a.plan at hn
    simp only [Lantern.Reference.SrLayout.argsList,List.mem_cons,List.not_mem_nil,or_false] at hn
    have i := he.countFit
    have o := he.sizeFit
    have t := he.tableFit
    have pos : 0 < Lantern.Reference.SrLayout.header a.plan.rows := by
      unfold Lantern.Reference.SrLayout.header;omega
    have z : a.plan.trees = 0 := rfl
    unfold Fits at i o t
    omega
  · intro j hj
    change j < 4 at hj
    match j with
    | 0 => exact idx
    | 1 => exact ptr
    | 2 => exact out
    | 3 => exact zero
  · change (s.regs.get .rsp).toNat % 16 = 8
    rw [rsp];omega
  · change 96 ≤ (s.regs.get .rsp).toNat+8 ∧ (s.regs.get .rsp).toNat+8 ≤ 2^64
    rw [rsp];omega
  · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [rsp,ra];exact ((loadBytes ha).2 ⟨21,by rw [bodySize]; decide⟩).1
  · intro q hq
    have st := (childStack ha rsp hq).1
    exact ⟨fun h => (ha.1.apart _ h).1 st,(ha.2.stackApart q st).2.1,
      fun hw => (ha.2.stackApart q st).2.2 (writable.mp hw)⟩
  · exact fun q hw h => (ha.1.apart q h).2 (writable.mp hw)
  · exact fun q h => ha.2.stackPerm q (childStack ha rsp h).1
  · exact ha.2.readPerm
  · exact fun q hw => ha.2.writePerm q (writable.mp hw)

end Lantern.X86_64.StateCacheSize
