import LanternProofs.ARM64.NodeEntryServing.Save

namespace Lantern.Proofs.ARM64.NodeEntryServing

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.NodeEntryServing Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

structure Site where
  target : BitVec 64

def child (e : Env) (l : Site) (s : State) : Env :=
  {e with state := s,base := l.target,textBytes := 124,entryOffset := 0,stackBytes := 0,
          prog := .ofWords l.target Lantern.ARM64.NodeServing.words.toList
          mkEvent := mkEvent }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  code : e.prog = Program.ofWords e.base (linkedWords e.base l.target)
  reach : CallReach (e.base+28#64) l.target
  reach2 : CallReach (e.base+60#64) l.target
  name : e.calleeName l.target = "lantern_node_serving"
  fits : Fits l.target.toNat 124
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  apart : ∀ p, image (child e l e.state) p → ¬stack e p ∧ ¬image e p ∧ ¬Within a.out 8 p

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (off : Nat) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.target
  sp : s.sp = addr (frameBase e a)
  x0 : s.readReg64 (argReg 0) = addr a.table
  x1 : s.readReg64 (argReg 1) = addr a.layout
  x2 : s.readReg64 (argReg 2) = addr (a.block+off)
  x3 : s.readReg64 (argReg 3) = addr a.out
  frame : FrameMemory e s.mem.read8 s.mem
  outside : ∀ p, ¬stack e p → ¬Within a.out 8 p → s.mem.read8 p = m p

variable {off : Nat}
open BaseReward (apart_of_not_both_within codeLoaded_of_mem_eq canRead_of_perm_mono canWrite_of_perm_eq)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}
theorem inputEq (v : Admit e m a) (_ent : Entry m a) (pre : Ready e m a l off s) :
    ∀ p, Readable a p → m p = s.mem.read8 p :=
  fun p hp =>
    (pre.outside p (fun u => (v.entry.stackApart p u).2.1 hp) (_ent.apart hp)).symm

theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p ∧ ¬Within a.out 8 p) (v : Admit e m a) (pre : Ready e m a l off s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq loaded (fun i hi => (show s.mem.read8 _ = m _ from (fun ha => pre.outside _ ha.1 ha.2) (apart _ ?_)).trans (v.entry.memory _).symm) pre.frame.perm pre.frame.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem enter (h : Layout e a l) (v : Admit e m a) (ent : Entry m a) (key : off = 72 ∨ off = 216) (p : Ready e m a l off s) :
    Lantern.ARM64.NodeServing.admitted (child e l s) s.mem.read8 (query a off) := by
  have nil (q) (st : stack (child e l s) q) : False := by
    change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at st
    omega
  have load := migrate (ws:=Lantern.ARM64.NodeServing.words.toList) h.loaded rfl h.fits
    (fun q hq => ⟨(h.apart q hq).1,(h.apart q hq).2.2⟩) v p
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,{
    loaded := load
    placed := h.fits
    running := p.run
    pc := by simp [child,p.pc]
    memory := fun _ => rfl
    argCount := v.entry.argCount
    argRegs := ?_
    argFit := childFit ent key v.entry.argFit
    spAligned := ?_
    stackBytes := rfl
    stackRoom := Nat.zero_le _
    stackApart := fun q st => (nil q st).elim
    dataApart := fun q w im => (h.apart q im).2.2 w
    stackPerm := fun q st => (nil q st).elim
    readPerm := fun q rd => p.frame.readPerm q (v.entry.readPerm q (readable key rd))
    writePerm := fun q wr => ⟨p.frame.readPerm q (v.entry.writePerm q wr).1,
      p.frame.writePerm q (v.entry.writePerm q wr).2⟩ }⟩
  · intro i hi
    change i < 4 at hi
    match i with
    | 0 => exact p.x0
    | 1 => exact p.x1
    | 2 => exact p.x2
    | 3 => exact p.x3
    | _ + 4 => omega
  · change s.sp.toNat % 16 = 0
    have := room v
    have := e.state.sp.isLt
    rw [p.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
    exact frameAlign v

end Lantern.Proofs.ARM64.NodeEntryServing
