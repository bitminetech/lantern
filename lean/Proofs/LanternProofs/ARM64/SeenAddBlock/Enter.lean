import LanternProofs.ARM64.SeenAddBlock.Save

namespace Lantern.Proofs.ARM64.SeenAddBlock

open Arm64 Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.SeenAddBlock Lantern.Contract
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false

structure Site where
  target : BitVec 64

def child (e : Env) (l : Site) (s : State) : Env :=
  {e with state := s,base := l.target,textBytes := 116,entryOffset := 0,stackBytes := 0,
          prog := .ofWords l.target Lantern.ARM64.RootLookup.words.toList
          mkEvent := mkEvent }

structure Layout (e : Env) (a : Args) (l : Site) : Prop where
  code : e.prog = Program.ofWords e.base (linkedWords e.base l.target)
  reach : CallReach (e.base+72#64) l.target
  name : e.calleeName l.target = "lantern_seen_find_block"
  fits : Fits l.target.toNat 116
  loaded : (child e l e.state).prog.CodeLoaded e.state.mem
  apart : ∀ p, image (child e l e.state) p → ¬stack e p ∧ ¬image e p


def query (e : Env) (a : Args) := frameBase e a + 48
def output (e : Env) (a : Args) := frameBase e a + 96
def callee (e : Env) (a : Args) := lookupArgs a (query e a) (output e a)

structure Ready (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : State) : Prop where
  run : s.status = .Running
  pc : s.pc = l.target
  sp : s.sp = addr (frameBase e a)
  x0 : s.readReg64 (argReg 0) = addr (table a)
  x1 : s.readReg64 (argReg 1) = addr (query e a)
  x2 : s.readReg64 (argReg 2) = addr (output e a)
  frame : FrameMemory e m s.mem
  data : Query m s.mem.read8 a (query e a) (output e a)

open BaseReward (apart_of_not_both_within codeLoaded_of_mem_eq canRead_of_perm_mono canWrite_of_perm_eq)

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site} {s : State}
theorem migrate {b : BitVec 64} {ws : List (BitVec 32)} {n : Nat}
    (loaded : (Arm64.Program.ofWords b ws).CodeLoaded e.state.mem)
    (len : 4 * ws.length = n) (valid : Fits b.toNat n)
    (apart : ∀ p, Within b.toNat n p → ¬stack e p) (v : Admit e m a) (pre : Ready e m a l s) :
    (Arm64.Program.ofWords b ws).CodeLoaded s.mem := by
  refine codeLoaded_of_mem_eq loaded (fun i hi => (pre.frame.preserved _ (apart _ ?_)).trans (v.entry.memory _).symm) pre.frame.perm pre.frame.lazy
  rw [ofWords_code_length] at hi
  unfold Fits at valid
  change Within b.toNat n (b + BitVec.ofNat 64 i)
  unfold Within
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem enter (ent : Entry m a) (h : Layout e a l) (v : Admit e m a) (p : Ready e m a l s) :
    Lantern.ARM64.RootLookup.admitted (child e l s) s.mem.read8 (callee e a) := by
  have nil (q) (st : stack (child e l s) q) : False := by
    change s.sp.toNat - 0 ≤ q.toNat ∧ q.toNat < s.sp.toNat at st
    omega
  have load := migrate (ws:=Lantern.ARM64.RootLookup.words.toList) h.loaded rfl h.fits
    (fun q hq => (h.apart q hq).1) v p
  have inp (x) (hx : Within (query e a) 48 x) : stack e x := by
    have := room v
    unfold stack
    rw [v.entry.stackBytes]
    unfold query Within at hx
    unfold bound own at *
    omega
  have out (x) (hx : Within (output e a) 8 x) := slotInside v (k:=96) (by decide) x hx
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,{
    loaded := load
    placed := h.fits
    running := p.run
    pc := by simp [child,p.pc]
    memory := fun _ => rfl
    argCount := by change 3 ≤ 8;decide
    argRegs := ?_
    argFit := p.data.argFit
    spAligned := ?_
    stackBytes := rfl
    stackRoom := Nat.zero_le _
    stackApart := fun q st => (nil q st).elim
    dataApart := fun q w im => (h.apart q im).1 (out q w)
    stackPerm := fun q st => (nil q st).elim
    readPerm := fun q rd => p.frame.readPerm q (rd.elim (fun t => v.entry.readPerm q (ent.readTable t)) (fun t => (v.entry.stackPerm q (inp q t)).1))
    writePerm := fun q wr => ⟨p.frame.readPerm q (v.entry.stackPerm q (out q wr)).1,
      p.frame.writePerm q (v.entry.stackPerm q (out q wr)).2⟩ }⟩
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact p.x0.trans (show addr (table a) = addr (addr (table a)).toNat by simp only [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq])
    | 1 => exact p.x1
    | 2 => exact p.x2
    | _ + 3 => omega
  · change s.sp.toNat % 16 = 0
    have := room v
    have := e.state.sp.isLt
    rw [p.sp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : frameBase e a < 2^64)]
    exact frameAlign v

end Lantern.Proofs.ARM64.SeenAddBlock
