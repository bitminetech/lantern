import LanternProofs.X86_64.SeenAddBlock.Chunk

namespace Lantern.Proofs.X86_64.SeenAddBlock

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.SeenAddBlock
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 16000
set_option maxHeartbeats 1300000

set_option linter.unusedSimpArgs false
open BaseReward (rsp slot bytesLoaded_of_agree val_sub_toNat_lt run_append run_mono
  readSize_eq_of_agree readSize_q_writeN_self writeN_q_unchanged Trace obs visible Outside Saved keep
  visibleOne step_mov_store_rsp_disp step_call_rel rootBytes images)
variable {e d viewer : Contract.Env} {m n : Lantern.Reference.Memory} {a : Args}
    {l : Site} {s t f g : Cpu}


def callAddr (e : Contract.Env) := rsp e - addr 112
def query (e : Contract.Env) := slot e 72
def output (e : Contract.Env) := slot e 24
def callee (e : Contract.Env) (a : Args) := lookupArgs a (query e) (output e)

structure Ready (e : Contract.Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = l.target
  df : s.flags.df = false
  sp : s.regs.get .rsp = callAddr e
  tablePtr : s.regs.get .rdi = addr (table a)
  key : s.regs.get .rsi = addr (query e)
  dst : s.regs.get .rdx = addr (output e)
  outside : Outside e s.mem
  ret : s.mem.readSize .q (callAddr e) = e.base + 109#64
  data : Query m s.mem.read a (query e) (output e)

theorem transport (h : Layout e a l) (v : Valid e m a) (pre : Ready e m a l s) :
    (child e l s).loaded s.mem := by
  have hl := v.loaded
  rw [h.loaded] at hl
  apply bytesLoaded_of_agree (show bytesLoaded Lantern.X86_64.RootLookup.imageBytes l.target e.cpu.mem from hl.2)
  intro i
  apply pre.outside
  intro st
  apply (h.perm _ ?_).2.2 (v.stackPerm _ st).2
  exact offset_lt (by decide) i.isLt

variable {c : Contract.Env}

theorem sizeBound (h : Layout e a l) (v : Valid e m a) : 112 + 8 ≤ (rsp e).toNat + 8 := by
  rw [← h.bound];exact v.stackFits.1

theorem subStack (h : Layout e a l) (v : Valid e m a) (pre : Ready e m a l c.cpu)
    (lim : 104 + c.bound = 112) (p : Val) (hp : stack c p) :
    stack e p ∧ p.toNat < (rsp e).toNat - 104 := by
  have r := room h v
  have := sizeBound h v
  have eq : stackLow c = rsp e - addr (112) := by
    rw [stackLow,pre.sp,callAddr]
    rw [show c.bound = 8 by omega]
    unfold addr;bv_omega
  unfold stack at hp
  rw [eq,BitVec.toNat_sub,val_sub_toNat_lt (by omega) (by omega)] at hp
  rw [stackIff h v]
  unfold Within
  have := p.isLt
  omega

theorem enter (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (pre : Ready e m a l c.cpu) (lim : 104 + c.bound = 112)
    (base : c.base = l.target) (entry : c.entryOffset = 0) (valid : c.valid)
    (load : c.loaded c.cpu.mem) (auth : c.authority = e.authority)
    (perm : ∀ p, Contract.code c p → e.authority.readable p ∧ e.authority.executable p ∧ ¬e.authority.writable p) :
    Admissible (RootLookup.argsList (callee e a)) (RootLookup.Readable (callee e a)) (Within (output e) 8) c c.cpu.mem.read := by
  have r := room h v
  have sub := subStack (c:=c) h v pre lim
  have sep : ∀ p, stack e p → ¬Contract.code c p :=
    fun p hp q => (perm p q).2.2 (v.stackPerm _ hp).2
  have sp : (c.cpu.regs.get .rsp).toNat = (rsp e).toNat - (104+8) := by
    rw [pre.sp];exact slotNat h v _ (by omega)
  have out (x) (hx : Within (output e) 8 x) : stack e x :=
    slotIn h v 24 (by decide) x hx
  have inp (x) (hx : Within (query e) 48 x) : stack e x := by
    rw [stackIff h v]
    unfold query at hx
    rw [slotNat h v 72 (by decide)] at hx
    unfold Within at *
    omega
  have disj (x) (hx : stack c x) : ¬Within (query e) 48 x ∧ ¬Within (output e) 8 x := by
    have := (sub x hx).2
    unfold query output
    rw [slotNat h v 72 (by decide),slotNat h v 24 (by decide)]
    unfold Within
    omega
  refine {
    valid := valid
    loaded := load
    live := pre.live
    pc := by rw [entry,base,pre.pc];exact (BitVec.add_zero _).symm
    memory := fun _ => rfl
    argCount := by change 3 ≤ 6;decide
    argFit := pre.data.argFit
    argValues := ?_
    direction := pre.df
    aligned := ?_
    stackFits := ?_
    returnCanonical := ?_
    stackApart := fun p hp => ⟨sep p (sub p hp).1,
      fun rd => rd.elim (fun ht => (v.stackApart p (sub p hp).1).2.1 (ent.readTable ht)) (disj p hp).1,
      (disj p hp).2⟩
    dataApart := fun p hp => fun q => (perm p q).2.2 (v.stackPerm _ (out p hp)).2
    codePerm := fun p hp => by rw [auth];exact ⟨(perm p hp).1,(perm p hp).2.1⟩
    stackPerm := fun p hp => by rw [auth];exact v.stackPerm p (sub p hp).1
    readPerm := fun p hp => by rw [auth];exact hp.elim (fun ht => v.readPerm p (ent.readTable ht)) (fun tq => (v.stackPerm p (inp p tq)).1)
    writePerm := fun p hp => by rw [auth];exact v.stackPerm p (out p hp) }
  · intro i hi
    change i < 3 at hi
    match i with
    | 0 => exact pre.tablePtr.trans (show addr (table a) = addr (addr (table a)).toNat by simp only [addr,BitVec.ofNat_toNat,BitVec.setWidth_eq])
    | 1 => exact pre.key
    | 2 => exact pre.dst
    | n + 3 => omega
  · have al : (rsp e).toNat % 16 = 8 := v.aligned
    rw [sp];omega
  · have := sizeBound h v
    rw [sp];omega
  · rw [pre.sp,pre.ret]
    exact bytesLoaded_canonical_at (loadParent h v (mem := e.cpu.mem) (fun _ _ => rfl)) 109
      (by rw [linkedBytes_size];decide)

end Lantern.Proofs.X86_64.SeenAddBlock
