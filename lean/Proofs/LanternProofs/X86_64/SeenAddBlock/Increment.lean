import LanternProofs.X86_64.SeenAddBlock.Store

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


open Lantern.Reference (Memory)

theorem step_inc_reg_q (s : Cpu) (r : GPR) (len : Nat) (hlive : s.ms = none) :
    let s' := X86.step ⟨.un .inc .q (.reg r false), len⟩ s
    s'.ms = none ∧ s'.mem = s.mem ∧ s'.rip = s.rip + BitVec.ofNat 64 len ∧
    s'.flags.df = s.flags.df ∧
    s'.regs.get r = s.regs.get r + 1#64 ∧
    (∀ g, g ≠ r → s'.regs.get g = s.regs.get g) := by
  have hst := step_inc_reg .q r (s := s) (len := len) (by simp [Live, hlive])
  rw [hst]
  refine ⟨hlive, rfl, rfl, rfl, ?_, ?_⟩
  · simp [Value.writeView_q, Flags.addResult, getReg_q]
  · intro g hg; rw [regs_set_ne _ _ _ hg.symm]

theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi]


structure Locals (e : Contract.Env) (m : Memory) (a : Args) (s : Cpu) : Prop where
  caller : s.mem.readSize .q (rsp e) = e.cpu.mem.readSize .q (rsp e)
  payload : s.mem.readSize .q (cell e a 16) = addr (u64At m a.payload)
  slot : s.mem.readSize .q (cell e a 24) = addr (u64At m a.slot)

theorem Locals.same (k : Locals e m a s) (eq : t.mem = s.mem) : Locals e m a t :=
  ⟨by rw [eq,k.caller],by rw [eq,k.payload],by rw [eq,k.slot]⟩

theorem Locals.keep (k : Locals e m a s)
    (eq : ∀ j, j ≤ 112 → t.mem.readSize .q (rsp e - addr j) = s.mem.readSize .q (rsp e - addr j)) :
    Locals e m a t := by
  have ca := eq 0 (by decide)
  simp [addr] at ca
  exact ⟨ca.trans k.caller,(eq 88 (by decide)).trans k.payload,(eq 80 (by decide)).trans k.slot⟩

def vectorBytes (e : Contract.Env) (b : Val) :=
  ((List.range 16).map fun j => b + BitVec.ofNat 64 j).filter
    fun p => !decide (stack e p) && !decide (Contract.code e p)

theorem visibleV {i : Instr} {w : Bool} {b : Val}
    (access : opAccess i s = [⟨w,b,16⟩]) :
    bytesOf e w [(s,i)] = vectorBytes e b := by
  simp only [bytesOf,List.flatMap_cons,List.flatMap_nil,List.append_nil,access]
  cases w <;> rfl

theorem readKey (v : Valid e m a) (ent : Entry m a)
    (stable : Unchanged (stack e) m a s.mem.read) (j : Nat) (hj : j+8 ≤ 32) (al : j%8 = 0) :
    s.mem.readSize .q (addr (a.root+j)) = addr (u64At m (a.root+j)) := by
  have info := ent.key j hj al
  refine Eq.trans ?_ (readSize_q_eq_ofNat_u64At e.cpu.mem m _ v.memory info.fit)
  apply readSize_eq_of_agree
  intro k hk
  have fit := info.fit
  unfold Fits at fit
  have w : Within (a.root+j) 8 (addr (a.root+j)+addr k) := by
    rw [← BitVec.ofNat_add];unfold Within
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];omega
  exact (stable _ (fun hs => (v.stackApart _ hs).2.1 (info.rd _ w))
    (ent.readKey (by unfold Within at *;omega))).trans (v.memory _).symm

def countTrace (e : Contract.Env) :=
  [word e 174 i174,word e 178 i178,word e 182 i182,word e 185 i185,word e 188 i188]

theorem increment (h : Layout e a l) (v : Valid e m a) (ent : Entry m a)
    (c : Cursor e l s 174) (loc : Locals e m a s) (out : Outside e s.mem)
    (miss : found m a = missing) (ok : sufficient m a)
    (cnt : s.regs.get .r8 = addr a.count) (seen : s.regs.get .rdi = addr a.seen)
    (root : s.regs.get .rsi = addr a.root) :
    ∃ t, Cursor e l t 192 ∧ Chunk e viewer s t (countTrace e)
      (visible viewer (addr (a.seen+40))) (visible viewer (addr (countPtr a))) [] ∧
      Locals e m a t ∧ Progress (stack e) m a 0 t.mem.read ∧
      t.regs.get .rax = addr (dest m a) ∧ t.regs.get .rsi = addr a.root := by
  obtain ⟨s178,c178,p174,m178,val178,reg178⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=[]) (x:=i174)
    h v c rfl (by decide) (by simp [sysvCalleeSaved]) (by decide) rfl rfl rfl (step_i174 s c.live)
  have small : a.count < 2^63 := by have := ent.range;omega
  rw [cnt] at val178
  have prod := val178.trans (ValidatorReward.imulPair_q_of_small _ 48 small (by decide))
  have ad : s178.regs.get .rdi + 40#64 = addr (a.seen+40) := by
    rw [reg178 _ (by decide),seen];exact (BitVec.ofNat_add ..).symm
  obtain ⟨s182,c182,p178,m182,val182,reg182⟩ := advance (viewer:=viewer) (d:=.rax)
    (rd:=visible viewer (addr (a.seen+40))) (x:=i178) h v c178 rfl (by decide)
    (by simp [sysvCalleeSaved]) (by decide) (by
      rw [visibleQ (b:=s178.regs.get .rdi + 40#64)
        (by simp [i178,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]),ad]) rfl rfl
    (step_add_reg_mem_q s178 .rax {base:=some .rdi,disp:=40} 4 c178.live rfl)
  have info := ent.header 40 (by decide) (by decide)
  simp [Ea.addr,Ea.offset] at val182
  change s182.regs.get .rax = s178.regs.get .rax + s178.mem.readSize .q (s178.regs.get .rdi + 40#64) at val182
  rw [ad,m178,readOriginal (s:=s) v out _ info.fit info.rd,ent.blocksEq,prod] at val182
  obtain ⟨s185,c185,p182,m185,val185,reg185⟩ := advance (viewer:=viewer) (d:=.rax) (rd:=[]) (x:=i182)
    h v c182 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide) rfl rfl rfl
    (ValidatorReward.step_add_reg_reg_q .rax .rdi 3 s182 c182.live)
  have dst : s185.regs.get .rax = addr (dest m a) := by
    rw [val185,val182,reg182 _ (by decide),reg178 _ (by decide),seen,BitVec.ofNat_mul,← destMiss miss]
    unfold table addr;rw [BitVec.ofNat_add];bv_omega
  obtain ⟨s188,c188,p185,m188,val188,reg188⟩ := advance (viewer:=viewer) (d:=.r8) (rd:=[]) (x:=i185)
    h v c185 rfl (by decide) (by simp [sysvCalleeSaved]) (by decide) rfl rfl rfl
    (step_inc_reg_q s185 .r8 3 c185.live)
  have ad188 : s188.regs.get .rdi + 48#64 = addr (countPtr a) := by
    rw [reg188 _ (by decide),reg185 _ (by decide),reg182 _ (by decide),reg178 _ (by decide),seen]
    exact (BitVec.ofNat_add ..).symm
  have next : s188.regs.get .r8 = addr (a.count+1) := by
    rw [val188,reg185 _ (by decide),reg182 _ (by decide),reg178 _ (by decide),cnt]
    exact (BitVec.ofNat_add ..).symm
  have sstep : X86.step i188 s188 =
      (s188.writeMem .q (addr (countPtr a)) (addr (a.count+1))).setRip (s188.rip+4#64) := by
    have hl : s188.stopped = false := by simp [Cpu.stopped,c188.live]
    rw [← ad188,← next]
    simp [X86.step,i188,hl,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,
      Ea.addr,Ea.offset,getReg_q] <;> rfl
  obtain ⟨t,ct,p188,wr,reg,keep⟩ := writeStep (viewer:=viewer) (i:=i188) h v c188 rfl (by decide)
    (ent.counter miss ok) ent.nextLt sstep
    (by rw [← ad188];simp [i188,opAccess,accessOf,dataAccesses,operandAccess,Ea.addr,Ea.offset]) rfl
  have eq := m188.trans (m185.trans (m182.trans m178))
  have same : Unchanged (stack e) m a s188.mem.read := by
    rw [eq];exact fun q ns _ => (out q ns).trans (v.memory q)
  have all := p174.join (p178.join (p182.join (p185.join p188)))
  simp only [List.nil_append,List.append_nil] at all
  exact ⟨t,ct,all,Locals.keep (t:=t) (loc.same (t:=s188) eq) keep,startMiss miss ok same wr,
    by rw [reg,reg188 _ (by decide),dst],
    by rw [reg,reg188 _ (by decide),reg185 _ (by decide),reg182 _ (by decide),reg178 _ (by decide),root]⟩

end Lantern.Proofs.X86_64.SeenAddBlock
