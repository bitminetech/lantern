import LanternProofs.X86_64.StoreJustifiedCheckpointState.Scalar
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 240000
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

theorem addrVal {x : Nat} (h : x < 2^64) : (addr x).toNat = x := Nat.mod_eq_of_lt h

private theorem step_vload_dqu {s : Cpu} {len : Nat} (d : XmmReg) (ea : Ea)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vload .dqu d ea, len⟩ s =
      { s with xmm := s.xmm.set d (s.readMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len))),
               rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setXmm, Cpu.setRip, Op.lockIllegal, Op.anyLocked,
    Op.lockable, VMovKind.aligned]

private theorem step_vstore_dqu {s : Cpu} {len : Nat} (ea : Ea) (r : XmmReg)
    (h : Live s) (hl : ea.lock = false) :
    X86.step ⟨.vstore .dqu ea r, len⟩ s =
      { (s.writeMem128 (ea.addr s (s.rip + BitVec.ofNat 64 len)) (s.getXmm r)) with
        rip := s.rip + BitVec.ofNat 64 len } := by
  simp [X86.step, Cpu.stopped, h, hl, Cpu.setRip, Op.lockIllegal, Op.anyLocked, Op.lockable,
    VMovKind.aligned]

private theorem xmm_lo64 (a b : BitVec 64) :
    ((a.setWidth 128 <<< 64 ||| b.setWidth 128).setWidth 64) = b := by
  ext i hi; simp

private theorem xmm_hi64 (a b : BitVec 64) :
    (((a.setWidth 128 <<< 64 ||| b.setWidth 128) >>> 64).setWidth 64) = a := by
  ext i hi
  simp [show 64 + i < 128 by omega, show ¬(64 + i < 64) by omega, hi, Nat.add_sub_cancel_left]


theorem above (a b : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  simp only [Cc.eval,Flags.sub,Flags.subCF,uval_q,Flags.fromResult,Value.isZero,
    Flags.subResult,trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

theorem carry (x y : Val) (f : Flags) :
    Cc.eval .b (Flags.add .q x y f) = decide (2^64 ≤ x.toNat + y.toNat) := by
  simp [Cc.eval,Flags.add,Flags.addCF,Size.bits,uval_q]

theorem byteNonzero (m : Mem) (p : Nat) (f : Flags) :
    Cc.eval .ne (Flags.sub .b (m.readSize .b (addr p)) 0 f) =
      decide ((byteAt m.read p).toNat ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc,
    Mem.readSize,Size.bytes,Mem.readN,byteAt,show Size.b.mask = 255 from rfl]
  generalize m.read (addr p) = x
  revert x
  decide

theorem epochShift (a : Args) :
    addr a.slot.toNat >>> (if a.preset = .mainnet then 5 else 3 : Nat) = addr (now a) := by
  rw [epoch_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,addrVal (UInt64.toNat_lt _),
    addrVal (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (UInt64.toNat_lt _))]

theorem keepBits (a : Args) (i : Nat) :
    addr (a.flags i).toNat &&& 26 = addr (keep a i) := by
  unfold keep addr
  rw [BitVec.ofNat_and]; rfl

theorem flagBits (a : Args) (h : i < a.size) :
    addr (keep a i) ||| 4 ||| addr (mark a i) = addr (newFlags a i) := by
  simp only [newFlags,h,ite_true]
  unfold addr
  rw [BitVec.ofNat_or,BitVec.ofNat_or]; rfl

theorem storeWord {p v : Nat} {mem : Mem} (g : Grant a true p 8) (small : v < 2^64) :
    Put mem.read (mem.writeSize .q (addr p) (addr v)).read p v :=
  ⟨(readLE_write8 mem p (addr v) g.fit).trans (addrVal small),
    writeSize_q_unchanged mem p (addr v) g.fit⟩

def pair (a : Args) (j : Nat) : BitVec 128 :=
  (addr (a.checkpoint (j+1)).toNat).setWidth 128 <<< 64 |||
    (addr (a.checkpoint j).toNat).setWidth 128

theorem readPair {mem : Mem} (he : Entry m a)
    (fr : Frame m a mem.read) (h : s.mem = mem) (j : Nat) (hj : j+1 < 5) :
    s.readMem128 (addr (a.store+24+8*j)) = pair a j := by
  have step8 : addr (a.store+24+8*j) + 8 = addr (a.store+24+8*(j+1)) := by
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (BitVec.ofNat_add (a.store+24+8*j) 8).symm
  simp only [Cpu.readMem128,Cpu.readMem,h,step8,pair]
  rw [readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (he.grantSrc hj).fit,
      readSize_q_eq_ofNat_u64At _ _ _ (fun _ => rfl) (he.grantSrc (i := j) (by omega)).fit,
      fr.source he hj,fr.source he (j := j) (by omega)]

theorem i68Write {mem : Mem} (h : At e s i mem) (hb : b = step i68 s) :
    At e b (i+4) mem ∧ b.regs = s.regs ∧
    b.getXmm .x0 = s.readMem128 (s.regs.get .rcx) ∧ b.getXmm .x1 = s.getXmm .x1 := by
  rw [hb,i68,step_vload_dqu .x0 _ h.live rfl]
  simp [Ea.addr,Ea.offset]
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem i69Write {mem : Mem} (h : At e s i mem) (hb : b = step i69 s) :
    At e b (i+5) mem ∧ b.regs = s.regs ∧
    b.getXmm .x1 = s.readMem128 (s.regs.get .rcx + 16) ∧ b.getXmm .x0 = s.getXmm .x0 := by
  rw [hb,i69,step_vload_dqu .x1 _ h.live rfl]
  simp [Ea.addr,Ea.offset]
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨⟨pc,h.sp,h.live,h.memory,h.fp,h.df⟩,rfl,rfl⟩

theorem i70Write {mem : Mem} (h : At e s i mem) (hb : b = step i70 s)
    (hx : s.getXmm .x0 = pair a 0) (ha : (s.regs.get .rax) = addr (a.store+216+8*0)) :
    At e b (i+4) ((mem.writeSize .q (addr (a.store+216+8*0)) (addr (a.checkpoint 0).toNat)).writeSize .q
      (addr (a.store+216+8*1)) (addr (a.checkpoint 1).toNat)) ∧
    b.regs = s.regs ∧ b.getXmm .x1 = s.getXmm .x1 := by
  rw [hb,i70,step_vstore_dqu _ .x0 h.live rfl]
  have pc : s.rip + addr 4 = e.base + addr (i+4) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have add8 : addr (a.store+216+8*0) + 8 = addr (a.store+216+8*1) :=
    (BitVec.ofNat_add (a.store+216+8*0) 8).symm
  refine ⟨⟨pc,h.sp,h.live,?_,h.fp,h.df⟩,rfl,rfl⟩
  have loc : Ea.addr { base := some .rax } s (s.rip + BitVec.ofNat 64 4) = addr (a.store+216+8*0) := by
    simpa [Ea.addr,Ea.offset] using ha
  rw [loc]
  simp only [Cpu.writeMem128,Cpu.writeMem,h.memory,hx,pair,xmm_lo64,xmm_hi64,add8]
  <;> rfl

theorem i71Write {mem : Mem} (h : At e s i mem) (hb : b = step i71 s)
    (hx : s.getXmm .x1 = pair a 2) (ha : (s.regs.get .rax + 16) = addr (a.store+216+8*2)) :
    At e b (i+5) ((mem.writeSize .q (addr (a.store+216+8*2)) (addr (a.checkpoint 2).toNat)).writeSize .q
      (addr (a.store+216+8*3)) (addr (a.checkpoint 3).toNat)) ∧
    b.regs = s.regs ∧ b.getXmm .x1 = s.getXmm .x1 := by
  rw [hb,i71,step_vstore_dqu _ .x1 h.live rfl]
  have pc : s.rip + addr 5 = e.base + addr (i+5) := by rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
  have add8 : addr (a.store+216+8*2) + 8 = addr (a.store+216+8*3) :=
    (BitVec.ofNat_add (a.store+216+8*2) 8).symm
  refine ⟨⟨pc,h.sp,h.live,?_,h.fp,h.df⟩,rfl,rfl⟩
  have loc : Ea.addr { base := some .rax, disp := 16 } s (s.rip + BitVec.ofNat 64 5) = addr (a.store+216+8*2) := by
    simpa [Ea.addr,Ea.offset] using ha
  rw [loc]
  simp only [Cpu.writeMem128,Cpu.writeMem,h.memory,hx,pair,xmm_lo64,xmm_hi64,add8]
  <;> rfl


end Lantern.X86_64.StoreJustifiedCheckpointState
