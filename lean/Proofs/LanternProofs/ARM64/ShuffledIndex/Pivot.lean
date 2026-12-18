import LanternProofs.ARM64.ShuffledIndex.Resume

namespace Lantern.ARM64.ShuffledIndex

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep conditionLo subC subZ addRegStep subRegStep retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000

open Lantern.Proofs.ARM64.lantern_sha256_short
  (linkedWords linkedArr linkedWords_length shaAddress shaOffset mkEvent fixEnv)
variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s t : State}
  {i p k n : Nat}

open Lantern.ARM64.ForkDataRoot (Stable platform field store)
open Lantern.Reference.ForkDataRoot (Wrote)


variable {x j k' : Nat}

theorem subAddr {a b : Nat} (h : b ≤ a) : addr a - addr b = addr (a-b) := by
  have eq : addr a = addr (a-b) + addr b := by rw [← BitVec.ofNat_add,Nat.sub_add_cancel h]
  rw [eq,BitVec.add_sub_cancel]

theorem Round.carry (h : Round e m a s i x j) (hr : Ready e k t)
    (mem : t.mem = s.mem) (regs : ∀ b, b = 19 ∨ b = 20 ∨ b = 22 ∨ b = 23 → get t b = get s b) :
    Round e m a t k x j :=
  ⟨⟨hr,(regs 23 (by decide)).trans h.output,(regs 19 (by decide)).trans h.idx,
      (regs 20 (by decide)).trans h.count,by rw [mem];exact h.regs,by rw [mem];exact h.mem⟩,
    (regs 22 (by decide)).trans h.number,by rw [mem];exact h.seed⟩

theorem Round.write (h : Round e m a s i x j) (ha : admitted e m a)
    (hi : i < 75) {op : Instr} (code : (ops a.preset)[i]! = op)
    (nr : isReturn op = false) (nc : isCall op = false)
    (d : Nat) (small : d < 18 ∨ d = 21 ∨ d = 24) (v : BitVec 64)
    (cpu : e.prog.evalInst op s = (put s d v).advancePC)
    (kind : List DataAccess) (obs : mkEvent op s = ev e i kind) :
    ∃ t, Round e m a t (i+1) x j ∧ Segment e s t [ev e i kind] ∧ get t d = v ∧
      (∀ b, b < 31 → b ≠ d → get t b = get s b) ∧ t.mem = s.mem := by
  obtain ⟨t,ht,walk,eq,regs,mem⟩ := register ha h.toReady hi code nr nc d (by omega) v cpu kind obs
  exact ⟨_,h.carry ht mem (fun k hk => regs k (by omega) (by omega)),walk,eq,regs,mem⟩

def pivotEvents (e : Env) :=
  [ev e 30 (rd (low e+136) 8),ev e 31,ev e 32,ev e 33,ev e 34]

theorem reducePivot (ha : admitted e m a) (h : Round e m a s 30 x j)
    (cnt : u64At m a.count = n) (lt : x < n) (bound : n ≤ 2^40)
    (digest : u64At s.mem.read8 (low e+136) % n = p) :
    ∃ t, Round e m a t 35 x j ∧ Segment e s t (pivotEvents e) ∧ get t 21 = addr (p+n-x) := by
  let v := s.mem.read64 (addr (low e+136))
  have loc : s.sp+136#64 = addr (low e+136) := by rw [h.sp];exact (BitVec.ofNat_add _ 136).symm
  have ld : e.prog.evalInst (.ldr .W64 .X64 false (r 9) (.Offset .sp 136)) s = (put s 9 v).advancePC := by
    have hc : checkAddrSPAligned s (.Offset .sp 136) = true := h.toReady.alignedSP ha
    have hev : evalAddrMode s (.Offset .sp 136) = (s.sp+136#64, none) := rfl
    have perm := canGet ha h.stable (i := 136) (by decide)
    simp only [Program.evalInst,execInstWithSvc,execLdr,hc,Bool.not_true,Bool.false_eq_true,
      ↓reduceIte,hev,MemWidth.bytes,loc,perm,Arm64.Memory.readSized,State.writeReg]
    rfl
  obtain ⟨s31,h31,p30,x30,r30,m30⟩ := h.write ha (by decide)
    (op := .ldr .W64 .X64 false (r 9) (.Offset .sp 136)) rfl rfl rfl 9 (by decide) _ ld
    (rd (low e+136) 8) (Event.mk.injEq .. |>.mpr ⟨h.pc,h.sp,congrArg (fun p => [DataAccess.mk false p 8]) loc,rfl⟩)
  have nz : addr n ≠ 0#64 := by
    intro eq
    have := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)] at this
    change n = 0 at this
    omega
  obtain ⟨s32,h32,p31,x31,r31,m31⟩ := h31.write ha (by decide)
    (op := .dataProc2 .W64 .UDIV (r 10) (r 9) (r 20)) rfl rfl rfl 10 (by decide) (v / addr n) (by
      change (put s31 10 (if get s31 20 == 0#64 then 0#64 else get s31 9 / get s31 20)).advancePC = _
      rw [x30,h31.count,cnt,beq_eq_false_iff_ne.mpr nz,ite_eq_right (by decide)])
    [] (Event.mk.injEq .. |>.mpr ⟨h31.pc,h31.sp,rfl,rfl⟩)
  have vp : v.toNat % n = p := by
    rw [show v.toNat = u64At s.mem.read8 (low e+136) from read64_toNat_eq_u64At _ _ (fun _ => rfl) _]
    exact digest
  obtain ⟨s33,h33,p32,x32,r32,m32⟩ := h32.write ha (by decide)
    (op := .dataProc3 .W64 .MSUB (r 9) (r 10) (r 20) (r 9)) rfl rfl rfl 9 (by decide) (addr p) (by
      change (put s32 9 (get s32 9 - get s32 10 * get s32 20)).advancePC = _
      rw [r31 9 (by decide) (by decide),x30,x31,h32.count,cnt,modWord (by omega : n < 2^64),vp])
    [] (Event.mk.injEq .. |>.mpr ⟨h32.pc,h32.sp,rfl,rfl⟩)
  obtain ⟨s34,h34,p33,x33,r33,m33⟩ := h33.write ha (by decide)
    (op := regOp .ADD (r 21) (r 9) (r 20)) rfl rfl rfl 21 (by decide) (addr (p+n)) (by
      rw [addRegStep,x32,h33.count,cnt,← BitVec.ofNat_add])
    [] (Event.mk.injEq .. |>.mpr ⟨h33.pc,h33.sp,rfl,rfl⟩)
  obtain ⟨t,ht,p34,x34,_,_⟩ := h34.write ha (by decide)
    (op := regOp .SUB (r 21) (r 21) (r 19)) rfl rfl rfl 21 (by decide) (addr (p+n-x)) (by
      rw [subRegStep,x33,h34.idx,subAddr (by omega)])
    [] (Event.mk.injEq .. |>.mpr ⟨h34.pc,h34.sp,rfl,rfl⟩)
  exact ⟨_,ht,(((p30.join p31).join p32).join p33).join p34,x34⟩

end Lantern.ARM64.ShuffledIndex
