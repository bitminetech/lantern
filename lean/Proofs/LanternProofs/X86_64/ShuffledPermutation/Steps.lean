import LanternProofs.ShuffledPermutation
import LanternProofs.X86_64.ShuffledPermutation.Program

namespace Lantern.X86_64.ShuffledPermutation

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledPermutation
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev platform := Crypto.X86_64.platformState
abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Env) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p n : Nat) : DataAccess := ⟨true,addr p,n⟩


open Lantern.Reference.ForkDataRoot (Wrote)

def low (e : Env) := (e.cpu.regs.get .rsp).toNat - 176
def buf (e : Env) := low e + 40
def disp (i : Nat) : Nat :=
  if i = 1 ∨ i = 406 ∨ i = 426 ∨ i = 446 then 168 else if i = 2 ∨ i = 405 ∨ i = 425 ∨ i = 445 then 160 else
  if i = 4 ∨ i = 403 ∨ i = 423 ∨ i = 443 then 152 else if i = 6 ∨ i = 401 ∨ i = 421 ∨ i = 441 then 144 else
  if i = 8 ∨ i = 399 ∨ i = 419 ∨ i = 439 then 136 else if i = 10 ∨ i = 397 ∨ i = 417 ∨ i = 437 then 128 else 8
def sp (e : Env) (i : Nat) :=
  if i = 0 ∨ i = 407 ∨ i = 427 ∨ i = 447 then e.cpu.regs.get .rsp else addr (low e + disp i)

def localArea (e : Env) (q : Val) := Within ((e.cpu.regs.get .rsp).toNat-824) 824 q
theorem room (ha : admitted e m a) :
    824 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat+8 ≤ 2^64 := by
  have := ha.2.1.stackFits
  rw [ha.2.2] at this;omega

theorem lowFit (ha : admitted e m a) (hi : i+n ≤ 184) : Fits (low e+i) n := by
  have := room ha
  unfold low Fits;omega

theorem localByte (ha : admitted e m a) (hi : i+n ≤ 176) {q : Val}
    (h : Within (low e+i) n q) : localArea e q := by
  have := room ha
  unfold low localArea Within at *
  omega

theorem lowAddr (ha : admitted e m a) : e.cpu.regs.get .rsp = addr (low e) + 176#64 := by
  have := room ha
  have z : (e.cpu.regs.get .rsp).toNat = low e + 176 := by unfold low;omega
  rw [show 176#64 = addr 176 from rfl,← BitVec.ofNat_add,← z];simp

theorem stackWithin (ha : admitted e m a) (q : Val) :
    stack e q ↔ Within ((e.cpu.regs.get .rsp).toNat-824) 832 q := by
  have := room ha
  have eq : stackLow e = addr ((e.cpu.regs.get .rsp).toNat-824) := by
    have loc : e.cpu.regs.get .rsp = addr ((e.cpu.regs.get .rsp).toNat-824) + addr 824 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel this.1];simp
    rw [stackLow,ha.2.2]
    bv_omega
  rw [stack,ha.2.2,eq,Within,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat-824 < 2^64)]
  omega

theorem inStack (ha : admitted e m a) {q : Val} (h : localArea e q) : stack e q := by
  rw [stackWithin ha]
  unfold localArea Within at *
  omega

theorem childStack (ha : admitted e m a) (hsp : s.regs.get .rsp = addr (low e)) {q : Val}
    (h : stack (tailEnv e s) q) : localArea e q ∧ ¬Within (low e+8) 168 q := by
  have := room ha
  have equal : stackLow (tailEnv e s) = stackLow e := by
    change s.regs.get .rsp + 8 - addr 656 = _
    rw [hsp,stackLow,ha.2.2,lowAddr ha]
    bv_omega
  have sk : stack e q := by
    rw [stack,ha.2.2]
    rw [stack,equal] at h
    exact Nat.lt_of_lt_of_le h (by change 656 ≤ 832;decide)
  rw [stackWithin ha] at sk
  rw [stack,equal,stackLow,ha.2.2] at h
  change (q - (e.cpu.regs.get .rsp + 8 - addr 832)).toNat < 656 at h
  have addrEq : e.cpu.regs.get .rsp + 8 - addr 832 = addr ((e.cpu.regs.get .rsp).toNat-824) := by
    have loc : e.cpu.regs.get .rsp = addr ((e.cpu.regs.get .rsp).toNat-824) + addr 824 := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel this.1];simp
    bv_omega
  rw [addrEq,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : (e.cpu.regs.get .rsp).toNat-824 < 2^64)] at h
  unfold localArea Within low at *
  omega

def Frame (e : Env) (a : Args) (s : Cpu) :=
  ∀ q, ¬Writable a q → ¬localArea e q → s.mem.read q = e.cpu.mem.read q

structure Ready (e : Env) (a : Args) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  slot : s.regs.get .rsp = sp e i
  fp : platform s = platform e.cpu
  df : s.flags.df = false
  frame : Frame e a s

theorem Ready.init (ha : admitted e m a) : Ready e a e.cpu 0 := by
  refine ⟨?_,ha.2.1.live,rfl,rfl,ha.2.1.direction,fun _ _ _ => rfl⟩
  rw [ha.2.1.pc,ha.1.offset,show addr 0 = 0#64 from rfl,BitVec.add_zero]

theorem inText {pr : Preset} (h : Image e pr) (off : Nat) (ho : off < e.textSize) :
    code e (e.base + addr off) := by
  have := h.placed
  unfold Lantern.Proofs.X86_64.Contract.code
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ho

private theorem imgSize : Crypto.X86_64.image.size = 1200 := by decide +kernel
attribute [local irreducible] Crypto.X86_64.image

theorem Frame.loaded (ha : admitted e m a) (r : Frame e a s) :
    bytesLoaded (imageBytes a.preset) (origin e) s.mem ∧ tailLoaded e s.mem := by
  obtain ⟨front,head,sha⟩ := initial ha
  have stable (q : Val) (hq : code e q) := r q (fun hw => ha.2.1.dataApart q hw hq) (fun sk => (ha.2.1.stackApart q (inStack ha sk)).1 hq)
  have gap := ha.1.space
  have size : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  refine ⟨⟨front.1,fun k => ⟨(front.2 k).1,(stable _ ?_).trans (front.2 k).2⟩⟩,
    ⟨head.1,fun k => ⟨(head.2 k).1,(stable _ ?_).trans (head.2 k).2⟩⟩,
    fun k hk => (stable _ ?_).trans (sha k hk)⟩
  · rw [origin,BitVec.add_assoc,show (384#64 : Val) = addr 384 from rfl,← BitVec.ofNat_add]
    apply inText ha.1
    have hi : k.val < 448 := Nat.lt_of_lt_of_eq k.isLt (bodySize a.preset)
    omega
  · apply inText ha.1
    have len : (linkedBytes (callDisp e)).size = 69 := Array.size_ofFn
    exact Nat.lt_of_lt_of_le k.isLt (by rw [len];omega)
  · rw [shaAddress,BitVec.add_assoc,← BitVec.ofNat_add]
    apply inText ha.1
    rw [imgSize] at hk
    omega


theorem Ready.loaded (ha : admitted e m a) (r : Ready e a s i) :
    bytesLoaded (imageBytes a.preset) (origin e) s.mem ∧ tailLoaded e s.mem := r.frame.loaded ha

def shallow (e : Env) (s : Cpu) := (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 832
theorem Ready.shallow (ha : admitted e m a) (h : Ready e a s i) : shallow e s := by
  unfold ShuffledPermutation.shallow
  rw [h.slot,sp]
  split
  · bv_omega
  · have d : disp i ≤ 168 := by unfold disp;split_ifs <;> decide
    have sm : (addr (disp i)).toNat ≤ 168 := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact d
    rw [lowAddr ha,addr,addr,BitVec.ofNat_add]
    unfold addr at sm
    bv_omega

structure Segment (e : Env) (s t : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run e.fetch s l t
  flat : ∀ x ∈ l, isCall x.2 = false ∧ isReturn x.2 = false
  accesses : accessList (obs s l) = xs
  sp : ∀ x ∈ obs s l, shallow e x.1

variable {l l' : Log} {xs ys : List DataAccess}
theorem Segment.observed (h : Segment e s t l xs) (r : Log) :
    obs s (l++r) = obs s l ++ obs t r := by
  rw [obs,List.map_append,observe_append,run_foldl_eq h.run]

theorem Segment.join (x : Segment e s t l xs) (y : Segment e t b l' ys) :
    Segment e s b (l++l') (xs++ys) := by
  refine ⟨x.run.append y.run,fun _ mem => (List.mem_append.mp mem).elim (x.flat _) (y.flat _),?_,?_⟩
  · rw [x.observed,accessList,List.flatMap_append,← x.accesses,← y.accesses]
    rfl
  · rw [x.observed]
    exact fun _ mem => (List.mem_append.mp mem).elim (x.sp _) (y.sp _)

theorem single (ha : admitted e m a) (h : Ready e a s i) (op : Instr)
    (hi : instrAt a.preset i = some op) (bd : i < 448 ∧ i+op.len ≤ 448)
    (flat : isCall op = false ∧ isReturn op = false) (st : t = step op s)
    (data : accessOf op s = xs) : Segment e s t [entry e i op] xs := by
  refine ⟨?_,fun x hx => List.mem_singleton.mp hx ▸ flat,?_,?_⟩
  · unfold entry
    rw [← h.pc,st]
    exact .step h.live (getOp ha.1 (h.loaded ha).1 h.pc hi bd) (.nil _)
  · exact (List.append_nil _).trans data
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.shallow ha

end Lantern.X86_64.ShuffledPermutation
