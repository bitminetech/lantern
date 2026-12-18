import LanternProofs.X86_64.ForkDataRoot.Program

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}

abbrev platform := Crypto.X86_64.platformState
abbrev obs (s : Cpu) (l : Log) := observe s (l.map Prod.snd)
abbrev entry (e : Env) (i : Nat) (op : Instr) := (origin e + addr i,op)
abbrev rd (p n : Nat) : DataAccess := ⟨false,addr p,n⟩
abbrev wr (p : Nat) : DataAccess := ⟨true,addr p,8⟩

structure Ready (e : Env) (a : Args) (s : Cpu) (i : Nat) : Prop where
  pc : s.rip = origin e + addr i
  live : s.ms = none
  sp : s.regs.get .rsp = e.cpu.regs.get .rsp
  fp : platform s = platform e.cpu
  df : s.flags.df = false
  regs : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → s.regs.get g = e.cpu.regs.get g
  frame : ∀ q, ¬Writable a q → s.mem.read q = e.cpu.mem.read q

theorem Ready.init (ha : admitted e m a) : Ready e a e.cpu 0 := by
  refine ⟨?_,ha.2.1.live,rfl,rfl,ha.2.1.direction,fun _ _ _ _ _ => rfl,fun _ _ => rfl⟩
  rw [ha.2.1.pc,ha.1.offset,show addr 0 = 0#64 from rfl,BitVec.add_zero]

theorem inText (h : Image e) (off : Nat) (ho : off < e.textSize) :
    code e (e.base + addr off) := by
  have := h.placed
  unfold Lantern.Proofs.X86_64.Contract.code
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ho

private theorem imgSize : Crypto.X86_64.image.size = 1200 := by decide +kernel
attribute [local irreducible] Crypto.X86_64.image

theorem Ready.loaded (ha : admitted e m a) (r : Ready e a s i) :
    bytesLoaded imageBytes (origin e) s.mem ∧ tailLoaded e s.mem := by
  obtain ⟨front,head,sha⟩ := initial ha
  have stable (q : Val) (hq : code e q) := r.frame q (fun hw => ha.2.1.dataApart q hw hq)
  have gap := ha.1.space
  have size : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  refine ⟨⟨front.1,fun k => ⟨(front.2 k).1,(stable _ ?_).trans (front.2 k).2⟩⟩,
    ⟨head.1,fun k => ⟨(head.2 k).1,(stable _ ?_).trans (head.2 k).2⟩⟩,
    fun k hk => (stable _ ?_).trans (sha k hk)⟩
  · rw [origin,BitVec.add_assoc,show (80#64 : Val) = addr 80 from rfl,← BitVec.ofNat_add]
    apply inText ha.1
    have hi : k.val < 91 := k.isLt
    omega
  · apply inText ha.1
    have len : (linkedBytes (callDisp e)).size = 70 := Array.size_ofFn
    exact Nat.lt_of_lt_of_le k.isLt (by rw [len];omega)
  · rw [shaAddress,BitVec.add_assoc,← BitVec.ofNat_add]
    apply inText ha.1
    rw [imgSize] at hk
    omega

structure Segment (e : Env) (s t : Cpu) (l : Log) (xs : List DataAccess) : Prop where
  run : Run e.fetch s l t
  flat : ∀ x ∈ l, isCall x.2 = false ∧ isReturn x.2 = false
  accesses : accessList (obs s l) = xs
  sp : ∀ x ∈ obs s l, x.1.regs.get .rsp = e.cpu.regs.get .rsp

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
    (hi : instrAt i = some op) (bd : i < 91 ∧ i+op.len ≤ 91)
    (flat : isCall op = false ∧ isReturn op = false) (st : t = step op s)
    (data : accessOf op s = xs) : Segment e s t [entry e i op] xs := by
  refine ⟨?_,fun x hx => List.mem_singleton.mp hx ▸ flat,?_,?_⟩
  · unfold entry
    rw [← h.pc,st]
    exact .step h.live (getOp ha.1 (h.loaded ha).1 h.pc hi bd) (.nil _)
  · exact (List.append_nil _).trans data
  · intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.sp

theorem wrote (he : Entry m a) (space : required ≤ a.capacity) (allow : Mutable a p 8)
    (h : Ready e a s i) (v : Nat) (hv : v < 2^64)
    (mem : t.mem = s.mem.writeSize .q (addr p) (addr v)) :
    (∀ q, ¬Writable a q → t.mem.read q = e.cpu.mem.read q) ∧ Wrote s.mem.read t.mem.read p 8 v := by
  rw [mem]
  have fit := allow.fits he space
  have same := writeSize_q_unchanged s.mem p (addr v) fit
  exact ⟨fun q hw => (same q (mt (allow.wr space q) hw)).trans (h.frame q hw),
    (readLE_write8 s.mem _ _ fit).trans (Nat.mod_eq_of_lt hv),same⟩

end Lantern.X86_64.ForkDataRoot
