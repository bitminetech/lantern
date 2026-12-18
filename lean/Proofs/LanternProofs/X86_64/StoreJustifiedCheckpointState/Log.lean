import LanternProofs.X86_64.StoreJustifiedCheckpointState.Support
namespace Lantern.X86_64.StoreJustifiedCheckpointState

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.StoreJustifiedCheckpointState Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight addrSlot writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}


def logRow (e : Env) (a : Args) (r : Row) : Val × Instr :=
  let ins := (program a.preset)[r.1]?.getD (0,i82,[])
  (e.base + addr ins.1,ins.2.1)

def onStack (rsp : Val) (k : Nat) : List DataAccess :=
  if k < 6 then [⟨true,rsp-addr (8*(k+1)),8⟩]
  else if 76 ≤ k ∧ k ≤ 100 ∧ (k-76)%9 < 7 then
    [⟨false,rsp-addr (48 - 8*((k-76)%9)),8⟩]
  else []

def dataRow (rsp : Val) (a : Args) (r : Row) : List DataAccess :=
  match r.2 with
  | .quiet => onStack rsp r.1
  | .entries => [⟨false,addr (a.store+280),8⟩]
  | .count => [⟨false,addr (a.store+288),8⟩]
  | .validators => [⟨false,addr (field a),8⟩]
  | .length => [⟨false,addr (field a+8),8⟩]
  | .slot => [⟨false,addr (a.state+48),8⟩]
  | .total => [⟨true,addr (a.store+256),8⟩]
  | .activation i => [⟨false,addr (record a i+104),8⟩]
  | .exiting i => [⟨false,addr (record a i+112),8⟩]
  | .slashed i => [⟨false,addr (record a i+88),1⟩]
  | .balance i => [⟨false,addr (record a i+80),8⟩]
  | .flags i => [⟨false,addr (row a i+24),8⟩]
  | .saveBal i => [⟨true,addr (row a i+16),8⟩]
  | .saveFlags i => [⟨true,addr (row a i+24),8⟩]
  | .src i => [⟨false,addr (a.store+24+8*i),8⟩]
  | .dst i => [⟨true,addr (a.store+216+8*i),8⟩]
  | .pairIn i => [⟨false,addr (a.store+24+8*i),16⟩]
  | .pairOut i => [⟨true,addr (a.store+216+8*i),16⟩]

def dataLog (e : Env) (a : Args) (rows : List Row) :=
  rows.flatMap (dataRow (e.cpu.regs.get .rsp) a)

noncomputable def trace (e : Env) (a : Args) := (schedule a .amd).map (logRow e a)
noncomputable def accesses (e : Env) (a : Args) := dataLog e a (schedule a .amd)

def W (e : Env) (m : Lantern.Reference.Memory) (a : Args) : Obligation :=
  fun p rows => match p with
  | .p0 => Runs e m a e.cpu (rows.map (logRow e a)) (dataLog e a rows)
  | .p1 => ∀ s, At e s 57 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .rsi = addr (a.state) →
      s.regs.get .r12 = addr (row a 0) → s.regs.get .r13 = addr (a.count) →
      s.regs.get .r15 = addr (a.size) → s.regs.get .r14 = addr (record a 0) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p2 i => ∀ s, At e s 72 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rax = addr (prefixSum a i) →
      s.regs.get .r8 = addr (record a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p3 i => ∀ s, At e s 77 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rax = addr (prefixSum a i) →
      s.regs.get .r8 = addr (record a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p4 i => ∀ s, At e s 106 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rax = addr (prefixSum a i) →
      s.regs.get .r8 = addr (record a i) → s.regs.get .r9 = addr (mark a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p5 i => ∀ s, At e s 121 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rax = addr (prefixSum a (i+1)) →
      s.regs.get .r8 = addr (record a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p6 => ∀ s, At e s 133 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rax = addr (prefixSum a a.size) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p7 => ∀ s, At e s 147 (frameMemory e) →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a 0) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a 0) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rax = addr (total a) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p8 i => ∀ s mem, At e s 156 mem →
      Frame (frameMemory e).read a mem.read → Filled a i mem.read →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a i) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a (min i a.size)) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p9 i => ∀ s mem, At e s 161 mem →
      Frame (frameMemory e).read a mem.read → Filled a i mem.read →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a i) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a (min i a.size)) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p10 i => ∀ s mem, At e s 176 mem →
      Frame (frameMemory e).read a mem.read → Filled a i mem.read →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a i) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a i) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rsi = addr (keep a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p11 i => ∀ s mem, At e s 205 mem →
      Frame (frameMemory e).read a mem.read → Filled a i mem.read →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a i) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a i) → s.regs.get .rcx = addr (now a) →
      s.regs.get .r9 = addr (mark a i) → s.regs.get .rdx = addr (i) →
      s.regs.get .rsi = addr (keep a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p12 i => ∀ s mem, At e s 223 mem →
      Frame (frameMemory e).read a mem.read → Filled a i mem.read →
      s.regs.get .rdi = addr (a.store) → s.regs.get .r12 = addr (row a i) →
      s.regs.get .r13 = addr (a.count) → s.regs.get .r15 = addr (a.size) →
      s.regs.get .r14 = addr (record a (min (i+1) a.size)) → s.regs.get .rcx = addr (now a) →
      s.regs.get .rdx = addr (i) → s.regs.get .rsi = addr (newFlags a i) →
      s.regs.get .rax = addr (newBalance a i) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p13 => ∀ s mem, At e s 242 mem →
      Frame (frameMemory e).read a mem.read → Filled a a.count mem.read →
      s.regs.get .rdi = addr (a.store) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p14 => ∀ s mem, At e s 279 mem →
      Frame (frameMemory e).read a mem.read → Published a mem.read →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p15 => ∀ s, At e s 296 (frameMemory e) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)
  | .p16 => ∀ s, At e s 316 (frameMemory e) →
      Runs e m a s (rows.map (logRow e a)) (dataLog e a rows)


theorem dataAllowed {obs : List (Cpu × Instr)}
    (him : Image e a.preset) (he : Entry m a) (hacc : fnAccessList obs = accesses e a)
    (write : Bool) (q : Val) (hq : q ∈ fnDataBytes e write obs) :
    if write then contract.writable m a q else contract.readable m a q := by
  unfold fnDataBytes at hq
  rw [hacc] at hq
  have outside := (List.mem_filter.mp hq).2
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
  have hwrite := beq_iff_eq.mp (List.mem_filter.mp hx).2
  rw [← hwrite]
  obtain ⟨⟨k,t⟩,hr,mem⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
  have h : Allowed a t := (scheduleOk a .amd).2 _ hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  have hj' := List.mem_range.mp hj
  cases t
  · simp only [dataRow,onStack] at mem
    split at mem
    · rename_i hk
      cases List.mem_singleton.mp mem
      have hs := addrSlot e (8*(k+1)) j him.bound (by omega) hj'
      exact (by simp [hs] at outside)
    · split at mem
      · cases List.mem_singleton.mp mem
        have hs := addrSlot e (48-8*((k-76)%9)) j him.bound (by omega) hj'
        exact (by simp [hs] at outside)
      · contradiction
  · cases List.mem_singleton.mp mem
    exact (he.grantEntries).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantCount).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantValidators).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantLength).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantSlot).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantTotal).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantActivation h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantExiting h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantSlashed h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantBalance h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantFlags h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantSavebal h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantSaveflags h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantSrc h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantDst h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantPairin h).byte hj'
  · cases List.mem_singleton.mp mem
    exact (he.grantPairout h).byte hj'

end Lantern.X86_64.StoreJustifiedCheckpointState
