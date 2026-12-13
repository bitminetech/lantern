import LanternProofs.X86_64.lantern_seen_size.Begin

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev failure := imm32 .rax 4

def suffixCount : Exit → Nat
  | .tooManyKeys => 0
  | .bitsProduct => 10
  | .bitsSum => 12
  | .blocksProduct => 16
  | .blocksSum => 18
  | .rootsProduct => 22
  | .rootsSum => 25
  | .headersSum => 27
  | .success => 30

def suffixSteps (e : Env) (n : Nat) : List (Val × Instr) :=
  ((program.drop 12).take n).map fun row => (e.base + addr row.1, row.2.1)

def loopPrefix (e : Env) (m : Memory) (a : Args) : List (Val × Instr) :=
  firstSteps e 8 ++ loopPath e (loopCount (roomKeys m a))

def path (e : Env) (m : Memory) (a : Args) (exit : Exit) : List (Val × Instr) :=
  (if exit = .tooManyKeys then firstSteps e 6
    else loopPrefix e m a ++ suffixSteps e (suffixCount exit)) ++
  if exit = .success then [] else [(e.base + addr 143, failure), (e.base + addr 148, returnInst)]

def footprint (e : Env) (a : Args) (x : Exit) : List DataAccess :=
  [keyAccess a] ++
  (if x = .tooManyKeys then [] else [keyAccess a, ⟨false, addr (a.room + 8), 8⟩]) ++
  (if suffixCount x ≥ 16 then [⟨false, addr (a.room + 16), 8⟩] else []) ++
  (if suffixCount x ≥ 22 then [⟨false, addr (a.room + 32), 8⟩] else []) ++
  (if suffixCount x ≥ 27 then [⟨false, addr (a.room + 24), 8⟩] else []) ++
  (if x = .success then [⟨true, addr a.size, 8⟩] else []) ++
  [⟨false, e.cpu.regs.get .rsp, 8⟩]

structure Replay (e : Env) (m : Memory) (a : Args) where
  final : Cpu
  runPrefix : Prefix e final (path e m a (outcome false m a)) (footprint e a (outcome false m a))
  memory : final.mem = if outcome false m a = .success then
    e.cpu.mem.writeSize .q (addr a.size)
      (addr (exact m a)) else e.cpu.mem
  status : final.regs.get .rax = if outcome false m a = .success then 0 else 4
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

theorem failAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} {tr : List (Val × Instr)} {acs : List DataAccess}
    (past : Prefix e s tr acs) (hpc : s.rip = e.base + addr 143)
    (hpath : path e m a (outcome false m a) = tr ++ [(e.base + addr 143, failure), (e.base + addr 148, returnInst)])
    (hacs : footprint e a (outcome false m a) = acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩])
    (hexit : outcome false m a ≠ .success)
    (hmem : s.mem = e.cpu.mem) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hfp : floatingState s = floatingState e.cpu) (hdf : s.flags.df = false) (hlive : Live s) :
    Nonempty (Replay e m a) := by
  have hcode : bytesLoaded bytes0 e.base s.mem := by
    rw [hmem, ← ha.1.loaded]
    exact ha.2.loaded
  let q := next (put s .rax 4) 5
  have hsetq : step failure s = q := movImmStep s .rax 4 hlive
  have hpq : q.rip = e.base + addr 148 := by
    change s.rip + 5 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hspq : q.regs.get .rsp = e.cpu.regs.get .rsp := hsp
  have hret : canonical (q.mem.readSize .q (q.regs.get .rsp)) = true := by
    change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [hmem, hsp]
    exact ha.2.returnCanonical
  let out := { put q .rsp (q.regs.get .rsp + 8) with rip := q.mem.readSize .q (q.regs.get .rsp) }
  have hfin : step returnInst q = out := returnStep q hlive hret
  have p1 := advance ha.1 past hcode hpc (show instrAt 143 = some failure by rfl)
    (by decide : 143 + failure.len ≤ 149) hlive hsetq (show accessOf failure s = [] by rfl) hsp
  have hretAccess : accessOf returnInst q = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    change [DataAccess.mk false (q.regs.get .rsp) 8] = _
    rw [hspq]
  have p2 := advance ha.1 p1 hcode hpq (show instrAt 148 = some returnInst by rfl)
    (by decide : 148 + returnInst.len ≤ 149) hlive hfin hretAccess hspq
  refine ⟨⟨out, ?_, ?_, ?_, ?_, hlive⟩⟩
  · rw [hpath, hacs]
    simpa only [List.append_nil, List.append_assoc, List.singleton_append] using p2
  · rw [ite_eq_right hexit]
    exact hmem
  · rw [ite_eq_right hexit]
    rfl
  · refine ⟨⟨?_, ?_, ?_, hdf⟩, hfp⟩
    · change s.mem.readSize .q (s.regs.get .rsp) = _
      rw [hmem, hsp]
    · change s.regs.get .rsp + 8 = _
      rw [hsp]
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hreg _ hg

end Lantern.Proofs.X86_64.lantern_seen_size
