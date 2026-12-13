import LanternProofs.X86_64.lantern_node_size.Steps

namespace Lantern.Proofs.X86_64.lantern_node_size

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_node_size
open Lantern.Reference Lantern.Reference.NodeSize Lantern.Proofs.DbSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 24000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

abbrev failure := mov32 .rax 4

def returnRead (e : Env) : DataAccess := ⟨false, e.cpu.regs.get .rsp, 8⟩

def rejected (e : Env) : List (Val × Instr) :=
  [(e.base + addr 502, failure), (e.base + addr 507, retInst)]

def accepted (e : Env) : List (Val × Instr) :=
  [(e.base + addr 496, store), (e.base + addr 499, success), (e.base + addr 501, retInst)]

structure Completed (e : Env) (trace : List (Val × Instr)) (access : List DataAccess)
    (status : Val) (memory : Mem) where
  final : Cpu
  runPrefix : Prefix e final trace access
  memoryEq : final.mem = memory
  statusEq : final.regs.get .rax = status
  returnAbi : Returned e final ∧ floatingState final = floatingState e.cpu
  returnLive : Live final

theorem failAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {s : Cpu} {tr : List (Val × Instr)} {acs : List DataAccess}
    (past : Prefix e s tr acs) (hpc : s.rip = e.base + addr 502)
    (hmem : s.mem = e.cpu.mem) (hsp : s.regs.get .rsp = e.cpu.regs.get .rsp)
    (hreg : ∀ g ∈ sysvCalleeSaved, s.regs.get g = e.cpu.regs.get g)
    (hfp : floatingState s = floatingState e.cpu) (hdf : s.flags.df = false) (hlive : Live s) :
    Nonempty (Completed e (tr ++ rejected e) (acs ++ [returnRead e]) 4 e.cpu.mem) := by
  have hcode : bytesLoaded bytes0 e.base s.mem := by
    rw [hmem, ← ha.1.loaded]
    exact ha.2.loaded
  let q := next (put s .rax 4) 5
  have hsetq : step failure s = q := movImmStep s .rax 4 hlive
  have hpq : q.rip = e.base + addr 507 := by
    change s.rip + 5 = _
    rw [hpc, BitVec.add_assoc]
    rfl
  have hspq : q.regs.get .rsp = e.cpu.regs.get .rsp := hsp
  have hret : canonical (q.mem.readSize .q (q.regs.get .rsp)) = true := by
    change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [hmem, hsp]
    exact ha.2.returnCanonical
  let out := { put q .rsp (q.regs.get .rsp + 8) with rip := q.mem.readSize .q (q.regs.get .rsp) }
  have hfin : step retInst q = out := returnStep q hlive hret
  have p1 := advance ha.1 past hcode hpc (show instrAt 502 = some failure by rfl)
    (by decide : 502 + failure.len ≤ 508) hlive hsetq (show accessOf failure s = [] by rfl) hsp
  have hretAccess : accessOf retInst q = [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
    change [DataAccess.mk false (q.regs.get .rsp) 8] = _
    rw [hspq]
  have p2 := advance ha.1 p1 hcode hpq (show instrAt 507 = some retInst by rfl)
    (by decide : 507 + retInst.len ≤ 508) hlive hfin hretAccess hspq
  refine ⟨⟨out, ?_, hmem, rfl, ?_, hlive⟩⟩
  · simpa only [rejected, returnRead, List.append_nil, List.append_assoc, List.singleton_append] using p2
  · refine ⟨⟨?_, ?_, ?_, hdf⟩, hfp⟩
    · change s.mem.readSize .q (s.regs.get .rsp) = _
      rw [hmem, hsp]
    · change s.regs.get .rsp + 8 = _
      rw [hsp]
    · intro g hg
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hreg _ hg

theorem succeedAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {tr acs : _} (p : Point e 496 tr acs)
    (sizeWord : Val) (hvalue : p.state.regs.get .r8 = sizeWord) :
    Nonempty (Completed e (tr ++ accepted e)
      (acs ++ [⟨true, addr a.size, 8⟩, returnRead e]) 0
      (e.cpu.mem.writeSize .q (addr a.size) sizeWord)) := by
  obtain ⟨hm, hav⟩ := ha
  obtain ⟨mem, sp, live, df, _, output, fp, saved⟩ := p.frame
  have hout : p.state.regs.get .rsi = addr a.size :=
    output.trans (hav.argValues 1 (by simp [argsList]))
  let b := p.state
  have hcode : bytesLoaded bytes0 e.base b.mem := by
    rw [show b.mem = e.cpu.mem from mem, ← hm.loaded]
    exact hav.loaded
  have pc496 := p.pc
  have p496 := p.walked
  let s496 := b
  let s499 := next { s496 with mem := e.cpu.mem.writeSize .q (addr a.size) sizeWord } 3
  have st496 : step store s496 = s499 := by
    rw [storeStep s496 live]
    change next { s496 with mem := b.mem.writeSize .q (b.regs.get .rsi) (b.regs.get .r8) } 3 = _
    rw [show b.regs.get .rsi = _ from hout, show b.regs.get .r8 = _ from hvalue, show b.mem = _ from mem]
  have pc499 : s499.rip = e.base + addr 499 := by
    change s496.rip + 3 = _
    rw [pc496, BitVec.add_assoc]
    rfl
  have ac496 : accessOf store s496 = [⟨true, addr a.size, 8⟩] := by
    change [DataAccess.mk true (b.regs.get .rsi + 0 + 0) 8] = _
    simp [show b.regs.get .rsi = _ from hout]
  have p499 := advance hm p496 hcode pc496 (show instrAt 496 = some store by rfl)
    (by decide : 496 + store.len ≤ 508) live st496 ac496 sp
  have hstored : bytesLoaded bytes0 e.base s499.mem := codePreserved e m a ⟨hm, hav⟩ he sizeWord
  let s501 := next { put s499 .rax 0 with
    flags := Flags.logic .d 0 (s499.oracle.bits s499.oracle.cursor) s499.flags
    oracle := { s499.oracle with cursor := s499.oracle.cursor + 1 } } 2
  have st499 : step success s499 = s501 := successStep s499 live
  have pc501 : s501.rip = e.base + addr 501 := by
    change s499.rip + 2 = _
    rw [pc499, BitVec.add_assoc]
    rfl
  have p501 := advance hm p499 hstored pc499 (show instrAt 499 = some success by rfl)
    (by decide : 499 + success.len ≤ 508) live st499 (show accessOf success s499 = [] by rfl) sp
  have hReadRet : s501.mem.readSize .q (s501.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.size) sizeWord).readSize .q (b.regs.get .rsp) = _
    rw [show b.regs.get .rsp = _ from sp]
    exact retReadPreserved e m a ⟨hm, hav⟩ he sizeWord
  let final := { put s501 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs501 : s501.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step retInst s501 = final := by
    rw [returnStep s501 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs501]
  have pFinal := advance hm p501 hstored pc501 (show instrAt 501 = some retInst by rfl)
    (by decide : 501 + retInst.len ≤ 508) live hfinal
    (show accessOf retInst s501 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (b.regs.get .rsp) 8] = _
      rw [show b.regs.get .rsp = _ from sp]) sp
  refine ⟨⟨final, ?_, rfl, rfl, ?_, live⟩⟩
  · simpa only [accepted, returnRead, List.append_assoc, List.singleton_append, List.append_nil,
      List.cons_append, List.nil_append] using pFinal
  · refine ⟨⟨rfl, rfl, ?_, df⟩, fp⟩
    intro g hg
    have rax : .rax ≠ g := saveSet .rax (by decide) g hg
    have rsp : .rsp ≠ g := by
      have h : g = .rbx ∨ g = .rbp ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 := by
        simpa [sysvCalleeSaved] using hg
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    change ((b.regs.set .rax 0).set .rsp (e.cpu.regs.get .rsp + 8)).get g = _
    rw [Regs.get_set_ne _ _ _ _ rsp, Regs.get_set_ne _ _ _ _ rax]
    exact saved _ hg


end Lantern.Proofs.X86_64.lantern_node_size
