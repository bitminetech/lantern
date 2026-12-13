import LanternProofs.X86_64.lantern_seen_size.Products

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem failWith (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (x : Exit) (hx : outcome false m a = x) (hne : x ≠ .success)
    {tr acs : _} (q : Point e 143 tr acs)
    (hpath : path e m a x = tr ++ [(e.base + addr 143, failure), (e.base + addr 148, returnInst)])
    (hacs : footprint e a x = acs ++ [⟨false, e.cpu.regs.get .rsp, 8⟩]) :
    Nonempty (Replay e m a) := by
  obtain ⟨mem, sp, live, df, _, fp, saved⟩ := q.frame
  exact failAt e m a ha q.walked q.pc (hx.symm ▸ hpath) (hx.symm ▸ hacs)
    (hx.symm ▸ hne) mem sp saved fp df live

theorem succeedAt (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {tr acs : _} (p : Point e 137 tr acs)
    (hpath : path e m a .success = tr ++
      [(e.base + addr 137, storeSize), (e.base + addr 140, success), (e.base + addr 142, returnInst)])
    (hacs : footprint e a .success = acs ++
      [⟨true, addr a.size, 8⟩, ⟨false, e.cpu.regs.get .rsp, 8⟩])
    (hexit : outcome false m a = .success)
    (hvalue : p.state.regs.get .r8 = addr (exact m a))
    (hout : p.state.regs.get .r9 = addr a.size) : Nonempty (Replay e m a) := by
  obtain ⟨hm, hav⟩ := ha
  obtain ⟨mem, sp, live, df, _, fp, saved⟩ := p.frame
  let b := p.state
  have hcode : bytesLoaded bytes0 e.base b.mem := by
    rw [show b.mem = e.cpu.mem from mem, ← hm.loaded]
    exact hav.loaded
  have pc137 := p.pc
  have p137 := p.walked
  let s137 := b
  let sizeWord := addr (exact m a)
  let s140 := next { s137 with mem := e.cpu.mem.writeSize .q (addr a.size) sizeWord } 3
  have st137 : step storeSize s137 = s140 := by
    rw [storeStep s137 live]
    change next { s137 with mem := b.mem.writeSize .q (b.regs.get .r9) (b.regs.get .r8) } 3 = _
    rw [show b.regs.get .r9 = _ from hout, show b.regs.get .r8 = _ from hvalue, show b.mem = _ from mem]
  have pc140 : s140.rip = e.base + addr 140 := by
    change s137.rip + 3 = _
    rw [pc137, BitVec.add_assoc]
    rfl
  have ac137 : accessOf storeSize s137 = [⟨true, addr a.size, 8⟩] := by
    change [DataAccess.mk true (b.regs.get .r9 + 0 + 0) 8] = _
    simp [show b.regs.get .r9 = _ from hout]
  have p140 := advance hm p137 hcode pc137 (show instrAt 137 = some storeSize by rfl)
    (by decide : 137 + storeSize.len ≤ 149) live st137 ac137 sp
  have hstored : bytesLoaded bytes0 e.base s140.mem := codePreserved e m a ⟨hm, hav⟩ he sizeWord
  let s142 := next { put s140 .rax 0 with
    flags := Flags.logic .d 0 (s140.oracle.bits s140.oracle.cursor) s140.flags
    oracle := { s140.oracle with cursor := s140.oracle.cursor + 1 } } 2
  have st140 : step success s140 = s142 := successStep s140 live
  have pc142 : s142.rip = e.base + addr 142 := by
    change s140.rip + 2 = _
    rw [pc140, BitVec.add_assoc]
    rfl
  have p142 := advance hm p140 hstored pc140 (show instrAt 140 = some success by rfl)
    (by decide : 140 + success.len ≤ 149) live st140 (show accessOf success s140 = [] by rfl) sp
  have hReadRet : s142.mem.readSize .q (s142.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.size) sizeWord).readSize .q (b.regs.get .rsp) = _
    rw [show b.regs.get .rsp = _ from sp]
    exact retReadPreserved e m a ⟨hm, hav⟩ he sizeWord
  let final := { put s142 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs142 : s142.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step returnInst s142 = final := by
    rw [returnStep s142 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs142]
  have pFinal := advance hm p142 hstored pc142 (show instrAt 142 = some returnInst by rfl)
    (by decide : 142 + returnInst.len ≤ 149) live hfinal
    (show accessOf returnInst s142 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (b.regs.get .rsp) 8] = _
      rw [show b.regs.get .rsp = _ from sp]) sp
  refine ⟨⟨final, ?_, ?_, ?_, ?_, live⟩⟩
  · rw [hexit, hpath, hacs]
    simpa only [List.append_assoc, List.singleton_append, List.append_nil, List.cons_append, List.nil_append] using pFinal
  · rw [hexit, ite_eq_left rfl]
  · rw [hexit]
    rfl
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


-- Keep the dependent CPU-state lets when constructing these placed steps.
set_option cleanup.letToHave false in
def shiftRootsCheck (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    {tr acs : _} (p : Point e 116 tr acs) :
    Point e 120 (tr ++ [(e.base + addr 116, shRoots)]) acs := by
  let s := p.state
  let x := s.regs.get .rcx
  let v := x >>> (57 : Nat)
  let out := next { put s .rcx v with
    flags := Flags.shiftFlags .shr .q x v 57 (s.oracle.bits s.oracle.cursor)
      (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags
    oracle := { s.oracle with cursor := s.oracle.cursor + 3 } } 4
  have hs : step shRoots p.state = out := shiftRootsStep s p.frame.2.2.1
  have hp : out.rip = e.base + addr 120 := afterPC p 4
  have hframe : Frame e out := framePut p.frame .rcx v (by decide)
  let q := p.advance ha (outOff := 120) (code := shRoots) (out := out)
    (show instrAt 116 = some shRoots by rfl) (by decide) hs (data := []) rfl hp hframe
  exact ⟨q.state, by simpa only [List.append_nil] using q.walked, q.pc, q.frame⟩

theorem rootFlag (x : Val) (u v w : Bool) (f : Flags) :
    Cc.eval .ne (Flags.shiftFlags .shr .q x (x >>> 57) 57 u v w f) =
      decide (x >>> 57 ≠ 0#64) := by
  change Bool.not (Flags.fromResult .q (x >>> 57) f).zf = _
  simp only [Flags.fromResult, Value.isZero, trunc_q]
  by_cases h : x >>> 57 = 0#64 <;> simp [h]

set_option cleanup.letToHave false in
def sumHeaders (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : entry m a) {tr acs : _} (p : Point e 131 tr acs) :
    Point e 135 (tr ++ [(e.base + addr 131, addHeader)])
      (acs ++ [⟨false, addr (a.room + 24), 8⟩]) := by
  let total := p.state.regs.get .r8
  let v := addr (roomHeaders m a)
  let out := next { put p.state .r8 (total + v) with
    flags := Flags.add .q total v p.state.flags } 4
  have ptr : p.state.regs.get .rdi = addr a.room :=
    p.frame.2.2.2.2.1.trans (ha.2.argValues 0 (by simp [argsList]))
  have hs : step addHeader p.state = out := by
    rw [headerStep _ p.frame.2.2.1]
    change next { put p.state .r8 (total + p.state.mem.readSize .q (p.state.regs.get .rdi + addr 24)) with
      flags := Flags.add .q total (p.state.mem.readSize .q (p.state.regs.get .rdi + addr 24)) p.state.flags } 4 = _
    rw [readWord e m a ha p.frame he 24 (by decide)]
    rfl
  have hd : accessOf addHeader p.state = [⟨false, addr (a.room + 24), 8⟩] := by
    change [DataAccess.mk false (p.state.regs.get .rdi + 0#64 + addr 24) 8] = _
    rw [ptr, BitVec.add_zero, ← BitVec.ofNat_add]
  have hp : out.rip = e.base + addr 135 := afterPC p 4
  have hframe : Frame e out := framePut p.frame .r8 (total + v) (by decide)
  exact p.advance ha (outOff := 135) (code := addHeader) (out := out)
    (show instrAt 131 = some addHeader by rfl) (by decide) hs hd hp hframe

end Lantern.Proofs.X86_64.lantern_seen_size
