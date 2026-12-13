import LanternProofs.X86_64.lantern_seen_size.Points

namespace Lantern.Proofs.X86_64.lantern_seen_size

open X86 Lantern.Models Lantern.Models.X86_64 Lantern.Models.X86_64.lantern_seen_size
open Lantern.Reference Lantern.Reference.SeenSize Lantern.Proofs.SeenSize
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def firstSteps (e : Env) (n : Nat) : List (Val × Instr) :=
  (program.take n).map fun row => (e.base + addr row.1, row.2.1)

def keyAccess (a : Args) : DataAccess := ⟨false, addr a.room, 8⟩

def assign {e : Env} {m : Memory} {a : Args} (ha : admitted e m a)
    {off : Nat} {tr acs} (p : Point e off tr acs) (i : Instr)
    (dst : GPR) (v : Val)
    (hdst : dst = .rax ∨ dst = .rcx ∨ dst = .rdx ∨ dst = .r8 ∨ dst = .r9)
    (hin : instrAt off = some i) (hlen : off + i.len ≤ 149)
    (hs : step i p.state = next (put p.state dst v) (addr i.len))
    {data : List DataAccess} (hd : accessOf i p.state = data) :
    Point e (off + i.len) (tr ++ [(e.base + addr off, i)]) (acs ++ data) :=
  p.advance ha hin hlen hs hd (afterPC p i.len) (framePut p.frame dst v hdst)

theorem compareAboveEqual (l r : Val) (fl : Flags) :
    Cc.eval .ae (Flags.sub .q l r fl) = decide (r.toNat ≤ l.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, uval_q]
  by_cases h : r.toNat ≤ l.toNat
  · rw [decide_eq_false (Nat.not_lt_of_ge h), decide_eq_true h]
    rfl
  · rw [decide_eq_true (Nat.lt_of_not_ge h), decide_eq_false h]
    rfl

structure Begin (e : Env) (m : Memory) (a : Args) where
  p : Point e 36 (firstSteps e 8) [keyAccess a]
  target : p.state.regs.get .rcx = addr (2 * roomKeys m a)
  slots : p.state.regs.get .rax = 1
  total : p.state.regs.get .r8 = 112
  output : p.state.regs.get .r9 = addr a.size

theorem begin (e : Env) (m : Memory) (a : Args) (ha : admitted e m a) (he : entry m a) :
    if roomKeys m a < 2 ^ 31 then Nonempty (Begin e m a)
    else Nonempty (Point e 143 (firstSteps e 6) [keyAccess a]) := by
  let p0 := enter e m a ha
  let s3 := next (put e.cpu .r9 (e.cpu.regs.get .rsi)) 3
  let p3 : Point e 3 (firstSteps e 1) [] := assign ha p0 (gmov .r9 .rsi)
    .r9 (e.cpu.regs.get .rsi) (by decide) rfl (by decide)
    (movRegStep e.cpu .r9 .rsi ha.2.live) rfl
  let s10 := next (put s3 .r8 112) 7
  let p10 : Point e 10 (firstSteps e 2) [] := assign ha p3 fixedSize .r8 112
    (by decide) rfl (by decide) (movQImmStep s3 .r8 112 7 ha.2.live) rfl
  have rKey : p10.state.mem.readSize .q (p10.state.regs.get .rdi + addr 0) =
      addr (roomKeys m a) := readWord e m a ha p10.frame he 0 (by decide)
  have aKey : accessOf (load .rcx 0 3) p10.state = [keyAccess a] := by
    change [DataAccess.mk false (p10.state.regs.get .rdi + 0 + addr 0) 8] = _
    have hin : e.cpu.regs.get .rdi = addr a.room := ha.2.argValues 0 (by simp [argsList])
    rw [p10.frame.2.2.2.2.1, hin]
    simp [keyAccess, show addr 0 = 0#64 by rfl]
  let s13 := next (put s10 .rcx (addr (roomKeys m a))) 3
  let p13 : Point e 13 (firstSteps e 3) [keyAccess a] :=
    assign ha p10 (load .rcx 0 3) .rcx (addr (roomKeys m a)) (by decide)
      rfl (by decide) (by rw [movMemStep _ .rcx _ _ p10.frame.2.2.1, rKey]) aKey
  let s23 := next (put s13 .rax 2147483648) 10
  let p23 : Point e 23 (firstSteps e 4) [keyAccess a] := assign ha p13 keyLimit .rax 2147483648
    (by decide) rfl (by decide) (movQImmStep s13 .rax 2147483648 10 ha.2.live) rfl
  let s26 := next { s23 with flags := Flags.sub .q (s23.regs.get .rcx) (s23.regs.get .rax) s23.flags } 3
  let p26 : Point e 26 (firstSteps e 5) [keyAccess a] :=
    p23.advance ha (code := cmp .rcx .rax) rfl (by decide) (out := s26)
      (cmpRegStep s23 .rcx .rax ha.2.live) (data := []) rfl (afterPC p23 3) p23.frame
  have rcx : s26.regs.get .rcx = addr (roomKeys m a) := rfl
  have rax : s26.regs.get .rax = addr (2 ^ 31) := rfl
  have eval : Cc.eval .ae p26.state.flags = decide (2 ^ 31 ≤ roomKeys m a) := by
    change Cc.eval .ae (Flags.sub .q (s26.regs.get .rcx) (s26.regs.get .rax) s23.flags) = _
    rw [compareAboveEqual, rcx, rax, addr_exact (by decide), addr_exact (n := roomKeys m a) (SeenSize.u64At_lt _ _)]
  have load : bytesLoaded bytes0 e.base p26.state.mem := by
    rw [p26.frame.1, ← ha.1.loaded]
    exact ha.2.loaded
  have dest := bytesLoaded_canonical_at load 143 (by rw [imageSize]; decide)
  by_cases hk : roomKeys m a < 2 ^ 31
  · rw [ite_eq_left hk]
    have pass := eval.trans (decide_eq_false (Nat.not_le_of_gt hk))
    let s28 := { s26 with rip := e.base + addr 28 }
    let p28 : Point e 28 (firstSteps e 6) [keyAccess a] :=
      p26.advance ha (code := ⟨.jcc .ae 115, 2⟩) rfl (by decide)
        (out := s28) (branchStep .ae p26.pc p26.frame.2.2.1 dest (by decide) false pass)
        (data := []) rfl rfl p26.frame
    let s31 := next { put s28 .rcx (s28.regs.get .rcx + s28.regs.get .rcx) with
      flags := Flags.add .q (s28.regs.get .rcx) (s28.regs.get .rcx) s28.flags } 3
    let p31 : Point e 31 (firstSteps e 7) [keyAccess a] :=
      p28.advance ha (code := add .rcx .rcx) rfl (by decide) (out := s31)
        (addRegStep s28 .rcx .rcx ha.2.live) (data := []) rfl (afterPC p28 3)
        (framePut p28.frame .rcx _ (by decide))
    let s36 := next (put s31 .rax 1) 5
    let p36 : Point e 36 (firstSteps e 8) [keyAccess a] := assign ha p31 (imm32 .rax 1)
      .rax 1 (by decide) rfl (by decide) (movImmStep s31 .rax 1 ha.2.live) rfl
    refine ⟨⟨p36, ?_, rfl, rfl, ?_⟩⟩
    · change addr (roomKeys m a) + addr (roomKeys m a) = _
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    · change e.cpu.regs.get .rsi = _
      exact ha.2.argValues 1 (by simp [argsList])
  · rw [ite_eq_right hk]
    have fail := eval.trans (decide_eq_true (Nat.le_of_not_gt hk))
    refine ⟨p26.advance ha (code := ⟨.jcc .ae 115, 2⟩) rfl (by decide)
      (out := { s26 with rip := e.base + addr 143 })
      (branchStep .ae p26.pc p26.frame.2.2.1 dest (by decide) true fail)
      (data := []) rfl rfl p26.frame⟩

end Lantern.Proofs.X86_64.lantern_seen_size
