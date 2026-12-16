import LanternProofs.X86_64.lantern_sidecar_time.Steps
import LanternProofs.SidecarTime.Arithmetic

namespace Lantern.Proofs.X86_64.lantern_sidecar_time

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Models.X86_64.lantern_sidecar_time
open Lantern.Reference Lantern.Reference.SidecarTime
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option maxHeartbeats 9000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false


open Lantern.Proofs.SidecarTime
attribute [local irreducible] field ref sat later finalizedHit flag

theorem replay (e : Env) (m : Memory) (a : Args) (ha : admitted e m a)
    (he : Entry m a) : Nonempty (Replay e m a) := by
  obtain ⟨hm,hav⟩ := ha
  have hcode : bytesLoaded rawImage e.base e.cpu.mem := hm.loaded ▸ hav.loaded
  have live := hav.live
  have sp : e.cpu.regs.get .rsp = e.cpu.regs.get .rsp := rfl
  have hin : e.cpu.regs.get .rdi = addr a.view := hav.argValues 0 (by simp [argsList])
  have hout : e.cpu.regs.get .rsi = addr a.out := hav.argValues 1 (by simp [argsList])
  let s0 := e.cpu
  have pc0 : s0.rip = e.base + addr 0 := by rw [← hm.offset]; exact hav.pc
  have p0 : Prefix e s0 [] [] := initial e
  have readAt (o : Nat) (ho : o+8 ≤ 56) :
      e.cpu.mem.readSize .q (e.cpu.regs.get .rdi + addr o) = addr (field m a o) := by
    have hf := he.viewFit
    unfold Fits viewBytes at hf
    rw [hin,show addr a.view + addr o = addr (a.view+o) from (BitVec.ofNat_add _ _).symm]
    unfold field
    exact readSize_q_eq_ofNat_u64At e.cpu.mem m (a.view+o) hav.memory (by unfold Fits; omega)
  let s7 := next (put s0 .r8 (addr top)) 7
  have st0 : step i0 s0 = s7 := maxStep s0 live
  have pc7 : s7.rip = e.base + addr 7 := by
    change s0.rip + 7 = _
    rw [pc0, BitVec.add_assoc]; rfl
  have p7 := advance hm p0 hcode pc0 (show instrAt 0 = some i0 by rfl)
    (by decide : 0 + i0.len ≤ 86) live st0 (show accessOf i0 s0 = [] by rfl) sp
  let s10 := next (put s7 .rax (addr (field m a 0))) 3
  have st7 : step i7 s7 = s10 := by
    rw [movMemStep s7 .rax 0 3 live]
    exact congrArg (fun v => next (put s7 .rax v) 3) (readAt 0 (by decide))
  have pc10 : s10.rip = e.base + addr 10 := by
    change s7.rip + 3 = _
    rw [pc7, BitVec.add_assoc]; rfl
  have ac7 : accessOf i7 s7 = [⟨false, addr (a.view + 0), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 0) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (0 : Val) = addr (a.view + 0) from (BitVec.ofNat_add _ _).symm]
  have p10 := advance hm p7 hcode pc7 (show instrAt 7 = some i7 by rfl)
    (by decide : 7 + i7.len ≤ 86) live st7 ac7 sp
  let s14 := next { put (put s10 .rax (addr (field m a 0 * field m a 8))) .rdx
      (Value.mulPair .q (addr (field m a 0)) (addr (field m a 8))).2 with
    flags := Flags.mulFlags (decide (2^64 ≤ field m a 0 * field m a 8))
      (s10.oracle.bits s10.oracle.cursor) (s10.oracle.bits (s10.oracle.cursor+1))
      (s10.oracle.bits (s10.oracle.cursor+2)) (s10.oracle.bits (s10.oracle.cursor+3)) s10.flags
    oracle := { s10.oracle with cursor := s10.oracle.cursor + 4 } } 4
  have st10 : step i10 s10 = s14 := by
    rw [mulStep s10 8 live,show s10.regs.get .rax = (addr (field m a 0)) by rfl,
      show s10.mem.readSize .q (s10.regs.get .rdi + 8) = (addr (field m a 8)) from readAt 8 (by decide),
      mulLow (fieldLt _ _ _) (fieldLt _ _ _),mulCarry (fieldLt _ _ _) (fieldLt _ _ _)] <;> rfl
  have pc14 : s14.rip = e.base + addr 14 := by
    change s10.rip + 4 = _
    rw [pc10, BitVec.add_assoc]; rfl
  have ac10 : accessOf i10 s10 = [⟨false, addr (a.view + 8), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 8) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (8 : Val) = addr (a.view + 8) from (BitVec.ofNat_add _ _).symm]
  have p14 := advance hm p10 hcode pc10 (show instrAt 10 = some i10 by rfl)
    (by decide : 10 + i10.len ≤ 86) live st10 ac10 sp
  let s18 := next (put s14 .rax (addr (sat (field m a 0 * field m a 8)))) 4
  have st14 : step i14 s14 = s18 := by
    rw [selectStep s14 .b .rax .r8 live]
    refine congrArg (fun v => next (put s14 .rax v) 4) ?_
    have hc : Cc.eval .b s14.flags = decide (2^64 ≤ field m a 0 * field m a 8) := rfl
    simp only [hc,decide_eq_true_eq,show s14.regs.get .r8 = addr top by rfl,
      show s14.regs.get .rax = addr (field m a 0 * field m a 8) by rfl,capTest]
  have pc18 : s18.rip = e.base + addr 18 := by
    change s14.rip + 4 = _
    rw [pc14, BitVec.add_assoc]; rfl
  have p18 := advance hm p14 hcode pc14 (show instrAt 14 = some i14 by rfl)
    (by decide : 14 + i14.len ≤ 86) live st14 (show accessOf i14 s14 = [] by rfl) sp
  let s22 := next { put s18 .rax (addr (sat (field m a 0 * field m a 8) + field m a 16)) with
    flags := Flags.add .q (addr (sat (field m a 0 * field m a 8))) (addr (field m a 16)) s18.flags } 4
  have st18 : step i18 s18 = s22 := by
    rw [addStep s18 .rax 16 live,show s18.regs.get .rax = addr (sat (field m a 0 * field m a 8)) by rfl,
      show s18.mem.readSize .q (s18.regs.get .rdi + 16) = addr (field m a 16) from readAt 16 (by decide),
      show addr (sat (field m a 0 * field m a 8)) + addr (field m a 16) = addr (sat (field m a 0 * field m a 8) + field m a 16) from (BitVec.ofNat_add _ _).symm] <;> rfl
  have pc22 : s22.rip = e.base + addr 22 := by
    change s18.rip + 4 = _
    rw [pc18, BitVec.add_assoc]; rfl
  have ac18 : accessOf i18 s18 = [⟨false, addr (a.view + 16), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 16) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (16 : Val) = addr (a.view + 16) from (BitVec.ofNat_add _ _).symm]
  have p22 := advance hm p18 hcode pc18 (show instrAt 18 = some i18 by rfl)
    (by decide : 18 + i18.len ≤ 86) live st18 ac18 sp
  let s26 := next (put s22 .rax (addr (sat (field m a 0 * field m a 8 + field m a 16)))) 4
  have st22 : step i22 s22 = s26 := by
    rw [selectStep s22 .b .rax .r8 live]
    refine congrArg (fun v => next (put s22 .rax v) 4) ?_
    have hc : Cc.eval .b s22.flags = decide (2^64 ≤ sat (field m a 0 * field m a 8) + field m a 16) :=
      addCarryFlag (capLt (field m a 0 * field m a 8)) (fieldLt m a 16) s18.flags
    simp only [hc,decide_eq_true_eq,show s22.regs.get .r8 = addr top by rfl,
      show s22.regs.get .rax = addr (sat (field m a 0 * field m a 8) + field m a 16) by rfl,capTest,capAdd]
  have pc26 : s26.rip = e.base + addr 26 := by
    change s22.rip + 4 = _
    rw [pc22, BitVec.add_assoc]; rfl
  have p26 := advance hm p22 hcode pc22 (show instrAt 22 = some i22 by rfl)
    (by decide : 22 + i22.len ≤ 86) live st22 (show accessOf i22 s22 = [] by rfl) sp
  let s30 := next (put s26 .rcx (addr (field m a 24))) 4
  have st26 : step i26 s26 = s30 := by
    rw [movMemStep s26 .rcx 24 4 live]
    exact congrArg (fun v => next (put s26 .rcx v) 4) (readAt 24 (by decide))
  have pc30 : s30.rip = e.base + addr 30 := by
    change s26.rip + 4 = _
    rw [pc26, BitVec.add_assoc]; rfl
  have ac26 : accessOf i26 s26 = [⟨false, addr (a.view + 24), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 24) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (24 : Val) = addr (a.view + 24) from (BitVec.ofNat_add _ _).symm]
  have p30 := advance hm p26 hcode pc26 (show instrAt 26 = some i26 by rfl)
    (by decide : 26 + i26.len ≤ 86) live st26 ac26 sp
  let s34 := next { put s30 .rcx (addr (field m a 24 + field m a 32)) with
    flags := Flags.add .q (addr (field m a 24)) (addr (field m a 32)) s30.flags } 4
  have st30 : step i30 s30 = s34 := by
    rw [addStep s30 .rcx 32 live,show s30.regs.get .rcx = addr (field m a 24) by rfl,
      show s30.mem.readSize .q (s30.regs.get .rdi + 32) = addr (field m a 32) from readAt 32 (by decide),
      show addr (field m a 24) + addr (field m a 32) = addr (field m a 24 + field m a 32) from (BitVec.ofNat_add _ _).symm] <;> rfl
  have pc34 : s34.rip = e.base + addr 34 := by
    change s30.rip + 4 = _
    rw [pc30, BitVec.add_assoc]; rfl
  have ac30 : accessOf i30 s30 = [⟨false, addr (a.view + 32), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 32) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (32 : Val) = addr (a.view + 32) from (BitVec.ofNat_add _ _).symm]
  have p34 := advance hm p30 hcode pc30 (show instrAt 30 = some i30 by rfl)
    (by decide : 30 + i30.len ≤ 86) live st30 ac30 sp
  let s38 := next (put s34 .rcx (addr (sat (field m a 24 + field m a 32)))) 4
  have st34 : step i34 s34 = s38 := by
    rw [selectStep s34 .b .rcx .r8 live]
    refine congrArg (fun v => next (put s34 .rcx v) 4) ?_
    have hc : Cc.eval .b s34.flags = decide (2^64 ≤ field m a 24 + field m a 32) :=
      addCarryFlag (fieldLt m a 24) (fieldLt m a 32) s30.flags
    simp only [hc,decide_eq_true_eq,show s34.regs.get .r8 = addr top by rfl,
      show s34.regs.get .rcx = addr (field m a 24 + field m a 32) by rfl,capTest]
  have pc38 : s38.rip = e.base + addr 38 := by
    change s34.rip + 4 = _
    rw [pc34, BitVec.add_assoc]; rfl
  have p38 := advance hm p34 hcode pc34 (show instrAt 34 = some i34 by rfl)
    (by decide : 34 + i34.len ≤ 86) live st34 (show accessOf i34 s34 = [] by rfl) sp
  let s41 := next { put s38 .r9 0 with
    flags := Flags.logic .d 0 (s38.oracle.bits s38.oracle.cursor) s38.flags
    oracle := { s38.oracle with cursor := s38.oracle.cursor + 1 } } 3
  have st38 : step i38 s38 = s41 := clearStep s38 live
  have pc41 : s41.rip = e.base + addr 41 := by
    change s38.rip + 3 = _
    rw [pc38, BitVec.add_assoc]; rfl
  have p41 := advance hm p38 hcode pc38 (show instrAt 38 = some i38 by rfl)
    (by decide : 38 + i38.len ≤ 86) live st38 (show accessOf i38 s38 = [] by rfl) sp
  let s47 := next (put s41 .r10 1) 6
  have st41 : step i41 s41 = s47 := movImmStep s41 .r10 1 live
  have pc47 : s47.rip = e.base + addr 47 := by
    change s41.rip + 6 = _
    rw [pc41, BitVec.add_assoc]; rfl
  have p47 := advance hm p41 hcode pc41 (show instrAt 41 = some i41 by rfl)
    (by decide : 41 + i41.len ≤ 86) live st41 (show accessOf i41 s41 = [] by rfl) sp
  let s50 := next { s47 with flags := Flags.sub .q (addr (sat (field m a 24 + field m a 32))) (addr (sat (field m a 0 * field m a 8 + field m a 16))) s47.flags } 3
  have st47 : step i47 s47 = s50 := cmpStep s47 .rcx .rax live
  have pc50 : s50.rip = e.base + addr 50 := by
    change s47.rip + 3 = _
    rw [pc47, BitVec.add_assoc]; rfl
  have p50 := advance hm p47 hcode pc47 (show instrAt 47 = some i47 by rfl)
    (by decide : 47 + i47.len ≤ 86) live st47 (show accessOf i47 s47 = [] by rfl) sp
  let s54 := next (put s50 .r9 (if later m a then 1 else 0)) 4
  have st50 : step i50 s50 = s54 := by
    rw [selectStep s50 .b .r9 .r10 live]
    refine congrArg (fun v => next (put s50 .r9 v) 4) ?_
    have hc : Cc.eval .b s50.flags = decide (later m a) :=
      below (capLt (field m a 24 + field m a 32)) (capLt (field m a 0 * field m a 8 + field m a 16)) s47.flags
    simp only [hc,decide_eq_true_eq] <;> rfl
  have pc54 : s54.rip = e.base + addr 54 := by
    change s50.rip + 4 = _
    rw [pc50, BitVec.add_assoc]; rfl
  have p54 := advance hm p50 hcode pc50 (show instrAt 50 = some i50 by rfl)
    (by decide : 50 + i50.len ≤ 86) live st50 (show accessOf i50 s50 = [] by rfl) sp
  let s58 := next (put s54 .rax (addr (field m a 40))) 4
  have st54 : step i54 s54 = s58 := by
    rw [movMemStep s54 .rax 40 4 live]
    exact congrArg (fun v => next (put s54 .rax v) 4) (readAt 40 (by decide))
  have pc58 : s58.rip = e.base + addr 58 := by
    change s54.rip + 4 = _
    rw [pc54, BitVec.add_assoc]; rfl
  have ac54 : accessOf i54 s54 = [⟨false, addr (a.view + 40), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 40) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (40 : Val) = addr (a.view + 40) from (BitVec.ofNat_add _ _).symm]
  have p58 := advance hm p54 hcode pc54 (show instrAt 54 = some i54 by rfl)
    (by decide : 54 + i54.len ≤ 86) live st54 ac54 sp
  let s62 := next { put (put s58 .rax (addr (field m a 40 * field m a 48))) .rdx
      (Value.mulPair .q (addr (field m a 40)) (addr (field m a 48))).2 with
    flags := Flags.mulFlags (decide (2^64 ≤ field m a 40 * field m a 48))
      (s58.oracle.bits s58.oracle.cursor) (s58.oracle.bits (s58.oracle.cursor+1))
      (s58.oracle.bits (s58.oracle.cursor+2)) (s58.oracle.bits (s58.oracle.cursor+3)) s58.flags
    oracle := { s58.oracle with cursor := s58.oracle.cursor + 4 } } 4
  have st58 : step i58 s58 = s62 := by
    rw [mulStep s58 48 live,show s58.regs.get .rax = (addr (field m a 40)) by rfl,
      show s58.mem.readSize .q (s58.regs.get .rdi + 48) = (addr (field m a 48)) from readAt 48 (by decide),
      mulLow (fieldLt _ _ _) (fieldLt _ _ _),mulCarry (fieldLt _ _ _) (fieldLt _ _ _)] <;> rfl
  have pc62 : s62.rip = e.base + addr 62 := by
    change s58.rip + 4 = _
    rw [pc58, BitVec.add_assoc]; rfl
  have ac58 : accessOf i58 s58 = [⟨false, addr (a.view + 48), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 48) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (48 : Val) = addr (a.view + 48) from (BitVec.ofNat_add _ _).symm]
  have p62 := advance hm p58 hcode pc58 (show instrAt 58 = some i58 by rfl)
    (by decide : 58 + i58.len ≤ 86) live st58 ac58 sp
  let s66 := next (put s62 .rax (addr (sat (field m a 40 * field m a 48)))) 4
  have st62 : step i62 s62 = s66 := by
    rw [selectStep s62 .b .rax .r8 live]
    refine congrArg (fun v => next (put s62 .rax v) 4) ?_
    have hc : Cc.eval .b s62.flags = decide (2^64 ≤ field m a 40 * field m a 48) := rfl
    simp only [hc,decide_eq_true_eq,show s62.regs.get .r8 = addr top by rfl,
      show s62.regs.get .rax = addr (field m a 40 * field m a 48) by rfl,capTest]
  have pc66 : s66.rip = e.base + addr 66 := by
    change s62.rip + 4 = _
    rw [pc62, BitVec.add_assoc]; rfl
  have p66 := advance hm p62 hcode pc62 (show instrAt 62 = some i62 by rfl)
    (by decide : 62 + i62.len ≤ 86) live st62 (show accessOf i62 s62 = [] by rfl) sp
  let s69 := next { s66 with flags := Flags.sub .q (addr (sat (field m a 40 * field m a 48))) (addr (field m a 0)) s66.flags } 3
  have st66 : step i66 s66 = s69 := by
    rw [cmpSlotStep s66 live, show s66.mem.readSize .q (s66.regs.get .rdi) = addr (field m a 0) from
      (by change e.cpu.mem.readSize .q (e.cpu.regs.get .rdi) = _
          have h := readAt 0 (by decide)
          rw [show e.cpu.regs.get .rdi + addr 0 = e.cpu.regs.get .rdi from BitVec.add_zero _] at h
          exact h)] <;> rfl
  have pc69 : s69.rip = e.base + addr 69 := by
    change s66.rip + 3 = _
    rw [pc66, BitVec.add_assoc]; rfl
  have ac66 : accessOf i66 s66 = [⟨false, addr (a.view + 0), 8⟩] := by
    change [DataAccess.mk false (e.cpu.regs.get .rdi + 0 + 0) 8] = _
    rw [hin,show addr a.view + (0 : Val) = addr a.view from BitVec.add_zero _,show addr a.view + (0 : Val) = addr (a.view + 0) from (BitVec.ofNat_add _ _).symm]
  have p69 := advance hm p66 hcode pc66 (show instrAt 66 = some i66 by rfl)
    (by decide : 66 + i66.len ≤ 86) live st66 ac66 sp
  let s73 := next (put s69 .rax (addr (flag m a))) 4
  have st69 : step i69 s69 = s73 := by
    rw [selectStep s69 .b .rax .r8 live]
    refine congrArg (fun v => next (put s69 .rax v) 4) ?_
    have hc : Cc.eval .b s69.flags = decide (sat (field m a 40 * field m a 48) < field m a 0) :=
      below (capLt _) (fieldLt _ _ _) s66.flags
    simp only [hc,decide_eq_true_eq,flag]
    split <;> rfl
  have pc73 : s73.rip = e.base + addr 73 := by
    change s69.rip + 4 = _
    rw [pc69, BitVec.add_assoc]; rfl
  have p73 := advance hm p69 hcode pc69 (show instrAt 69 = some i69 by rfl)
    (by decide : 69 + i69.len ≤ 86) live st69 (show accessOf i69 s69 = [] by rfl) sp
  let s76 := next { s73 with flags := Flags.sub .q (addr (flag m a)) (addr (top)) s73.flags } 3
  have st73 : step i73 s73 = s76 := cmpStep s73 .rax .r8 live
  have pc76 : s76.rip = e.base + addr 76 := by
    change s73.rip + 3 = _
    rw [pc73, BitVec.add_assoc]; rfl
  have p76 := advance hm p73 hcode pc73 (show instrAt 73 = some i73 by rfl)
    (by decide : 73 + i73.len ≤ 86) live st73 (show accessOf i73 s73 = [] by rfl) sp
  let s80 := next (put s76 .r9 (addr (ref m a))) 4
  have st76 : step i76 s76 = s80 := by
    rw [selectStep s76 .ne .r9 .r10 live]
    refine congrArg (fun v => next (put s76 .r9 v) 4) ?_
    have hc : Cc.eval .ne s76.flags = decide (finalizedHit m a) := present he s73.flags
    simp only [hc,decide_eq_true_eq]
    exact pick m a he
  have pc80 : s80.rip = e.base + addr 80 := by
    change s76.rip + 4 = _
    rw [pc76, BitVec.add_assoc]; rfl
  have p80 := advance hm p76 hcode pc76 (show instrAt 76 = some i76 by rfl)
    (by decide : 76 + i76.len ≤ 86) live st76 (show accessOf i76 s76 = [] by rfl) sp
  let s83 := next { s80 with mem := e.cpu.mem.writeSize .q (addr a.out) (addr (ref m a)) } 3
  have st80 : step i80 s80 = s83 := by
    rw [storeStep s80 live,show s80.regs.get .rsi = addr a.out from hout] <;> rfl
  have pc83 : s83.rip = e.base + addr 83 := by
    change s80.rip + 3 = _
    rw [pc80, BitVec.add_assoc]; rfl
  have ac80 : accessOf i80 s80 = [⟨true, addr a.out, 8⟩] := by
    change [DataAccess.mk true (e.cpu.regs.get .rsi + 0 + 0) 8] = _
    simp [hout]
  have hstored : bytesLoaded rawImage e.base s83.mem := codePreserved e m a ⟨hm,hav⟩ he (addr (ref m a))
  have p83 := advance hm p80 hcode pc80 (show instrAt 80 = some i80 by rfl)
    (by decide : 80 + i80.len ≤ 86) live st80 ac80 sp
  let s85 := next { put s83 .rax 0 with
    flags := Flags.logic .d 0 (s83.oracle.bits s83.oracle.cursor) s83.flags
    oracle := { s83.oracle with cursor := s83.oracle.cursor + 1 } } 2
  have st83 : step i83 s83 = s85 := successStep s83 live
  have pc85 : s85.rip = e.base + addr 85 := by
    change s83.rip + 2 = _
    rw [pc83, BitVec.add_assoc]; rfl
  have p85 := advance hm p83 hstored pc83 (show instrAt 83 = some i83 by rfl)
    (by decide : 83 + i83.len ≤ 86) live st83 (show accessOf i83 s83 = [] by rfl) sp
  have hReadRet : s85.mem.readSize .q (s85.regs.get .rsp) =
      e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    change (e.cpu.mem.writeSize .q (addr a.out) (addr (ref m a))).readSize .q (e.cpu.regs.get .rsp) = _
    exact retReadPreserved e m a ⟨hm, hav⟩ he (addr (ref m a))
  let final := { put s85 .rsp (e.cpu.regs.get .rsp + 8) with
    rip := e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) }
  have hs64 : s85.regs.get .rsp = e.cpu.regs.get .rsp := sp
  have hfinal : step i85 s85 = final := by
    rw [returnStep s85 live (by rw [hReadRet]; exact hav.returnCanonical), hReadRet, hs64]
  have pFinal := advance hm p85 hstored pc85 (show instrAt 85 = some i85 by rfl)
    (by decide : 85 + i85.len ≤ 86) live hfinal
    (show accessOf i85 s85 = [⟨false, e.cpu.regs.get .rsp, 8⟩] by
      change [DataAccess.mk false (e.cpu.regs.get .rsp) 8] = _
      rfl) sp

  refine ⟨⟨final,?_,?_,?_,?_,live⟩⟩
  · simpa only [path,program,footprint,List.map_cons,List.map_nil,List.nil_append,
      List.append_nil,List.cons_append] using pFinal
  · rfl
  · rfl
  · refine ⟨⟨rfl,rfl,?_,?_⟩,rfl⟩
    · exact regsPreserved (s := final) (t := e.cpu) rfl rfl rfl rfl rfl rfl
    · exact hav.direction
end Lantern.Proofs.X86_64.lantern_sidecar_time
