import LanternProofs.X86_64.lantern_node_protocol.Method

namespace Lantern.Proofs.X86_64.lantern_node_protocol

open X86 Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.NodeProtocol Lantern.Models
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.StoreSlotDivision (Word)

set_option maxRecDepth 4096
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

open Lantern.Proofs.NodeProtocol

def encodeTrace : List Nat := [121, 127, 131, 135, 139, 143, 146, 151, 154, 158, 161]

theorem doEncode {e : Env} {m : Memory} {a : Args}
    (ha : admitted e m a) {s121 : Cpu}
    (p121 : At e s121 121)
    (hw : get s121 .r10 = validMask (addr (key m a)))
    (hu : get s121 .rcx = selected (addr (key m a)) <<< 1)
    (hb : get s121 .rdx = methodWord (addr (key m a))) :
    ∃ t, At e t 164 ∧
      get t .rdx = addr (resultWord m a) ∧
      get t .r9 = addr (resultSize m a) ∧
      Fragment a.preset e s121 t encodeTrace [] := by
  let s127 := next (put s121 .r8 (577)) 6
  have p127 : At e s127 127 := (p121.write (d := .r8) (by simp [kept,sysvCalleeSaved]) _).next 6
  have w121 := single (acs := []) (i := literal .r8 577 6) ha p121 rfl (by decide)
    (show step (literal .r8 577 6) s121 = s127 from literalStep _ _ _ _ p121.frame.live) rfl ⟨rfl,rfl⟩
  let s131 := shifted s127 .shl .r8 12 (get s127 .r8 <<< 12) 4
  have p131 : At e s131 131 := p127.shiftedAt .shl (r := .r8) (by simp [kept,sysvCalleeSaved]) 12 _ 4
  have w127 := single (acs := []) (i := fixed .shl .r8 12 4) ha p127 rfl (by decide)
    (show step (fixed .shl .r8 12 4) s127 = s131 from shlStep _ .r8 12 12 4 p127.frame.live rfl (by decide)) rfl ⟨rfl,rfl⟩
  let s135 := addResult s131 .r8 (127) 4
  have p135 : At e s135 135 := p131.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w131 := single (acs := []) (i := binImm .add .r8 127) ha p131 rfl (by decide)
    (show step (binImm .add .r8 127) s131 = s135 from addImmStep _ _ _ p131.frame.live) rfl ⟨rfl,rfl⟩
  let s139 := addResult s135 .r8 (127) 4
  have p139 : At e s139 139 := p135.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w135 := single (acs := []) (i := binImm .add .r8 127) ha p135 rfl (by decide)
    (show step (binImm .add .r8 127) s135 = s139 from addImmStep _ _ _ p135.frame.live) rfl ⟨rfl,rfl⟩
  let s143 := addResult s139 .r8 (6) 4
  have p143 : At e s143 143 := p139.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w139 := single (acs := []) (i := binImm .add .r8 6) ha p139 rfl (by decide)
    (show step (binImm .add .r8 6) s139 = s143 from addImmStep _ _ _ p139.frame.live) rfl ⟨rfl,rfl⟩
  let s146 := byCountR s143 ((get s143 .rcx).toNat % 64)
  have p146 : At e s146 146 := p143.byCountRAt _
  have w143 := single (acs := []) (i := dynamicR) ha p143 rfl (by decide)
    (show step (dynamicR) s143 = s146 from dynamicRStep _ p143.frame.live) rfl ⟨rfl,rfl⟩
  let s151 := next (put s146 .rcx (3)) 5
  have p151 : At e s151 151 := (p146.write (d := .rcx) (by simp [kept,sysvCalleeSaved]) _).next 5
  have w146 := single (acs := []) (i := literal .rcx 3 5) ha p146 rfl (by decide)
    (show step (literal .rcx 3 5) s146 = s151 from literalStep _ _ _ _ p146.frame.live) rfl ⟨rfl,rfl⟩
  let s154 := lowResult s151
  have p154 : At e s154 154 := p151.low
  have w151 := single (acs := []) (i := binReg .and .r8 .rcx) ha p151 rfl (by decide)
    (show step (binReg .and .r8 .rcx) s151 = s154 from lowStep _ p151.frame.live) rfl ⟨rfl,rfl⟩
  let s158 := addResult s154 .r8 (1) 4
  have p158 : At e s158 158 := p154.add (d := .r8) (by simp [kept,sysvCalleeSaved]) _ _
  have w154 := single (acs := []) (i := binImm .add .r8 1) ha p154 rfl (by decide)
    (show step (binImm .add .r8 1) s154 = s158 from addImmStep _ _ _ p154.frame.live) rfl ⟨rfl,rfl⟩
  let s161 := maskResult s158
  have p161 : At e s161 161 := p158.mask
  have w158 := single (acs := []) (i := binReg .and .r8 .r10) ha p158 rfl (by decide)
    (show step (binReg .and .r8 .r10) s158 = s161 from maskStep _ p158.frame.live) rfl ⟨rfl,rfl⟩
  let s164 := next (put s161 .r9 (get s161 .r8)) 3
  have p164 : At e s164 164 := (p161.write (d := .r9) (by simp [kept,sysvCalleeSaved]) _).next 3
  have w161 := single (acs := []) (i := copyReg .r9 .r8) ha p161 rfl (by decide)
    (show step (copyReg .r9 .r8) s161 = s164 from movStep _ _ _ p161.frame.live) rfl ⟨rfl,rfl⟩
  have all := ((((((((((w121.append w127).append w131).append w135).append w139).append w143).append w146).append w151).append w154).append w158).append w161)
  refine ⟨s164,p164,?_,?_,all⟩
  · rw [show addr (resultWord m a) = methodWord (addr (key m a)) from (Lantern.Proofs.NodeProtocol.decode (key m a) (DbSize.u64At_lt _ _)).1.symm]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s127,s131,s135,s139,s143,s146,s151,s154,s158,s161,s164,hw,hu,hb] <;> rfl
  · rw [show addr (resultSize m a) = versionWord (addr (key m a)) from (Lantern.Proofs.NodeProtocol.decode (key m a) (DbSize.u64At_lt _ _)).2.1.symm]
    simp (config := {decide := true}) only [readPutSame,readPutOther,readNext,readAdd,readSub,readShifted,readCountR,readMask,readChoose,readApplyMask,readLow,readUnite,s127,s131,s135,s139,s143,s146,s151,s154,s158,s161,s164,hw,hu,hb] <;> rfl

end Lantern.Proofs.X86_64.lantern_node_protocol
