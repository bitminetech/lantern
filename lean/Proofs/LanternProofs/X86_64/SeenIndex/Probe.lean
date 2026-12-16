import LanternProofs.X86_64.SeenIndex.Digest

namespace Lantern.X86_64.SeenIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenIndex Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

variable {l : Layout} {T : Index}

theorem cmpCell {mem : Mem} (h : At e s 106 mem) (eq : t = step op106 s)
    (p : Nat) (loc : s.regs.get .r11 + s.regs.get .r9 * 4 = addr p) (fit : Fits p 4)
    (val : u32At mem.read p = n) :
    At e t 111 mem ∧ t.regs = s.regs ∧ Cc.eval .e t.flags = decide (n = 0) ∧
      accessOf op106 s = [⟨false,addr p,4⟩] := by
  have te : step op106 s = (s.setFlags (Flags.sub .d
      (s.mem.readSize .d (s.regs.get .r11 + s.regs.get .r9 * 4)) 0 s.flags)).setRip (s.rip+5) := by
    have hlive : s.stopped = false := by simp [Cpu.stopped,h.live]
    simp [X86.step,op106,hlive,Op.lockIllegal,wellFormed2,Operand.isMem,getReg_q,Cpu.readOperand,
      Cpu.writeOperand,Cpu.readMem,Ea.addr,Ea.offset,trunc_q,show Scale.s4.toVal = 4 from rfl] <;> rfl
  have hn := narrow mem.read p
  rw [val] at hn
  have load : mem.readSize .d (addr p) = addr n := by
    apply BitVec.eq_of_toNat_eq
    change (mem.readN (addr p) 4).toNat = _
    rw [readN_toNat_eq_readLE mem mem.read p 4 (fun _ => rfl) fit (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)]
    exact val
  rw [eq,te]
  refine ⟨h.same (len := 5) h.live rfl rfl (fun _ _ _ _ _ _ _ _ _ _ => rfl) rfl rfl,rfl,?_,?_⟩
  · have tr : Value.trunc .d (addr n) = addr n := by
      apply BitVec.eq_of_toNat_eq
      change ((addr n) &&& (BitVec.ofNat 64 (2^32-1))).toNat = _
      rw [BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64),
        Nat.mod_eq_of_lt (by decide : 2^32-1 < 2^64),Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt hn]
    rw [loc,h.memory,load]
    apply Bool.eq_iff_iff.mpr
    simp [Cpu.setRip,Cpu.setFlags,Cc.eval,Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,tr]
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : n < 2^64)];rfl
  · rw [← loc];simp [accessOf,dataAccesses,operandAccess,op106,Ea.addr,Ea.offset,show Scale.s4.toVal = 4 from rfl] <;> rfl

def probeLog (e : Env) := [(e.base+addr 103,op103),(e.base+addr 106,op106),(e.base+addr 111,op111)]
def probeData (l : Layout) (h : Lantern.Reference.Address) : List DataAccess :=
  [⟨false,addr (l.cell (l.slot h).toNat),4⟩]

theorem inspectCell (hv : Valid l a) (ha : admitted e m a) {s103 : Cpu}
    (b : Cursor e a l i h s103 103) (c : Installed m l s103.mem.read T) :
    ∃ u, Cursor e a l i (l.slot h) u (if T (l.slot h).toNat = 0 then 118 else 113) ∧
      Installed m l u.mem.read T ∧ Path e m a s103 u (probeLog e) (probeData l h) := by
  have H103 := b.live
  obtain ⟨s106,e103⟩ : ∃ t, t = step op103 s103 := ⟨_,rfl⟩
  obtain ⟨H106,v106,r106⟩ := step103 H103 e103
  obtain ⟨s111,e106⟩ : ∃ t, t = step op106 s106 := ⟨_,rfl⟩

  have ptr : s106.regs.get .r11 + s106.regs.get .r9 * 4 = addr (l.cell (l.slot h).toNat) := by
    rw [r106 _ (by decide),v106,b.ix,b.mask,b.tab,slot_eq,BitVec.shiftLeft_eq_mul_twoPow];rfl
  obtain ⟨H111,r111,fl,acc106⟩ := cmpCell H106 e106 _ ptr (hv.cellFit (hv.slotLt h)) (c.data _ (hv.slotLt h))
  obtain ⟨s113,e111⟩ : ∃ t, t = step op111 s111 := ⟨_,rfl⟩

  have code : bytesLoaded (imageBytes a.preset) e.base s111.mem := by rw [H111.memory];exact b.code
  obtain ⟨J,r113⟩ := jump (j := 118) H111.self code .e 5 e111 _ fl (by decide)
    (by cases a.preset <;> decide)
  refine ⟨s113,⟨J.self,by rw [J.memory];exact code,?_,?_,?_,?_,?_,?_⟩,by rw [J.memory,H111.memory];exact c,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r113,r111,r106,v106,b.tab,b.mask,b.ptr,b.num,b.lim,b.ix,Layout.slot]
  intro _ _ run
  have run := prepend ha H111 (by rw [H111.memory];exact b.code) (enc111 _).1 (enc111 _).2 e111 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H106 (by rw [H106.memory];exact b.code) (enc106 _).1 (enc106 _).2 e106 rfl rfl rfl acc106 run
  have run := prepend ha H103 (by rw [H103.memory];exact b.code) (enc103 _).1 (enc103 _).2 e103 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenIndex
