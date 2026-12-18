import LanternProofs.X86_64.ProduceSlashed.Decide
namespace Lantern.X86_64.ProduceSlashed

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ProduceSlashed Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Lantern.Proofs.X86_64.lantern_node_eth1_check
  (slot sp retAddr push pop subSp addSp moveSp pushState popState pushStep popStep subStep addStep
    savedWords frameMemory frameWord frameReturnWord stackHeight writeOutside)

variable {e : Env} {m : Memory} {a : Args} {s b : Cpu} {i : Nat}

variable {p : Nat} {z : Record} {rs : List Record} {mem : Mem}

def zeroPath (e : Env) : Path := ⟨[(e.base+addr 26,i11), (e.base+addr 29,i12), (e.base+addr 99,i34), (e.base+addr 101,i35)],[],[]⟩
def onePath (e : Env) : Path := ⟨[(e.base+addr 103,i36)],[],[]⟩

def trace (e : Env) (m : Memory) (a : Args) : Nat → List Record → Path
  | _,[] => zeroPath e
  | p,z::rs => (testPath e m a p z).join
      (if hit a.key z then onePath e else (advancePath e p).join (trace e m a (p+stride z) rs))

structure Emit (e : Env) (a : Args) (s : Cpu) (n : Nat) : Prop where
  atPC : At e s 108 s.mem
  frame : Frame e a s.mem
  out : s.regs.get .r13 = addr a.out
  value : s.regs.get .rax = addr n

theorem zero (ha : admitted e m a) (h : Core e a s 26 p []) :
    ∃ t, Emit e a t 0 ∧ Travel e m a s t (zeroPath e) := by
  obtain ⟨H11,M,_,_,R11_r12,R11_r13⟩ := h
  let s11 := s
  obtain ⟨s12,E12⟩ : ∃ t, t = step i11 s11 := ⟨_,rfl⟩
  have F12 := prepend ha H11.live H11.pc (loaded ha H11 M) (op := i11) rfl (by decide)
    E12 rfl rfl rfl (items := []) rfl (heightAt H11.sp (by decide))
  obtain ⟨H12,D12,K12⟩ := i11Write H11 E12
  obtain ⟨s13,E13⟩ : ∃ t, t = step i12 s12 := ⟨_,rfl⟩
  have F13 := prepend ha H12.live H12.pc (loaded ha H12 M) (op := i12) rfl (by decide)
    E13 rfl rfl rfl (items := []) rfl (heightAt H12.sp (by decide))
  have flag12 : Cc.eval .e s12.flags = true := by
    rw [D12,R11_r12,testZero];rfl
  obtain ⟨H13,K13,_⟩ := jump12 ha H12 M E13 true flag12
  let s34 := s13
  have H34 : At e s34 99 s.mem := H13
  obtain ⟨s35,E35⟩ : ∃ t, t = step i34 s34 := ⟨_,rfl⟩
  have F35 := prepend ha H34.live H34.pc (loaded ha H34 M) (op := i34) rfl (by decide)
    E35 rfl rfl rfl (items := []) rfl (heightAt H34.sp (by decide))
  obtain ⟨H35,V35,K35⟩ := i34Write H34 E35
  obtain ⟨s36,E36⟩ : ∃ t, t = step i35 s35 := ⟨_,rfl⟩
  have F36 := prepend ha H35.live H35.pc (loaded ha H35 M) (op := i35) rfl (by decide)
    E36 rfl rfl rfl (items := []) rfl (heightAt H35.sp (by decide))
  obtain ⟨H36,K36⟩ := jump35 ha H35 M E36
  refine ⟨s36,⟨H36.current,H36.memory.symm ▸ M,?_,?_⟩,?_⟩
  · rw [K36,K35 .r13 (by decide)]
    change s13.regs.get .r13 = _
    rw [K13,K12,R11_r13]
  · rw [K36,V35];rfl
  intro tr xs names tail
  exact F12 (F13 (F35 (F36 tail)))

theorem one (ha : admitted e m a) (h : Core e a s 103 p rs) :
    ∃ t, Emit e a t 1 ∧ Travel e m a s t (onePath e) := by
  obtain ⟨H36,M,_,_,_,R36_r13⟩ := h
  let s36 := s
  obtain ⟨s37,E37⟩ : ∃ t, t = step i36 s36 := ⟨_,rfl⟩
  have F37 := prepend ha H36.live H36.pc (loaded ha H36 M) (op := i36) rfl (by decide)
    E37 rfl rfl rfl (items := []) rfl (heightAt H36.sp (by decide))
  obtain ⟨H37,V37,K37⟩ := i36Write H36 E37
  refine ⟨s37,⟨H37.current,H37.memory.symm ▸ M,?_,V37⟩,?_⟩
  · rw [K37 .r13 (by decide),R36_r13]
  intro tr xs names tail
  exact F37 tail

theorem scan (ha : admitted e m a) (he : Entry m a) (cur : Cursor m a p rs)
    (h : Core e a s 26 p rs) :
    ∃ t, Emit e a t (search a.key rs).toNat ∧ Travel e m a s t (trace e m a p rs) := by
  induction rs generalizing p s with
  | nil => exact zero ha h
  | cons z rs ih =>
    obtain ⟨u,cu,w⟩ := test ha he cur h
    rw [trace]
    have eq : search a.key (z::rs) = (hit a.key z || search a.key rs) := by simp [search]
    cases ht : hit a.key z with
    | true =>
      rw [ht,ite_eq_left rfl] at cu
      rw [ite_eq_left rfl,eq,ht,Bool.true_or]
      obtain ⟨t,done,walk⟩ := one ha cu
      exact ⟨t,done,w.join walk⟩
    | false =>
      rw [ht,ite_eq_right (by decide)] at cu
      rw [ite_eq_right (by decide),eq,ht,Bool.false_or]
      obtain ⟨v,cv,w'⟩ := advance ha he cur cu
      obtain ⟨t,done,walk⟩ := ih cur.next cv
      exact ⟨t,done,w.join (w'.join walk)⟩

def finishPath (e : Env) (a : Args) : Path :=
  ⟨[(e.base+addr 108,i37), (e.base+addr 112,i38), (e.base+addr 114,i39), (e.base+addr 118,i40), (e.base+addr 120,i41), (e.base+addr 122,i42), (e.base+addr 124,i43), (e.base+addr 126,i44), (e.base+addr 127,i45), (e.base+addr 128,i46)],
   [⟨true,addr a.out,8⟩,⟨false,slot e 48,8⟩,⟨false,slot e 40,8⟩,⟨false,slot e 32,8⟩,⟨false,slot e 24,8⟩,⟨false,slot e 16,8⟩,⟨false,slot e 8,8⟩,⟨false,slot e 0,8⟩],[]⟩

def allPath (e : Env) (m : Memory) (a : Args) :=
  (initPath e a).join ((trace e m a a.records a.draft).join (finishPath e a))

def Complete (e : Env) (m : Memory) (a : Args) (s : Cpu) (l : Path) :=
  Runs e m a s l.ops l.data l.names

theorem finish (ha : admitted e m a) (he : Entry m a) (h : Emit e a s (ref a)) :
    Complete e m a s (finishPath e a) := by
  obtain ⟨H37,M,R37_r13,V37⟩ := h
  let s37 := s
  obtain ⟨s38,E38⟩ : ∃ t, t = step i37 s37 := ⟨_,rfl⟩
  have L37 : (s37.regs.get .r13) = addr a.out := by
    rw [R37_r13] <;> simp [addr,BitVec.ofNat_add] <;> rfl
  have A37 : accessOf i37 s37 = [⟨true,addr a.out,8⟩] := by
    simp [accessOf,dataAccesses,operandAccess,i37,Ea.addr,Ea.offset]
    simpa [addr,BitVec.add_assoc] using L37
  have F38 := prepend ha H37.live H37.pc (loaded ha H37 M) (op := i37) rfl (by decide)
    E38 rfl rfl rfl A37 (heightAt H37.sp (by decide))
  obtain ⟨H38,K38⟩ := i37Write H37 E38
  rw [L37,V37] at H38
  have M' := M.store he (addr (ref a))
  obtain ⟨s39,E39⟩ : ∃ t, t = step i38 s38 := ⟨_,rfl⟩
  have F39 := prepend ha H38.live H38.pc (loaded ha H38 M') (op := i38) rfl (by decide)
    E39 rfl rfl rfl (items := []) rfl (heightAt H38.sp (by decide))
  obtain ⟨H39,V39,K39⟩ := i38Write H38 E39
  have res : spec.result m a (0#64).toNat (s.mem.writeSize .q (addr a.out) (addr (ref a))).read := by
    have small : ref a < 2^64 := by unfold ref;cases search a.key a.draft <;> decide
    exact ⟨rfl,small,(readLE_write8 s.mem a.out (addr (ref a)) he.outFit).trans (Nat.mod_eq_of_lt small)⟩
  have tail := depart ha (i := 114) H39 M' V39 res (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  exact F38 (F39 tail)

theorem execution (e : Env) (m : Memory) (a : Args) (he : Entry m a) (ha : admitted e m a) :
    Complete e m a e.cpu (allPath e m a) := by
  obtain ⟨s,h,w⟩ := start ha he
  obtain ⟨t,done,walk⟩ := scan ha he (Cursor.startAt he) h
  exact w (walk (finish ha he done))

end Lantern.X86_64.ProduceSlashed
