import LanternReference.AncestorCall
import LanternProofs.X86_64.BuilderPaymentQuorum.Chunk
import LanternProofs.X86_64.SidecarFulu.Resume


namespace Lantern.Proofs.X86_64.SidecarFulu

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.VerifyDataColumnSidecar
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem


open Lantern.Reference.GetAncestor (Slots loc word byte address location)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000


open BuilderPaymentQuorum (Clean Saved run_mono run_append bytesLoaded_of_agree offset_lt)
variable {g : Bool} {e : Contract.Env} {m : Memory} {a : Args} {c : Val}
  {s t f : Cpu} {xs : List (Nat × Val)}

theorem topLoc (g : Bool) (e : Contract.Env) : low g e + addr (depth g - 8) = caller e := by
  unfold low caller rsp;bv_omega

theorem atByte {d j : Nat} (h : Layout g e a c) (v : Valid e m a)
    (hd : d+8 ≤ depth g) (hj : j < 8) :
    (low g e + addr d + addr j).toNat = (low g e).toNat+d+j := by
  have hf := lowFit h v
  rw [← address (low g e) d,addr,addr,← BitVec.ofNat_add,BitVec.toNat_ofNat]
  unfold Fits at hf
  unfold loc
  exact Nat.mod_eq_of_lt (by omega)


theorem intact {mem : Mem} (h : Layout g e a c) (v : Valid e m a) (fr : Frame g e a m mem xs) :
    mem.readSize .q (caller e) = e.cpu.mem.readSize .q (caller e) := by
  apply BuilderPaymentQuorum.readSize_eq_of_agree
  intro j hj
  rw [← topLoc g e]
  have hd : depth g - 8 + 8 ≤ depth g := by cases g <;> decide
  have eq := atByte h v hd hj

  apply fr.outer <;> rw [eq] <;> unfold depth <;> omega

structure Final (e : Contract.Env) (m : Memory) (a : Args) (f : Cpu) (k : Nat) : Prop where
  ret : Returned e f
  keep : fp f = fp e.cpu
  ok : (f.regs.get .rax).toNat = Status.OK
  held : HoldsU64 f.mem.read a.out k
  frame : ∀ p, ¬stack e p → ¬Within a.out 8 p → f.mem.read p = m p

def lastTrace (e : Contract.Env) := [row e 103 f103, row e 105 f105, row e 109 f109]
theorem finish (h : Layout g e a c) (v : Valid e m a) {k : Nat}
    {s103 : Cpu} (u : Ready g e m a s103 103 xs k) :
    ∃ f, Final e m a f k ∧ Chunk e e s103 f (lastTrace e) [] [] [] := by
  have ra := intact h v u.cells
  have l103 := u.live
  have clean := Frame.clean v u.cells
  have pc103 := u.pc
  have save103 := u.save
  obtain ⟨s105,q103⟩ : ∃ t, t = X86.step f103 s103 := ⟨_,rfl⟩

  have facts := step_xor_eax s103 l103
  dsimp only at facts
  erw [← q103] at facts
  obtain ⟨l105,p105,m105,ip105,df105,val105,reg105⟩ := facts
  have save105 := saveOther (r := .rax) (by simp [sysvCalleeSaved]) save103 reg105
  have pc105 := ip105.trans (pcAdd pc103 2)
  have sp105 := (reg105 .rsp (by decide)).trans u.sp
  have c103 := single (viewer := e) (off := 103) (i := f103) h v (clean) pc103
    (by cases g <;> rfl) (by change 105 ≤ 110;decide) l103 q103 (Visible.bound u)
    [] [] [] rfl rfl rfl
  obtain ⟨s109,q105⟩ : ∃ t, t = X86.step f105 s105 := ⟨_,rfl⟩

  have facts := step_add_rsp s105 l105
  dsimp only at facts
  erw [← q105] at facts
  obtain ⟨l109,p109,m109,ip109,df109,val109,reg109⟩ := facts
  have save109 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) save105 reg109
  have pc109 := ip109.trans (pcAdd pc105 4)

  have sp109 : s109.regs.get .rsp = caller e := by
    rw [val109,sp105,bpSub];unfold caller;bv_omega
  have c105 := single (viewer := e) (off := 105) (i := f105) h v (by rw [m105];exact clean) pc105
    (by cases g <;> rfl) (by change 109 ≤ 110;decide) l105 q105 (depth56 (sp105.trans (bpSub _ _)))
    [] [] [] rfl rfl rfl

  have can : canonical (s109.mem.readSize .q (s109.regs.get .rsp)) = true := by
    rw [sp109,m109,m105,ra];exact v.returnCanonical
  obtain ⟨s110,q109⟩ : ∃ t, t = X86.step f109 s109 := ⟨_,rfl⟩

  have facts := step_ret_q s109 l109 can
  dsimp only at facts
  erw [← q109] at facts
  obtain ⟨l110,p110,m110,ip110,df110,val110,reg110⟩ := facts
  have save110 := saveOther (r := .rsp) (by simp [sysvCalleeSaved]) save109 reg110
  have c109 := single (viewer := e) (off := 109) (i := f109) h v (by rw [m109,m105];exact clean) pc109
    (by cases g <;> rfl) (by change 110 ≤ 110;decide) l109 q109 (depth0 sp109)
    [] [] [] (by rw [visibleOne (b := s109.regs.get .rsp) (by rfl),sp109,← topLoc g e];exact masked h v 64 (by change 72 ≤ 72;decide)) rfl rfl

  refine ⟨s110,⟨⟨?_,?_,save110,?_⟩,?_,?_,?_,?_⟩,c103.join (c105.join c109)⟩
  · rw [ip110,sp109,m109,m105,ra]
  · rw [val110,sp109];rfl
  · rw [df110,df109,df105,u.df]
  · exact p110.trans (p109.trans (p105.trans u.keep))
  · rw [reg110 _ (by decide),reg109 _ (by decide),val105];rfl
  · rw [m110,m109,m105];exact u.held
  · rw [m110,m109,m105];exact u.cells.outside

end Lantern.Proofs.X86_64.SidecarFulu
