import LanternProofs.RISCV64.SidecarFulu.Close
noncomputable section
set_option maxRecDepth 262144

namespace Lantern.Proofs.RISCV64.SidecarFulu

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Lantern.Models
open Lantern.Models.RISCV64
open Lantern.Reference
open Lantern.Contract
open Lantern.Proofs.RISCV64
open Lantern.Proofs.RISCV64.Contract
open Lantern.Proofs.RISCV64.Helpers
open Lantern.Proofs.RISCV64.SailData
open Lantern.Proofs.RISCV64.SailData.Mem

open Lantern.Reference.VerifyDataColumnSidecar
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

open _root_.Lantern.RISCV64.lantern_get_total_active_balance (isRet isCall mkEvent)
set_option maxRecDepth 120000

open Lantern.RISCV64.lantern_get_builder_bid_limit (adjustFrame retireAdjustFrame retireSaveSlot
  retireLoadSlot retireFrameReturn)
open Lantern.Reference (Address)

variable {g : Bool} {e : Env} {m : Lantern.Reference.Memory} {a : Args} {l : Site}
    {u v w : SailMachine} {s t f : CPU} {i n : Nat}

def buf (e : Env) := (e.cpu.reg 2#5).toNat - 128
def fixed (r : Reg) := r = 3 ∨ r = 4 ∨ r = 8 ∨ r = 27
instance (r : Reg) : Decidable (fixed r) := by unfold fixed;infer_instance

theorem frameStack (v : Valid e m a) (q : Addr) :
    Within (buf e) 128 q ↔ stack e q := by
  have ram := v.stackRAM
  unfold Within stack buf
  rw [v.stackBound]
  change _ ≤ _ ∧ _ < _ ↔ (e.cpu.reg 2#5).toNat - 128 ≤ _ ∧ _ < (e.cpu.reg 2#5).toNat
  change 0x80000000+128 ≤ (e.cpu.reg 2#5).toNat ∧ _ at ram
  omega

theorem frameEntry (h : Layout g e a l) (v : Valid e m a) : FrameEntry g e.base l (buf e) e.cpu := by
  have rm : 0x80000000+128 ≤ (e.cpu.reg 2#5).toNat ∧ (e.cpu.reg 2#5).toNat ≤ 0x100000000 := v.stackRAM
  have al : (e.cpu.reg 2#5).toNat % 16 = 0 := v.spAligned
  refine ⟨?_,?_,?_,?_,?_,v.raEven⟩
  · unfold buf
    rw [Nat.sub_add_cancel (by omega),addr,BitVec.ofNat_toNat];rfl
  · unfold buf;omega
  · unfold buf
    have eq := Nat.mod_eq_of_lt (by omega : (e.cpu.reg 2#5).toNat-128 < 2^64)
    constructor <;> rw [BitVec.toNat_ofNat,eq] <;> omega
  · unfold Fits buf;omega
  · intro q hq
    have st := (frameStack v q).mp hq
    refine ⟨fun leaf => (h.perm _ leaf).1 st,?_⟩
    have a := (v.stackApart _ st).1
    rwa [image,h.text] at a

structure Safe (e : Env) (m : Lantern.Reference.Memory) (a : Args) (s : CPU) : Prop where
  sp : s.reg 2#5 = addr (buf e)
  kept : ∀ r, fixed r → s.reg r = e.cpu.reg r
  saved : SavedFrame e.cpu (buf e) 11 s
  outside : ∀ q, ¬Within (buf e) 128 q → ¬Within a.out 8 q → s.mem q = m q

structure Ready (g : Bool) (e : Env) (m : Lantern.Reference.Memory) (a : Args) (l : Site)
    (u : SailMachine) (s : CPU) (i : Nat)  : Prop extends Safe e m a s where
  act : Active g e.base l u s
  pc : s.pc = e.base + addr i

def Plain (s t : CPU) (r : Reg) := t.mem = s.mem ∧ ∀ j, j ≠ r → t.reg j = s.reg j

theorem plainPut (s : CPU) (n : Nat) (r : Reg) (x : Addr) :
    Plain s (cpuPut (cpuAdvance s n) r x) r :=
  ⟨by rw [cpuPut_mem,cpuAdvance_mem],fun j h => SidecarGloas.putOther s n r j x h⟩

theorem byPut (s : CPU) (n : Nat) {r : Reg} (x : Addr) (hr : r ≠ 0) :
    (cpuPut (cpuAdvance s n) r x).reg r = x := by
  rw [cpuPut_reg,ite_eq_right hr,ite_eq_left rfl]

theorem Safe.move {r : Reg} (safe : Safe e m a s) (plain : Plain s t r)
    (hsp : r ≠ 2#5) (nf : ¬fixed r) : Safe e m a t := by
  refine ⟨(plain.2 _ (Ne.symm hsp)).trans safe.sp,
    fun j hj => (plain.2 j (fun h => nf (h ▸ hj))).trans (safe.kept j hj),?_,?_⟩
  · intro j hj;rw [plain.1];exact safe.saved j hj
  · intro q w x;rw [plain.1];exact safe.outside q w x

theorem Safe.read (v : Valid e m a) (he : Entry m a) (safe : Safe e m a s)
    (p : Addr) (hp : readable m a p) : s.mem p = m p := by
  refine safe.outside p (fun q => (v.stackApart p ((frameStack v p).mp q)).2.1 hp) ?_
  have si := he.sideApart
  have src := he.sourceApart
  unfold readable Within at hp
  unfold Apart at si src
  unfold Within
  omega

def startTrace (e : Env) := row e.base (addr (buf e+128)) 0 :: saveEvents e.base (buf e) 11 (by decide)

theorem start (h : Layout g e a l) (v : Valid e m a) :
    ∃ u s, Ready g e m a l u s 24 ∧ s.reg 10#5 = addr a.sidecar ∧
      s.reg 11#5 = addr a.source ∧ s.reg 12#5 = addr a.out ∧
      Segment e.sail e.cpu u s (startTrace e) := by
  have pl := v.placed
  rw [h.placed] at pl
  have act : Active g e.base l e.sail e.cpu :=
    ⟨pl.1,pl.2.1,h.board.mp v.board,h.view.mp v.view,pl.2.2⟩
  have ha := frameEntry h v
  obtain ⟨u,s,_,hu,pc,sp,mem,reg,obs⟩ := openStack act ha (by simpa [h.entry] using v.pc)
  obtain ⟨w,t,hw,ip,r,saved,frame,seg⟩ := saveFrame ha hu sp 11 (by decide) pc
  have kept (j : Reg) (ne : j ≠ 2#5) := (r j).trans (reg _ ne)
  refine ⟨w,t,⟨⟨(r _).trans sp,?_,?_,?_⟩,hw,ip⟩,?_,?_,?_,obs.join seg⟩
  · intro j hj
    exact kept _ (by rintro rfl;exact (by decide : ¬fixed 2#5) hj)
  · intro j hj
    have ne : ∀ k : Fin 11, savedRegister k ≠ 2#5 := by decide
    exact (saved j hj).trans (reg _ (ne j))
  · intro q ns _
    rw [frame _ ns,mem];exact v.memory _
  · exact (kept _ (by decide)).trans (v.argRegs 0 (by simp [argsList]))
  · exact (kept _ (by decide)).trans (v.argRegs 1 (by simp [argsList]))
  · exact (kept _ (by decide)).trans (v.argRegs 2 (by simp [argsList]))

end Lantern.Proofs.RISCV64.SidecarFulu
