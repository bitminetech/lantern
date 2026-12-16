import LanternProofs.X86_64.SeenAddKey.Copy

namespace Lantern.X86_64.SeenAddKey

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.SeenProbe Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

set_option linter.unusedSimpArgs false

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Lantern.Reference.ProduceCopyBits (Write inRange cwWithin)


variable {e : Env} {s t : Cpu} {m : Memory} {a : Args} {j i k n : Nat} {h : Lantern.Reference.Address}

def locateLog (e : Env) := [(e.base+addr 76,op76),(e.base+addr 80,op80),(e.base+addr 83,op83),(e.base+addr 87,op87),
    (e.base+addr 91,op91)]
def locateData (a : Args) : List DataAccess :=
  [⟨false,addr (a.seen+16),8⟩,⟨false,addr (a.seen+8),8⟩]

theorem locate (he : Entry .add m a) (ha : admitted e m a) {s76 : Cpu}
    (b : Row e a m (slot m a h) s76 76) :
    ∃ u, Copying e m a h u 94 0 ∧ Path e m a s76 u (locateLog e) (locateData a) := by
  have H76 := b.live
  have fixed : 112 ≤ a.extent := he.geom.fixedFits
  have fit := he.geom.extentFits
  have mem : e.cpu.mem.read = m := funext ha.2.2.memory
  unfold Fits at fit
  obtain ⟨s80,e76⟩ : ∃ t, t = step op76 s76 := ⟨_,rfl⟩
  have ptr76 : s76.regs.get .rdi + addr 16 = addr (a.seen+16) := by rw [b.seen,← BitVec.ofNat_add]
  obtain ⟨H80,v80,r80⟩ := read76 H76 e76 _ (count m a) ptr76 he.counterFit (by rw [mem];rfl)
  have acc76 : accessOf op76 s76 = [⟨false,addr (a.seen+16),8⟩] := by
    rw [← ptr76];simp [accessOf,dataAccesses,operandAccess,op76,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s83,e80⟩ : ∃ t, t = step op80 s80 := ⟨_,rfl⟩
  obtain ⟨H83,v83,r83⟩ := step80 H80 e80
  obtain ⟨s87,e83⟩ : ∃ t, t = step op83 s83 := ⟨_,rfl⟩
  obtain ⟨H87,v87,r87⟩ := step83 H83 e83
  obtain ⟨s91,e87⟩ : ∃ t, t = step op87 s87 := ⟨_,rfl⟩
  have ptr87 : s87.regs.get .rdi + addr 8 = addr (a.seen+8) := by
    rw [r87 _ (by decide),r83 _ (by decide),r80 _ (by decide),b.seen,← BitVec.ofNat_add]
  obtain ⟨H91,v91,r91⟩ := step87 H87 e87 _ (u64At m (a.seen+8)) ptr87
    (by unfold Fits;omega) (by rw [mem])
  have acc87 : accessOf op87 s87 = [⟨false,addr (a.seen+8),8⟩] := by
    rw [← ptr87];simp [accessOf,dataAccesses,operandAccess,op87,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s94,e91⟩ : ∃ t, t = step op91 s91 := ⟨_,rfl⟩
  obtain ⟨H94,v94,r94⟩ := step91 H91 e91
  have prog : Copy m a s94.mem.read 0 := by rw [H94.memory,mem];exact .zero _ _
  refine ⟨s94,⟨H94.self,loaded ha H94,prog,?_,?_,?_,?_,?_⟩,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [r94,r91,r87,r83,r80,v80,b.seen,b.key]
  · simp (config := {decide := true}) only [r94,r91,r87,r83,r80,b.table,b.ix,cell_eq,
      BitVec.shiftLeft_eq_mul_twoPow];rfl
  · simp (config := {decide := true}) only [v94,r91,v91,v87,r87,v83,r83,r80,v80,b.seen,dest_eq,
      keys,addr,BitVec.ofNat_add]
    bv_omega
  intro _ _ run
  have run := prepend ha H91 (loaded ha H91) (enc91 _).1 (enc91 _).2 e91 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H87 (loaded ha H87) (enc87 _).1 (enc87 _).2 e87 rfl rfl rfl acc87 run
  have run := prepend ha H83 (loaded ha H83) (enc83 _).1 (enc83 _).2 e83 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H80 (loaded ha H80) (enc80 _).1 (enc80 _).2 e80 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H76 (loaded ha H76) (enc76 _).1 (enc76 _).2 e76 rfl rfl rfl acc76 run
  exact run

def appendLog (e : Env) := locateLog e ++ (copyLog e ++ endLog e)
def appendData (e : Env) (m : Memory) (a : Args) (h : Lantern.Reference.Address) :=
  locateData a ++ (copyData m a ++ endData e m a h)

theorem appendRun (he : Entry .add m a) (ha : admitted e m a) {ans : Nat}
    (p : Seek .add m a (start m a) n h ans) (b : Row e a m (slot m a h) s 76) :
    Runs e m a s (appendLog e) (appendData e m a h) := by
  obtain ⟨_,B,f⟩ := locate (h := h) he ha b
  obtain ⟨_,C,g⟩ := copyAll he ha B
  exact f _ _ (g _ _ (publishCount he ha p C.live C.code C.seen C.count C.ptr C.copy))

end Lantern.X86_64.SeenAddKey
