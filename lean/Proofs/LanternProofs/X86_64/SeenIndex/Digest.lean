import LanternProofs.SeenRows
import LanternProofs.X86_64.SeenIndex.Keys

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
structure Cursor (e : Env) (a : Args) (l : Layout) (i : Nat) (h : Lantern.Reference.Address) (s : Cpu) (k : Nat) : Prop where
  live : At e s k s.mem
  code : bytesLoaded (imageBytes a.preset) e.base s.mem
  mask : s.regs.get .r10 = l.mask
  tab : s.regs.get .r11 = addr l.table
  ptr : s.regs.get .rsi = addr (l.row i)
  lim : s.regs.get .rdx = addr (l.count-i)
  num : s.regs.get .r8 = addr (i+1)
  ix : s.regs.get .r9 = h


def digestLog (e : Env) := [(e.base+addr 54,op54),(e.base+addr 57,op57),(e.base+addr 60,op60),(e.base+addr 67,op67),
    (e.base+addr 71,op71),(e.base+addr 78,op78),(e.base+addr 82,op82),(e.base+addr 89,op89),
    (e.base+addr 93,op93),(e.base+addr 96,op96),(e.base+addr 100,op100)]
def digestData (l : Layout) (i : Nat) : List DataAccess :=
  [⟨false,addr (l.row i+0),8⟩,⟨false,addr (l.row i+24),8⟩,⟨false,addr (l.row i+16),8⟩,⟨false,addr (l.row i+8),8⟩]

theorem digest (he : Entry m a) (ha : admitted e m a) (eq : l = layout m a)
    (hi : i < l.count) {s54 : Cpu} (b : Row e a l i s54 54) (c : Installed m l s54.mem.read T) :
    ∃ t, Cursor e a l i (l.digest i) t 103 ∧ Installed m l t.mem.read T ∧
      Path e m a s54 t (digestLog e) (digestData l i) := by
  have hv : Valid l a := eq.symm ▸ he.valid
  have H54 := b.live
  obtain ⟨s57,e54⟩ : ∃ t, t = step op54 s54 := ⟨_,rfl⟩
  obtain ⟨H57,v57,r57⟩ := step54 H54 e54
  obtain ⟨s60,e57⟩ : ∃ t, t = step op57 s57 := ⟨_,rfl⟩
  have ptr57 : s57.regs.get .rsi + addr 0 = addr (l.row i+0) := by
    rw [r57 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨H60,v60,r60⟩ := read57 H57 e57 _ (u64At m (l.row i+0)) ptr57
    (hv.fieldFit hi (j := 0) (by decide)) (c.keep.word hv hi (j := 0) (by decide))
  have acc57 : accessOf op57 s57 = [⟨false,addr (l.row i+0),8⟩] := by
    rw [← ptr57];simp [accessOf,dataAccesses,operandAccess,op57,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s67,e60⟩ : ∃ t, t = step op60 s60 := ⟨_,rfl⟩
  obtain ⟨H67,v67,r67⟩ := op60Write H60 e60
  obtain ⟨s71,e67⟩ : ∃ t, t = step op67 s67 := ⟨_,rfl⟩
  have ptr67 : s67.regs.get .rsi + addr 24 = addr (l.row i+24) := by
    rw [r67 _ (by decide),r60 _ (by decide),r57 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨H71,v71,r71⟩ := step67 H67 e67 _ (u64At m (l.row i+24)) ptr67
    (hv.fieldFit hi (j := 24) (by decide)) (c.keep.word hv hi (j := 24) (by decide))
  have acc67 : accessOf op67 s67 = [⟨false,addr (l.row i+24),8⟩] := by
    rw [← ptr67];simp [accessOf,dataAccesses,operandAccess,op67,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s78,e71⟩ : ∃ t, t = step op71 s71 := ⟨_,rfl⟩
  obtain ⟨H78,v78,r78⟩ := op60Write H71 e71
  obtain ⟨s82,e78⟩ : ∃ t, t = step op78 s78 := ⟨_,rfl⟩
  have ptr78 : s78.regs.get .rsi + addr 16 = addr (l.row i+16) := by
    rw [r78 _ (by decide),r71 _ (by decide),r67 _ (by decide),r60 _ (by decide),r57 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨H82,v82,r82⟩ := step78 H78 e78 _ (u64At m (l.row i+16)) ptr78
    (hv.fieldFit hi (j := 16) (by decide)) (c.keep.word hv hi (j := 16) (by decide))
  have acc78 : accessOf op78 s78 = [⟨false,addr (l.row i+16),8⟩] := by
    rw [← ptr78];simp [accessOf,dataAccesses,operandAccess,op78,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s89,e82⟩ : ∃ t, t = step op82 s82 := ⟨_,rfl⟩
  obtain ⟨H89,v89,r89⟩ := op60Write H82 e82
  obtain ⟨s93,e89⟩ : ∃ t, t = step op89 s89 := ⟨_,rfl⟩
  have ptr89 : s89.regs.get .rsi + addr 8 = addr (l.row i+8) := by
    rw [r89 _ (by decide),r82 _ (by decide),r78 _ (by decide),r71 _ (by decide),r67 _ (by decide),r60 _ (by decide),r57 _ (by decide),b.ptr,← BitVec.ofNat_add]
  obtain ⟨H93,v93,r93⟩ := step89 H89 e89 _ (u64At m (l.row i+8)) ptr89
    (hv.fieldFit hi (j := 8) (by decide)) (c.keep.word hv hi (j := 8) (by decide))
  have acc89 : accessOf op89 s89 = [⟨false,addr (l.row i+8),8⟩] := by
    rw [← ptr89];simp [accessOf,dataAccesses,operandAccess,op89,readAt,Ea.addr,Ea.offset] <;> rfl
  obtain ⟨s96,e93⟩ : ∃ t, t = step op93 s93 := ⟨_,rfl⟩
  obtain ⟨H96,v96,r96⟩ := step93 H93 e93
  obtain ⟨s100,e96⟩ : ∃ t, t = step op96 s96 := ⟨_,rfl⟩
  obtain ⟨H100,v100,r100⟩ := step96 H96 e96
  obtain ⟨s103,e100⟩ : ∃ t, t = step op100 s100 := ⟨_,rfl⟩
  obtain ⟨H103,v103,r103⟩ := step100 H100 e100
  refine ⟨s103,⟨H103.self,by rw [H103.memory];exact b.code,?_,?_,?_,?_,?_,?_⟩,by rw [H103.memory];exact c,?_⟩
  all_goals try solve | simp (config := {decide := true}) only [v103,r103,v100,r100,v96,r96,v93,r93,v89,r89,v82,r82,v78,r78,v71,r71,v67,r67,v60,r60,v57,r57,b.num,b.ptr,b.tab,b.mask,b.lim,digestWord eq hi,mix,Nat.add_zero] <;> first | rfl | (unfold addr;rw [BitVec.ofNat_add];rfl)
  intro _ _ run
  have run := prepend ha H100 (by rw [H100.memory];exact b.code) (enc100 _).1 (enc100 _).2 e100 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H96 (by rw [H96.memory];exact b.code) (enc96 _).1 (enc96 _).2 e96 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H93 (by rw [H93.memory];exact b.code) (enc93 _).1 (enc93 _).2 e93 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H89 (by rw [H89.memory];exact b.code) (enc89 _).1 (enc89 _).2 e89 rfl rfl rfl acc89 run
  have run := prepend ha H82 (by rw [H82.memory];exact b.code) (enc82 _).1 (enc82 _).2 e82 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H78 (by rw [H78.memory];exact b.code) (enc78 _).1 (enc78 _).2 e78 rfl rfl rfl acc78 run
  have run := prepend ha H71 (by rw [H71.memory];exact b.code) (enc71 _).1 (enc71 _).2 e71 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H67 (by rw [H67.memory];exact b.code) (enc67 _).1 (enc67 _).2 e67 rfl rfl rfl acc67 run
  have run := prepend ha H60 (by rw [H60.memory];exact b.code) (enc60 _).1 (enc60 _).2 e60 rfl rfl rfl (items := []) rfl run
  have run := prepend ha H57 (by rw [H57.memory];exact b.code) (enc57 _).1 (enc57 _).2 e57 rfl rfl rfl acc57 run
  have run := prepend ha H54 (by rw [H54.memory];exact b.code) (enc54 _).1 (enc54 _).2 e54 rfl rfl rfl (items := []) rfl run
  exact run

end Lantern.X86_64.SeenIndex
