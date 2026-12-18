import LanternProofs.X86_64.ShuffledIndex.Flip
import LanternProofs.X86_64.ShuffledIndex.Scalar6

namespace Lantern.X86_64.ShuffledIndex

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ShuffledIndex
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


variable {x y j : Nat}

def packLog (e : Env) := [entry e 158 i158,entry e 161 i161,entry e 164 i164,entry e 168 i168,entry e 171 i171,entry e 177 i177]
theorem packInput (ha : admitted e m a) (h : Round e m a s 158 x j)
    (hx : x < 2^40) (hy : y < 2^40) (hj : j < 256) (f : s.regs.get .r13 = addr y) :
    ∃ t, Round e m a t 180 x j ∧ Segment e s t (packLog e) [] ∧ t.regs.get .r13 = addr y ∧
      t.regs.get .r15 = addr (max x y) ∧ t.regs.get .rax = addr (packed j (max x y)) := by
  let s158 := s
  have h158 : Ready e a s158 158 := h.toReady
  generalize st158 : X86.step i158 s158 = s161
  obtain ⟨pc158,l158,fp158,df158,m158,x158,r158⟩ := exec158 h158.live st158.symm
  have p158 := single ha h158 i158 rfl (by decide) (by decide) st158.symm (xs := []) (rfl)
  have h161 : Ready e a s161 161 := h158.move pc158 l158 fp158 df158 m158 .r15 r158 ((r158 _ (by decide)).trans h158.slot)
  generalize st161 : X86.step i161 s161 = s164
  obtain ⟨pc161,l161,fp161,df161,m161,cf161,zf161,r161⟩ := exec161 h161.live st161.symm
  have p161 := single ha h161 i161 rfl (by decide) (by decide) st161.symm (xs := []) (rfl)
  have h164 : Ready e a s164 164 := h161.store pc161 l161 fp161 df161 r161 (by unfold Frame;rw [m161];exact h161.frame) rfl
  generalize st164 : X86.step i164 s164 = s168
  obtain ⟨pc164,l164,fp164,df164,m164,x164,r164⟩ := exec164 h164.live st164.symm
  have p164 := single ha h164 i164 rfl (by decide) (by decide) st164.symm (xs := []) (rfl)
  have h168 : Ready e a s168 168 := h164.move pc164 l164 fp164 df164 m164 .r15 r164 ((r164 _ (by decide)).trans h164.slot)
  generalize st168 : X86.step i168 s168 = s171
  obtain ⟨pc168,l168,fp168,df168,m168,x168,r168⟩ := exec168 h168.live st168.symm
  have p168 := single ha h168 i168 rfl (by decide) (by decide) st168.symm (xs := []) (rfl)
  have h171 : Ready e a s171 171 := h168.move pc168 l168 fp168 df168 m168 .rax r168 ((r168 _ (by decide)).trans h168.slot)
  generalize st171 : X86.step i171 s171 = s177
  obtain ⟨pc171,l171,fp171,df171,m171,x171,r171⟩ := exec171 h171.live st171.symm
  have p171 := single ha h171 i171 rfl (by decide) (by decide) st171.symm (xs := []) (rfl)
  have h177 : Ready e a s177 177 := h171.move pc171 l171 fp171 df171 m171 .rax r171 ((r171 _ (by decide)).trans h171.slot)
  generalize st177 : X86.step i177 s177 = s180
  obtain ⟨pc177,l177,fp177,df177,m177,x177,r177⟩ := exec177 h177.live st177.symm
  have p177 := single ha h177 i177 rfl (by decide) (by decide) st177.symm (xs := []) (rfl)
  have h180 : Ready e a s180 180 := h177.move pc177 l177 fp177 df177 m177 .rax r177 ((r177 _ (by decide)).trans h177.slot)
  have keep := h.carry h180 (by rw [m177,m171,m168,m164,m161,m158]) (by
    intro g hg;rcases hg with rfl|rfl|rfl|rfl <;> rw [r177 _ (by decide),r171 _ (by decide),r168 _ (by decide),r164 _ (by decide),r161,r158 _ (by decide)])
  have pos : s168.regs.get .r15 = addr (max x y) := by
    rw [x164,r161,cf161,zf161,r158 _ (by decide),r158 _ (by decide),x158,h.idx,f,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : x < 2^64),
      Nat.mod_eq_of_lt (by omega : y < 2^64)]
    have eq : addr x - addr y = 0#64 ↔ x = y := by
      have ax : (addr x).toNat = x := Nat.mod_eq_of_lt (by omega)
      have ay : (addr y).toNat = y := Nat.mod_eq_of_lt (by omega)
      constructor
      · intro sub;have same : addr x = addr y := by bv_omega
        exact ax.symm.trans ((congrArg BitVec.toNat same).trans ay)
      · rintro rfl;bv_omega
    by_cases lt : x < y
    · simp [lt,Nat.max_eq_right (by omega : x ≤ y)]
    · by_cases same : x = y
      · subst y;simp
      · simp [lt,eq,same,Nat.max_eq_left (by omega : y ≤ x)]
  refine ⟨_,keep,(((((p158.join p161).join p164).join p168).join p171).join p177),?_,?_,?_⟩
  · rw [r177 _ (by decide),r171 _ (by decide),r168 _ (by decide),r164 _ (by decide),r161,r158 _ (by decide),f]
  · rw [r177 _ (by decide),r171 _ (by decide),r168 _ (by decide),pos]
  · rw [x177,x171,x168,pos,r171 _ (by decide),r168 _ (by decide),r164 _ (by decide),r161,r158 _ (by decide),h.number,packedValue (by omega) hj]

end Lantern.X86_64.ShuffledIndex
