import LanternProofs.SlashingPenaltyAgreement
import LanternProofs.X86_64.ProcessSlashings.CpuLemmas

namespace Lantern.Proofs.X86_64.ProcessSlashings

open X86
open Lantern.Models
open Lantern.Models.X86_64
open Lantern.Reference
open Lantern.Reference.ProcessSlashings
open Lantern.Contract
open Lantern.Proofs.X86_64.Contract
open Lantern.Proofs.X86_64.Helpers
open Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.ProcessSlashings
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


open Lantern.Reference.ForkDataRoot (Wrote)

variable {idx : Nat}


open Lantern.Proofs.AddBuilderToRegistry (addrVal addrZero addrDiff)
open Lantern.Reference.ForkDataRoot (Wrote)
variable {acc : Nat} {xs : Array UInt64}
def enterLog (e : Env) (a : Args) : Log := [
    entry e 263 (i263 a.mode),
    entry e 270 i270,
    entry e 273 (i273 a.mode),
    entry e 280 (i280 a.mode),
    entry e 287 i287,
    entry e 290 i290,
    entry e 294 (i294 a.mode),
    entry e 298 (i298 a.mode),
    entry e 303 i303]

def enterData (_e : Env) (a : Args) : List DataAccess := [
    rd (field a) 8,
    rd (field a+8) 8,
    rd (field a+16) 8,
    rd (a.state+48) 8]


theorem runEnter (ha : admitted e m a) (he : Entry m a)
    (orig : s.mem.read = m)
    (h : Ready e a s 263)
    (grdi : s.regs.get .rdi = addr (a.state))
    (grcx : s.regs.get .rcx = addr (a.out))
    (gr10 : s.regs.get .r10 = addr (rate a))
    (gr11 : s.regs.get .r11 = addr (divisor a)) :
    ∃ t, Ready e a t 306 ∧
      Segment e s t (enterLog e a) (enterData e a) ∧
      t.mem.read = s.mem.read ∧
      t.regs.get .rcx = addr (a.out) ∧
      t.regs.get .rsi = addr (record a 0) ∧
      t.regs.get .r8 = addr (a.validators-0) ∧
      t.regs.get .rdi = addr (due a) ∧
      t.regs.get .r9 = addr (cell a 0) ∧
      t.regs.get .r10 = addr (rate a) ∧
      t.regs.get .r11 = addr (divisor a) := by
  let s263 := s
  have h263 : Ready e a s263 263 := h
  have b263 : s263.mem.read = s.mem.read := rfl
  generalize st263 : step (i263 a.mode) s263 = s270
  obtain ⟨pc263,l263,df263,m263,d263,r263⟩ := exec263 a.mode h263.live st263.symm
  have loc263 : s263.regs.get .rdi + addr (GetEligibleValidatorIndices.valRef a.mode.preset + 0) = addr (field a) := by rw [grdi];rw [modePreset];apply plusAddr;unfold field;omega
  erw [loc263] at d263
  have p263 := single ha h263 (i263 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st263.symm
    (xs:=[rd (field a) 8]) (by generalize a.mode = pr at loc263 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i263,Ea.addr,Ea.offset,rd,wr,Size.bytes,Mode.preset,GetEligibleValidatorIndices.valRef,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc263 ⊢ <;> exact loc263)
  have h270 : Ready e a s270 270 := h263.move pc263 l263 df263 m263 .rsi (by simp [sysvCalleeSaved])
    r263 (by rw [r263 _ (by decide)];exact h263.slot)
  have x263 : s270.regs.get .rsi = addr (a.offset) := by exact d263.trans (readWord (s:=s263) (fieldSpan he (off:=0) (by decide)).fit (show u64At s263.mem.read (field a) = a.offset from by rw [b263,orig];exact he.validators.offsetEq))
  have b270 : s270.mem.read = s.mem.read := by rw [m263]
  generalize st270 : step i270 s270 = s273
  obtain ⟨pc270,l270,df270,m270,cf270,d270,r270⟩ := exec270 h270.live st270.symm
  have p270 := single ha h270 i270 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st270.symm (xs:=[]) rfl
  have h273 : Ready e a s273 273 := h270.move pc270 l270 df270 m270 .rsi (by simp [sysvCalleeSaved])
    r270 (by rw [r270 _ (by decide)];exact h270.slot)
  have x270 : s273.regs.get .rsi = addr (record a 0) := by rw [d270,x263,r263 .rdi (by decide),grdi];exact plusAddr (a.offset) (a.state) (record a 0) (by unfold record;omega)
  have b273 : s273.mem.read = s.mem.read := by rw [m270];exact b270
  generalize st273 : step (i273 a.mode) s273 = s280
  obtain ⟨pc273,l273,df273,m273,d273,r273⟩ := exec273 a.mode h273.live st273.symm
  have loc273 : s273.regs.get .rdi + addr (GetEligibleValidatorIndices.valRef a.mode.preset + 8) = addr (field a+8) := by rw [r270 .rdi (by decide),r263 .rdi (by decide),grdi];rw [modePreset];apply plusAddr;unfold field;omega
  erw [loc273] at d273
  have p273 := single ha h273 (i273 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st273.symm
    (xs:=[rd (field a+8) 8]) (by generalize a.mode = pr at loc273 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i273,Ea.addr,Ea.offset,rd,wr,Size.bytes,Mode.preset,GetEligibleValidatorIndices.valRef,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc273 ⊢ <;> exact loc273)
  have h280 : Ready e a s280 280 := h273.move pc273 l273 df273 m273 .r8 (by simp [sysvCalleeSaved])
    r273 (by rw [r273 _ (by decide)];exact h273.slot)
  have x273 : s280.regs.get .r8 = addr (a.validators) := by exact d273.trans (readWord (s:=s273) (fieldSpan he (off:=8) (by decide)).fit (show u64At s273.mem.read (field a+8) = a.validators from by rw [b273,orig];exact he.validators.countEq))
  have b280 : s280.mem.read = s.mem.read := by rw [m273];exact b273
  generalize st280 : step (i280 a.mode) s280 = s287
  obtain ⟨pc280,l280,df280,m280,d280,r280⟩ := exec280 a.mode h280.live st280.symm
  have loc280 : s280.regs.get .rdi + addr (GetEligibleValidatorIndices.valRef a.mode.preset + 16) = addr (field a+16) := by rw [r273 .rdi (by decide),r270 .rdi (by decide),r263 .rdi (by decide),grdi];rw [modePreset];apply plusAddr;unfold field;omega
  erw [loc280] at d280
  have p280 := single ha h280 (i280 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st280.symm
    (xs:=[rd (field a+16) 8]) (by generalize a.mode = pr at loc280 ⊢; cases pr <;> simp [accessOf,dataAccesses,operandAccess,i280,Ea.addr,Ea.offset,rd,wr,Size.bytes,Mode.preset,GetEligibleValidatorIndices.valRef,GetIndexForNewBuilder.slotsPerEpoch,GetIndexForNewBuilder.toEthLibPreset] at loc280 ⊢ <;> exact loc280)
  have h287 : Ready e a s287 287 := h280.move pc280 l280 df280 m280 .r9 (by simp [sysvCalleeSaved])
    r280 (by rw [r280 _ (by decide)];exact h280.slot)
  have x280 : s287.regs.get .r9 = addr (a.start) := by exact d280.trans (readWord (s:=s280) (fieldSpan he (off:=16) (by decide)).fit (show u64At s280.mem.read (field a+16) = a.start from by rw [b280,orig];exact he.balanceOffset))
  have b287 : s287.mem.read = s.mem.read := by rw [m280];exact b280
  generalize st287 : step i287 s287 = s290
  obtain ⟨pc287,l287,df287,m287,cf287,d287,r287⟩ := exec287 h287.live st287.symm
  have p287 := single ha h287 i287 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st287.symm (xs:=[]) rfl
  have h290 : Ready e a s290 290 := h287.move pc287 l287 df287 m287 .r9 (by simp [sysvCalleeSaved])
    r287 (by rw [r287 _ (by decide)];exact h287.slot)
  have x287 : s290.regs.get .r9 = addr (cell a 0) := by rw [d287,x280,r280 .rdi (by decide),r273 .rdi (by decide),r270 .rdi (by decide),r263 .rdi (by decide),grdi];exact plusAddr (a.start) (a.state) (cell a 0) (by unfold cell;omega)
  have b290 : s290.mem.read = s.mem.read := by rw [m287];exact b287
  generalize st290 : step i290 s290 = s294
  obtain ⟨pc290,l290,df290,m290,d290,r290⟩ := exec290 h290.live st290.symm
  have loc290 : s290.regs.get .rdi + 48 = addr (a.state+48) := by rw [r287 .rdi (by decide),r280 .rdi (by decide),r273 .rdi (by decide),r270 .rdi (by decide),r263 .rdi (by decide),grdi];apply plusAddr (y:=48);omega
  erw [loc290] at d290
  have p290 := single ha h290 i290 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st290.symm
    (xs:=[rd (a.state+48) 8]) (by simp [accessOf,dataAccesses,operandAccess,i290,Ea.addr,Ea.offset,rd,wr,Size.bytes];exact loc290)
  have h294 : Ready e a s294 294 := h290.move pc290 l290 df290 m290 .rdi (by simp [sysvCalleeSaved])
    r290 (by rw [r290 _ (by decide)];exact h290.slot)
  have x290 : s294.regs.get .rdi = addr (a.slot.toNat) := by exact d290.trans (readWord (s:=s290) (slotSpan he).fit (show u64At s290.mem.read (a.state+48) = a.slot.toNat from by rw [b290,orig];exact he.validators.slotEq))
  have b294 : s294.mem.read = s.mem.read := by rw [m290];exact b290
  generalize st294 : step (i294 a.mode) s294 = s298
  obtain ⟨pc294,l294,df294,m294,d294,r294⟩ := exec294 a.mode h294.live st294.symm
  have p294 := single ha h294 (i294 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st294.symm (xs:=[]) rfl
  have h298 : Ready e a s298 298 := h294.move pc294 l294 df294 m294 .rdi (by simp [sysvCalleeSaved])
    r294 (by rw [r294 _ (by decide)];exact h294.slot)
  have x294 : s298.regs.get .rdi = addr (current a) := by rw [d294,x290,modePreset,unitShift a a.slot.toNat_lt];rfl
  have b298 : s298.mem.read = s.mem.read := by rw [m294];exact b294
  generalize st298 : step (i298 a.mode) s298 = s303
  obtain ⟨pc298,l298,df298,m298,d298,r298⟩ := exec298 a.mode h298.live st298.symm
  have p298 := single ha h298 (i298 a.mode) rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st298.symm (xs:=[]) rfl
  have h303 : Ready e a s303 303 := h298.move pc298 l298 df298 m298 .rax (by simp [sysvCalleeSaved])
    r298 (by rw [r298 _ (by decide)];exact h298.slot)
  have x298 : s303.regs.get .rax = addr (window a.preset / 2) := by rw [d298];unfold Args.mode;cases a.preset <;> cases a.fork <;> rfl
  have b303 : s303.mem.read = s.mem.read := by rw [m298];exact b298
  generalize st303 : step i303 s303 = s306
  obtain ⟨pc303,l303,df303,m303,cf303,d303,r303⟩ := exec303 h303.live st303.symm
  have p303 := single ha h303 i303 rfl (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) st303.symm (xs:=[]) rfl
  have h306 : Ready e a s306 306 := h303.move pc303 l303 df303 m303 .rdi (by simp [sysvCalleeSaved])
    r303 (by rw [r303 _ (by decide)];exact h303.slot)
  have x303 : s306.regs.get .rdi = addr (due a) := by rw [d303,r298 .rdi (by decide),x294,x298];exact plusAddr (current a) (window a.preset / 2) (due a) (by unfold due;omega)
  have b306 : s306.mem.read = s.mem.read := by rw [m303];exact b303
  exact ⟨_,
    h306,
    ((((((((p263.join p270).join p273).join p280).join p287).join p290).join p294).join p298).join p303),
    b306,
    (by rw [r303 .rcx (by decide), r298 .rcx (by decide), r294 .rcx (by decide), r290 .rcx (by decide), r287 .rcx (by decide), r280 .rcx (by decide), r273 .rcx (by decide), r270 .rcx (by decide), r263 .rcx (by decide), grcx]),
    (by rw [r303 .rsi (by decide), r298 .rsi (by decide), r294 .rsi (by decide), r290 .rsi (by decide), r287 .rsi (by decide), r280 .rsi (by decide), r273 .rsi (by decide), x270]),
    (by rw [r303 .r8 (by decide),r298 .r8 (by decide),r294 .r8 (by decide),r290 .r8 (by decide),r287 .r8 (by decide),r280 .r8 (by decide),x273] <;> rfl),
    x303,
    (by rw [r303 .r9 (by decide), r298 .r9 (by decide), r294 .r9 (by decide), r290 .r9 (by decide), x287]),
    (by rw [r303 .r10 (by decide), r298 .r10 (by decide), r294 .r10 (by decide), r290 .r10 (by decide), r287 .r10 (by decide), r280 .r10 (by decide), r273 .r10 (by decide), r270 .r10 (by decide), r263 .r10 (by decide), gr10]),
    (by rw [r303 .r11 (by decide), r298 .r11 (by decide), r294 .r11 (by decide), r290 .r11 (by decide), r287 .r11 (by decide), r280 .r11 (by decide), r273 .r11 (by decide), r270 .r11 (by decide), r263 .r11 (by decide), gr11])⟩

end Lantern.Proofs.X86_64.ProcessSlashings
