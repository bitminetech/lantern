import LanternProofs.X86_64.lantern_compute_domain.Equal
import LanternProofs.GetDomain
import LanternModels.X86_64.lantern_get_domainImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.GetDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.GetDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (m : Memory) (a : Args) := 10 + ComputeDomain.stepBound m (child m a)
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 272#64
/-- Tail jump from +32 to compute_domain at -96. -/
def imageBytes : ByteArray :=
  ⟨(((lantern_get_domain.bytes0.data.set! 33 0x7b).set! 34 0xff).set! 35 0xff).set! 36 0xff⟩

abbrev i0 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rdx }),3⟩
abbrev i3 : Instr := ⟨.lea .q .r9 { base := some .rdi, disp := 56 },4⟩
abbrev i7 : Instr := ⟨.lea .q .r10 { base := some .rdi, disp := 60 },4⟩
abbrev i11 : Instr := ⟨.mov .q (.reg .r11) (.mem { base := some .rdi, disp := 64 }),4⟩
abbrev i15 : Instr := ⟨.bin .cmp .q (.reg .rax) (.reg .r11),3⟩
abbrev i18 : Instr := ⟨.cmov .ae .q .r9 (.reg .r10),4⟩
abbrev i22 : Instr := ⟨.lea .q .rdx { base := some .rdi, disp := 16 },4⟩
abbrev i26 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsi),3⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rsi) (.reg .r9),3⟩
abbrev i32 : Instr := ⟨.jmp (.rel (-133)),5⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x8b, 0x02]),
   (3,i3,[0x4c, 0x8d, 0x4f, 0x38]),
   (7,i7,[0x4c, 0x8d, 0x57, 0x3c]),
   (11,i11,[0x4c, 0x8b, 0x5f, 0x40]),
   (15,i15,[0x4c, 0x39, 0xd8]),
   (18,i18,[0x4d, 0x0f, 0x43, 0xca]),
   (22,i22,[0x48, 0x8d, 0x57, 0x10]),
   (26,i26,[0x48, 0x89, 0xf7]),
   (29,i29,[0x4c, 0x89, 0xce]),
   (32,i32,[0xe9, 0x7b, 0xff, 0xff, 0xff])]
theorem encodingMatches : program.flatMap (·.2.2) = imageBytes.data.toList := by decide
def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)
theorem bodySize : imageBytes.size = 37 := by decide


abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_at.instrAt
abbrev tailFetch := ComputeDomain.fetch
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded ComputeDomain.imageBytes (ComputeDomain.origin e) mem ∧ ComputeDomain.tailLoaded e mem
def sub (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 176, bound := 592, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt imageBytes instrAt (origin e) s)
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 272
  space : 309 ≤ shaOffset e
  tail : ComputeDomain.Image (sub e e.cpu)
  fetchEq : e.fetch = fetch e
  loaded : e.loaded = fun mem => bytesLoaded imageBytes (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 592

theorem Image.placed (h : Image e) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.placed
theorem initial (ha : admitted e m a) : bytesLoaded imageBytes (origin e) e.cpu.mem ∧ tailLoaded e e.cpu.mem :=
  by have h := ha.2.1.loaded;rw [ha.1.loaded] at h;exact h

theorem liftRun {l : Log} (h : Image e) (r : Run (tailFetch e) s l t) : Run e.fetch s l t := by
  induction r with
  | nil => exact .nil _
  | step live ok _ ih =>
    exact .step live (by rw [h.fetchEq,fetch,ok];rfl) ih

private theorem shaOps_lt {disp : Val} {n : Nat} {i : Instr} (h : shaOps disp n = some i) :
    70 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [shaOps,Lantern.Proofs.X86_64.lantern_sha256_at.Linked.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 70 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (shaOps disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : shaOps disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => shaOps_lt h' h)



private theorem fdNone (base : Val) (s : Cpu) (hi : 91 ≤ (s.rip - base).toNat) :
    fetchAt ForkDataRoot.imageBytes ForkDataRoot.instrAt base s = none := by
  have h : ForkDataRoot.instrAt (s.rip - base).toNat = none := by
    have no : ForkDataRoot.program.find? (·.1 == (s.rip - base).toNat) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have bound : ∀ x ∈ ForkDataRoot.program, x.1 < 91 := by decide
      have := bound x hx
      have ne : x.1 ≠ (s.rip - base).toNat := by omega
      simp only [ne, beq_iff_eq,not_false_eq_true]
    rw [ForkDataRoot.instrAt,no];rfl
  unfold fetchAt
  dsimp only
  rw [h]

private theorem domainNone (base : Val) (s : Cpu) (hi : 91 ≤ (s.rip - base).toNat) :
    fetchAt ComputeDomain.imageBytes ComputeDomain.instrAt base s = none := by
  have h : ComputeDomain.instrAt (s.rip - base).toNat = none := by
    have no : ComputeDomain.program.find? (·.1 == (s.rip - base).toNat) = none := by
      rw [List.find?_eq_none]
      intro x hx
      have bound : ∀ x ∈ ComputeDomain.program, x.1 < 91 := by decide
      have := bound x hx
      have ne : x.1 ≠ (s.rip - base).toNat := by omega
      simp only [ne, beq_iff_eq,not_false_eq_true]
    rw [ComputeDomain.instrAt,no];rfl
  unfold fetchAt
  dsimp only
  rw [h]

theorem absent (h : Image e) (pc : s.rip = origin e + addr i) (bound : i < 37) :
    tailFetch e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 272+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (272#64 : Val) = addr 272 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (272#64 : Val) = addr 272 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 272+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl

  have prev : (s.rip - ForkDataRoot.origin e).toNat = 192+i := by
    have cancel (x y : Val) : x + 272#64 + y - (x+80#64) = 192#64 + y := by bv_omega
    rw [pc,origin,ForkDataRoot.origin,cancel,
      show (192#64 : Val) = addr 192 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nearer : (s.rip - ComputeDomain.origin e).toNat = 96+i := by
    have cancel (x y : Val) : x + 272#64 + y - (x+176#64) = 96#64 + y := by bv_omega
    rw [pc,origin,ComputeDomain.origin,cancel,
      show (96#64 : Val) = addr 96 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [tailFetch,ComputeDomain.fetch,ComputeDomain.tailFetch,ForkDataRoot.fetch,ForkDataRoot.tailFetch,fetchWithSha,
    fetchAt_localOnly _ _ _ (by omega),away,fdNone _ _ (by omega),domainNone _ _ (by omega)]
  rfl

theorem getOp (h : Image e) (load : bytesLoaded imageBytes (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt i = some op)
    (bound : i < 37 ∧ i + op.len ≤ 37) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.GetDomain
