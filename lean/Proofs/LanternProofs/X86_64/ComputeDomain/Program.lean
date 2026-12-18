import LanternProofs.X86_64.lantern_compute_fork_data_root.Equal
import LanternProofs.ComputeDomain
import LanternModels.X86_64.lantern_compute_domainImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ComputeDomain

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeDomain
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (m : Memory) (a : Args) := 25 + ForkDataRoot.stepBound m (fork a a.out)
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 176#64
/-- Call from +27 to the fork root at -96, with return PC +32. -/
def imageBytes : ByteArray :=
  ⟨(((lantern_compute_domain.bytes0.data.set! 28 0x80).set! 29 0xff).set! 30 0xff).set! 31 0xff⟩

abbrev i0 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 56),4⟩
abbrev i4 : Instr := ⟨.mov .q (.mem { base := some .rsp }) (.reg .rdi),4⟩
abbrev i8 : Instr := ⟨.mov .q (.mem { base := some .rsp, disp := 8 }) (.reg .r8),5⟩
abbrev i13 : Instr := ⟨.mov .q (.reg .rdi) (.reg .rsi),3⟩
abbrev i16 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
abbrev i19 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rcx),3⟩
abbrev i22 : Instr := ⟨.lea .q .rcx { base := some .rsp, disp := 16 },5⟩
abbrev i27 : Instr := ⟨.call (.rel (-128)),5⟩
abbrev i32 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i35 : Instr := ⟨.jcc .ne 49,2⟩
abbrev i37 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp }),4⟩
abbrev i41 : Instr := ⟨.mov .q (.reg .rcx) (.mem { base := some .rsp, disp := 8 }),5⟩
abbrev i46 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rax }),2⟩
abbrev i48 : Instr := ⟨.mov .d (.mem { base := some .rcx }) (.reg .rax),2⟩
abbrev i50 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 16 }),5⟩
abbrev i55 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 4 }) (.reg .rax),4⟩
abbrev i59 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 24 }),5⟩
abbrev i64 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 12 }) (.reg .rax),4⟩
abbrev i68 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsp, disp := 32 }),5⟩
abbrev i73 : Instr := ⟨.mov .q (.mem { base := some .rcx, disp := 20 }) (.reg .rax),4⟩
abbrev i77 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rsp, disp := 40 }),4⟩
abbrev i81 : Instr := ⟨.mov .d (.mem { base := some .rcx, disp := 28 }) (.reg .rax),3⟩
abbrev i84 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i86 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 56),4⟩
abbrev i90 : Instr := ⟨.ret,1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x83, 0xec, 0x38]),
   (4,i4,[0x48, 0x89, 0x3c, 0x24]),
   (8,i8,[0x4c, 0x89, 0x44, 0x24, 0x08]),
   (13,i13,[0x48, 0x89, 0xf7]),
   (16,i16,[0x48, 0x89, 0xd6]),
   (19,i19,[0x48, 0x89, 0xca]),
   (22,i22,[0x48, 0x8d, 0x4c, 0x24, 0x10]),
   (27,i27,[0xe8, 0x80, 0xff, 0xff, 0xff]),
   (32,i32,[0x48, 0x85, 0xc0]),
   (35,i35,[0x75, 0x31]),
   (37,i37,[0x48, 0x8b, 0x04, 0x24]),
   (41,i41,[0x48, 0x8b, 0x4c, 0x24, 0x08]),
   (46,i46,[0x8b, 0x00]),
   (48,i48,[0x89, 0x01]),
   (50,i50,[0x48, 0x8b, 0x44, 0x24, 0x10]),
   (55,i55,[0x48, 0x89, 0x41, 0x04]),
   (59,i59,[0x48, 0x8b, 0x44, 0x24, 0x18]),
   (64,i64,[0x48, 0x89, 0x41, 0x0c]),
   (68,i68,[0x48, 0x8b, 0x44, 0x24, 0x20]),
   (73,i73,[0x48, 0x89, 0x41, 0x14]),
   (77,i77,[0x8b, 0x44, 0x24, 0x28]),
   (81,i81,[0x89, 0x41, 0x1c]),
   (84,i84,[0x31, 0xc0]),
   (86,i86,[0x48, 0x83, 0xc4, 0x38]),
   (90,i90,[0xc3])]

theorem encodingMatches : program.flatMap (·.2.2) = imageBytes.data.toList := by decide
def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)
theorem bodySize : imageBytes.size = 91 := by decide


abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_at.instrAt
abbrev tailFetch := ForkDataRoot.fetch
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded ForkDataRoot.imageBytes (ForkDataRoot.origin e) mem ∧ ForkDataRoot.tailLoaded e mem
def sub (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 80, bound := 528, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt imageBytes instrAt (origin e) s)
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 176
  space : 267 ≤ shaOffset e
  tail : ForkDataRoot.Image (sub e e.cpu)
  call : e.calleeName (ForkDataRoot.origin e) = "lantern_compute_fork_data_root"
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

theorem absent (h : Image e) (pc : s.rip = origin e + addr i) (bound : i < 91) :
    tailFetch e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 176+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (176#64 : Val) = addr 176 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (176#64 : Val) = addr 176 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 176+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl

  have prev : (s.rip - ForkDataRoot.origin e).toNat = 96+i := by
    have cancel (x y : Val) : x + 176#64 + y - (x+80#64) = 96#64 + y := by bv_omega
    rw [pc,origin,ForkDataRoot.origin,cancel,
      show (96#64 : Val) = addr 96 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [tailFetch,ForkDataRoot.fetch,ForkDataRoot.tailFetch,fetchWithSha,
    fetchAt_localOnly _ _ _ (by omega),away,fdNone _ _ (by omega)]
  rfl

theorem getOp (h : Image e) (load : bytesLoaded imageBytes (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt i = some op)
    (bound : i < 91 ∧ i + op.len ≤ 91) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.ComputeDomain
