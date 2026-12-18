import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.ForkDataRoot
import LanternModels.X86_64.lantern_compute_fork_data_rootImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ForkDataRoot

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ForkDataRoot
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress callDisp linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (m : Memory) (a : Args) := 23 + lantern_sr_hash.stepBound m (pair a)
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 80#64
/-- jmp rel32 returns to the head of the state hash body. -/
def imageBytes : ByteArray :=
  ⟨(((lantern_compute_fork_data_root.bytes0.data.set! 81 0x5b).set! 82 0xff).set! 83 0xff).set! 84 0xff⟩

abbrev i0 : Instr := ⟨.bin .cmp .q (.mem { base := some .rdx }) (.imm 1048576),7⟩
abbrev i7 : Instr := ⟨.jcc .b 76,2⟩
abbrev i9 : Instr := ⟨.mov .d (.reg .rax) (.mem { base := some .rdi }),2⟩
abbrev i11 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 32 }) (.reg .rax),4⟩
abbrev i15 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i17 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 40 }) (.reg .rax),4⟩
abbrev i21 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 48 }) (.reg .rax),4⟩
abbrev i25 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 56 }) (.reg .rax),4⟩
abbrev i29 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 0 }),3⟩
abbrev i32 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 64 }) (.reg .rax),4⟩
abbrev i36 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 8 }),4⟩
abbrev i40 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 72 }) (.reg .rax),4⟩
abbrev i44 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 16 }),4⟩
abbrev i48 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 80 }) (.reg .rax),4⟩
abbrev i52 : Instr := ⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 24 }),4⟩
abbrev i56 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 88 }) (.reg .rax),4⟩
abbrev i60 : Instr := ⟨.mov .q (.mem { base := some .rdx, disp := 96 }) (.imm 64),8⟩
abbrev i68 : Instr := ⟨.lea .q .rdi { base := some .rdx, disp := 32 },4⟩
abbrev i72 : Instr := ⟨.lea .q .rsi { base := some .rdx, disp := 96 },4⟩
abbrev i76 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 8),4⟩
abbrev i80 : Instr := ⟨.jmp (.rel (-165)),5⟩
abbrev i85 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i90 : Instr := ⟨.ret,1⟩

def program : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x48, 0x81, 0x3a, 0x00, 0x00, 0x10, 0x00]),
   (7,i7,[0x72, 0x4c]),
   (9,i9,[0x8b, 0x07]),
   (11,i11,[0x48, 0x89, 0x42, 0x20]),
   (15,i15,[0x31, 0xc0]),
   (17,i17,[0x48, 0x89, 0x42, 0x28]),
   (21,i21,[0x48, 0x89, 0x42, 0x30]),
   (25,i25,[0x48, 0x89, 0x42, 0x38]),
   (29,i29,[0x48, 0x8b, 0x06]),
   (32,i32,[0x48, 0x89, 0x42, 0x40]),
   (36,i36,[0x48, 0x8b, 0x46, 0x08]),
   (40,i40,[0x48, 0x89, 0x42, 0x48]),
   (44,i44,[0x48, 0x8b, 0x46, 0x10]),
   (48,i48,[0x48, 0x89, 0x42, 0x50]),
   (52,i52,[0x48, 0x8b, 0x46, 0x18]),
   (56,i56,[0x48, 0x89, 0x42, 0x58]),
   (60,i60,[0x48, 0xc7, 0x42, 0x60, 0x40, 0x00, 0x00, 0x00]),
   (68,i68,[0x48, 0x8d, 0x7a, 0x20]),
   (72,i72,[0x48, 0x8d, 0x72, 0x60]),
   (76,i76,[0x48, 0x83, 0xc2, 0x08]),
   (80,i80,[0xe9, 0x5b, 0xff, 0xff, 0xff]),
   (85,i85,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (90,i90,[0xc3])]

theorem encodingMatches : program.flatMap (·.2.2) = imageBytes.data.toList := by decide
def instrAt (offset : Nat) : Option Instr :=
  (program.find? (·.1 == offset)).map (·.2.1)
theorem bodySize : imageBytes.size = 91 := by decide

abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_at.instrAt
def tailFetch (e : Env) := fetchWithSha
  (fetchAt (linkedBytes (callDisp e)) (shaOps (callDisp e)) e.base) (shaAddress e)
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded (linkedBytes (callDisp e)) e.base mem ∧ Crypto.X86_64.ImageLoaded (shaAddress e) mem
def tailEnv (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 0, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt imageBytes instrAt (origin e) s)
structure Image (e : Env) : Prop where
  offset : e.entryOffset = 80
  space : 171 ≤ shaOffset e
  tail : Lantern.Proofs.X86_64.lantern_sha256_at.HasImage (tailEnv e e.cpu)
  fetchEq : e.fetch = fetch e
  loaded : e.loaded = fun mem => bytesLoaded imageBytes (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList Image with
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 528

theorem Image.placed (h : Image e) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.2.2.1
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


theorem getOp (h : Image e) (load : bytesLoaded imageBytes (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt i = some op)
    (bound : i < 91 ∧ i + op.len ≤ 91) : e.fetch s = some op := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 80+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (80#64 : Val) = addr 80 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (80#64 : Val) = addr 80 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 80+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl
  rw [h.fetchEq,fetch,tailFetch,fetchWithSha,fetchAt_localOnly _ _ _ (by omega),away]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.ForkDataRoot
