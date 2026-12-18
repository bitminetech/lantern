import LanternProofs.X86_64.lantern_sha256_short.Equal
import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.ShuffledIndexMath
import LanternModels.X86_64.lantern_compute_shuffled_indexImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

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


abbrev stepBound (_ : Memory) (a : Args) :=
  80 + (300 + Crypto.X86_64.callSteps 33 + Crypto.X86_64.callSteps 37)*rounds a.preset
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 80#64

def rawImage : Preset → ByteArray
  | .mainnet => lantern_compute_shuffled_index.bytes0
  | .minimal => lantern_compute_shuffled_index.bytes1

theorem relocationTargets : lantern_compute_shuffled_index.relocations0 =
    [⟨124,"lantern_sha256_short","rel32"⟩,⟨210,"lantern_sha256_short","rel32"⟩] ∧
    lantern_compute_shuffled_index.relocations1 = lantern_compute_shuffled_index.relocations0 := by decide

/-- Both relative calls enter the short SHA routine 80 bytes before this function. -/
def imageBytes (pr : Preset) : ByteArray :=
  ⟨(((((((((rawImage pr).data.set! 124 0x30).set! 125 0xff).set! 126 0xff).set! 127 0xff).set! 210 0xda).set! 211 0xfe).set! 212 0xff).set! 213 0xff)⟩

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 120),4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rbx) (.mem {base := some .rdi}),3⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rbp) (.mem {base := some .rsi}),3⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .r14) (.reg .r8),3⟩
abbrev i23 : Instr := ⟨.bin .cmp .q (.reg .rbx) (.reg .rbp),3⟩
abbrev i26 : Instr := ⟨.jcc .ae 239,6⟩
abbrev i32 : Instr := ⟨.lea .q .rax {base := some .rbp, disp := -1},4⟩
abbrev i36 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 40),4⟩
abbrev i40 : Instr := ⟨.jcc .ne 225,6⟩
abbrev i46 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 0}),3⟩
abbrev i49 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩
abbrev i54 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 8}),4⟩
abbrev i58 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax),5⟩
abbrev i63 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 16}),4⟩
abbrev i67 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax),5⟩
abbrev i72 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdx, disp := 24}),4⟩
abbrev i76 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax),5⟩
abbrev i81 : Instr := ⟨.bin .xor .d (.reg .r12) (.reg .r12),3⟩
abbrev i84 (pr : Preset) : Instr := ⟨.bin .cmp .q (.reg .r12) (.imm (addr (rounds pr))),4⟩
abbrev i88 : Instr := ⟨.jcc .ae 157,6⟩
abbrev i94 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .r12),5⟩
abbrev i99 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩
abbrev i104 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.imm 33),9⟩
abbrev i113 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 104},5⟩
abbrev i118 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 72},5⟩
abbrev i123 : Instr := ⟨.call (.rel (-208)),5⟩
abbrev i128 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}),5⟩
abbrev i133 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i135 : Instr := ⟨.muldiv .div .q (.reg .rbp),3⟩
abbrev i138 : Instr := ⟨.lea .q .r13 {base := some .rdx, index := some .rbp},4⟩
abbrev i142 : Instr := ⟨.bin .sub .q (.reg .r13) (.reg .rbx),3⟩
abbrev i145 : Instr := ⟨.mov .q (.reg .rax) (.reg .r13),3⟩
abbrev i148 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rbp),3⟩
abbrev i151 : Instr := ⟨.bin .cmp .q (.reg .r13) (.reg .rbp),3⟩
abbrev i154 : Instr := ⟨.cmov .ae .q .r13 (.reg .rax),4⟩
abbrev i158 : Instr := ⟨.mov .q (.reg .r15) (.reg .r13),3⟩
abbrev i161 : Instr := ⟨.bin .cmp .q (.reg .rbx) (.reg .r13),3⟩
abbrev i164 : Instr := ⟨.cmov .a .q .r15 (.reg .rbx),4⟩
abbrev i168 : Instr := ⟨.mov .q (.reg .rax) (.reg .r15),3⟩
abbrev i171 : Instr := ⟨.bin .and .q (.reg .rax) (.imm (-256)),6⟩
abbrev i177 : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r12),3⟩
abbrev i180 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax),5⟩
abbrev i185 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 32},5⟩
abbrev i190 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.imm 37),9⟩
abbrev i199 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 104},5⟩
abbrev i204 : Instr := ⟨.lea .q .rdx {base := some .rsp, disp := 72},5⟩
abbrev i209 : Instr := ⟨.call (.rel (-294)),5⟩
abbrev i214 : Instr := ⟨.mov .q (.reg .rax) (.reg .r15),3⟩
abbrev i217 : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 3),4⟩
abbrev i221 : Instr := ⟨.bin .and .d (.reg .rax) (.imm 31),3⟩
abbrev i224 : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rsp, index := some .rax, disp := 72}),5⟩
abbrev i229 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r15),3⟩
abbrev i232 : Instr := ⟨.bin .and .d (.reg .rcx) (.imm 7),3⟩
abbrev i235 : Instr := ⟨.shift .shr .d (.reg .rax) .cl,2⟩
abbrev i237 : Instr := ⟨.bin .test .b (.reg .rax) (.imm 1),2⟩
abbrev i239 : Instr := ⟨.cmov .ne .q .rbx (.reg .r13),4⟩
abbrev i243 : Instr := ⟨.un .inc .q (.reg .r12),3⟩
abbrev i246 : Instr := ⟨.jmp (.rel (-167)),5⟩
abbrev i251 : Instr := ⟨.mov .q (.mem {base := some .r14}) (.reg .rbx),3⟩
abbrev i254 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i256 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 120),4⟩
abbrev i260 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i262 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i264 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i266 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i268 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i269 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i270 : Instr := ⟨.ret,1⟩
abbrev i271 : Instr := ⟨.mov .d (.reg .rax) (.imm 5),5⟩
abbrev i276 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 120),4⟩
abbrev i280 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i282 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i284 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i286 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i288 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i289 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i290 : Instr := ⟨.ret,1⟩

def program (pr : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x53]),
   (1,i1,[0x55]),
   (2,i2,[0x41, 0x54]),
   (4,i4,[0x41, 0x55]),
   (6,i6,[0x41, 0x56]),
   (8,i8,[0x41, 0x57]),
   (10,i10,[0x48, 0x83, 0xec, 0x78]),
   (14,i14,[0x48, 0x8b, 0x1f]),
   (17,i17,[0x48, 0x8b, 0x2e]),
   (20,i20,[0x4d, 0x89, 0xc6]),
   (23,i23,[0x48, 0x39, 0xeb]),
   (26,i26,[0x0f, 0x83, 0xef, 0x00, 0x00, 0x00]),
   (32,i32,[0x48, 0x8d, 0x45, 0xff]),
   (36,i36,[0x48, 0xc1, 0xe8, 0x28]),
   (40,i40,[0x0f, 0x85, 0xe1, 0x00, 0x00, 0x00]),
   (46,i46,[0x48, 0x8b, 0x02]),
   (49,i49,[0x48, 0x89, 0x44, 0x24, 0x20]),
   (54,i54,[0x48, 0x8b, 0x42, 0x08]),
   (58,i58,[0x48, 0x89, 0x44, 0x24, 0x28]),
   (63,i63,[0x48, 0x8b, 0x42, 0x10]),
   (67,i67,[0x48, 0x89, 0x44, 0x24, 0x30]),
   (72,i72,[0x48, 0x8b, 0x42, 0x18]),
   (76,i76,[0x48, 0x89, 0x44, 0x24, 0x38]),
   (81,i81,[0x45, 0x31, 0xe4]),
   (84,i84 pr,[0x49, 0x83, 0xfc, UInt8.ofNat (rounds pr)]),
   (88,i88,[0x0f, 0x83, 0x9d, 0x00, 0x00, 0x00]),
   (94,i94,[0x4c, 0x89, 0x64, 0x24, 0x40]),
   (99,i99,[0x48, 0x8d, 0x7c, 0x24, 0x20]),
   (104,i104,[0x48, 0xc7, 0x44, 0x24, 0x68, 0x21, 0x00, 0x00, 0x00]),
   (113,i113,[0x48, 0x8d, 0x74, 0x24, 0x68]),
   (118,i118,[0x48, 0x8d, 0x54, 0x24, 0x48]),
   (123,i123,[0xe8, 0x30, 0xff, 0xff, 0xff]),
   (128,i128,[0x48, 0x8b, 0x44, 0x24, 0x48]),
   (133,i133,[0x31, 0xd2]),
   (135,i135,[0x48, 0xf7, 0xf5]),
   (138,i138,[0x4c, 0x8d, 0x2c, 0x2a]),
   (142,i142,[0x49, 0x29, 0xdd]),
   (145,i145,[0x4c, 0x89, 0xe8]),
   (148,i148,[0x48, 0x29, 0xe8]),
   (151,i151,[0x49, 0x39, 0xed]),
   (154,i154,[0x4c, 0x0f, 0x43, 0xe8]),
   (158,i158,[0x4d, 0x89, 0xef]),
   (161,i161,[0x4c, 0x39, 0xeb]),
   (164,i164,[0x4c, 0x0f, 0x47, 0xfb]),
   (168,i168,[0x4c, 0x89, 0xf8]),
   (171,i171,[0x48, 0x25, 0x00, 0xff, 0xff, 0xff]),
   (177,i177,[0x4c, 0x09, 0xe0]),
   (180,i180,[0x48, 0x89, 0x44, 0x24, 0x40]),
   (185,i185,[0x48, 0x8d, 0x7c, 0x24, 0x20]),
   (190,i190,[0x48, 0xc7, 0x44, 0x24, 0x68, 0x25, 0x00, 0x00, 0x00]),
   (199,i199,[0x48, 0x8d, 0x74, 0x24, 0x68]),
   (204,i204,[0x48, 0x8d, 0x54, 0x24, 0x48]),
   (209,i209,[0xe8, 0xda, 0xfe, 0xff, 0xff]),
   (214,i214,[0x4c, 0x89, 0xf8]),
   (217,i217,[0x48, 0xc1, 0xe8, 0x03]),
   (221,i221,[0x83, 0xe0, 0x1f]),
   (224,i224,[0x0f, 0xb6, 0x44, 0x04, 0x48]),
   (229,i229,[0x4c, 0x89, 0xf9]),
   (232,i232,[0x83, 0xe1, 0x07]),
   (235,i235,[0xd3, 0xe8]),
   (237,i237,[0xa8, 0x01]),
   (239,i239,[0x49, 0x0f, 0x45, 0xdd]),
   (243,i243,[0x49, 0xff, 0xc4]),
   (246,i246,[0xe9, 0x59, 0xff, 0xff, 0xff]),
   (251,i251,[0x49, 0x89, 0x1e]),
   (254,i254,[0x31, 0xc0]),
   (256,i256,[0x48, 0x83, 0xc4, 0x78]),
   (260,i260,[0x41, 0x5f]),
   (262,i262,[0x41, 0x5e]),
   (264,i264,[0x41, 0x5d]),
   (266,i266,[0x41, 0x5c]),
   (268,i268,[0x5d]),
   (269,i269,[0x5b]),
   (270,i270,[0xc3]),
   (271,i271,[0xb8, 0x05, 0x00, 0x00, 0x00]),
   (276,i276,[0x48, 0x83, 0xc4, 0x78]),
   (280,i280,[0x41, 0x5f]),
   (282,i282,[0x41, 0x5e]),
   (284,i284,[0x41, 0x5d]),
   (286,i286,[0x41, 0x5c]),
   (288,i288,[0x5d]),
   (289,i289,[0x5b]),
   (290,i290,[0xc3])]

theorem encodingMatches (pr : Preset) : (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 291 := by cases pr <;> decide

def callDisp (e : Env) := shaAddress e - (e.base + 59#64)
abbrev shaOps := Lantern.Proofs.X86_64.lantern_sha256_short.instrAt
def tailFetch (e : Env) := fetchWithSha
  (fetchAt (linkedBytes (callDisp e)) (shaOps (callDisp e)) e.base) (shaAddress e)
def tailLoaded (e : Env) (mem : Mem) :=
  bytesLoaded (linkedBytes (callDisp e)) e.base mem ∧ Crypto.X86_64.ImageLoaded (shaAddress e) mem
def tailEnv (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 0, bound := 656, fetch := tailFetch e, loaded := tailLoaded e }
def fetch (pr : Preset) (e : Env) (s : Cpu) :=
  (tailFetch e s).or (fetchAt (imageBytes pr) (instrAt pr) (origin e) s)
structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 80
  space : 371 ≤ shaOffset e
  tail : Lantern.Proofs.X86_64.lantern_sha256_short.ImageAt (tailEnv e e.cpu) (shaAddress e)
  name : e.calleeName e.base = "lantern_sha256_short"
  fetchEq : e.fetch = fetch pr e
  loaded : e.loaded = fun mem => bytesLoaded (imageBytes pr) (origin e) mem ∧ tailLoaded e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a => Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 832
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 832

variable {pr : Preset}

theorem Image.placed (h : Image e pr) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.2.2.1
theorem initial (ha : admitted e m a) : bytesLoaded (imageBytes a.preset) (origin e) e.cpu.mem ∧ tailLoaded e e.cpu.mem :=
  by have h := ha.2.1.loaded;rw [ha.1.loaded] at h;exact h

theorem liftRun {l : Log} (h : Image e pr) (r : Run (tailFetch e) s l t) : Run e.fetch s l t := by
  induction r with
  | nil => exact .nil _
  | step live ok _ ih =>
    exact .step live (by rw [h.fetchEq,fetch,ok];rfl) ih

private theorem shaOps_lt {disp : Val} {n : Nat} {i : Instr} (h : shaOps disp n = some i) :
    69 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [shaOps,Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 69 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (shaOps disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : shaOps disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => shaOps_lt h' h)


theorem absent (h : Image e pr) (pc : s.rip = origin e + addr i) (bound : i < 291) :
    tailFetch e s = none := by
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
  rw [tailFetch,fetchWithSha,fetchAt_localOnly _ _ _ (by omega),away];rfl

theorem getOp (h : Image e pr) (load : bytesLoaded (imageBytes pr) (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt pr i = some op)
    (bound : i < 291 ∧ i + op.len ≤ 291) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.ShuffledIndex
