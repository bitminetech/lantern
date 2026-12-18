import LanternProofs.X86_64.ShuffledIndex.Equal
import LanternProofs.X86_64.lantern_sha256_short.Equal
import LanternProofs.X86_64.lantern_sr_hash.Equal
import LanternProofs.ComputeCommittee
import LanternModels.X86_64.lantern_compute_committeeImage
import LanternProofs.X86_64.lantern_app_fork.Steps
import LanternProofs.X86_64.lantern_app_store_slot.Execution

namespace Lantern.X86_64.ComputeCommittee

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.ComputeCommittee
open Lantern.Reference.ShuffledIndex (rounds roundBound prefixIndex prefixBound seedAt Seed inside rootExt)
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem
open Lantern.Proofs.X86_64.lantern_sha256_at (shaOffset shaAddress)
open Lantern.Proofs.X86_64.lantern_sha256_short (linkedBytes)
open Lantern.Proofs.X86_64.CryptoCall (fetchWithSha)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {e : Env} {m : Memory} {a : Args} {s t b : Cpu} {i p n k : Nat}


abbrev stepBound (m : Memory) (a : Args) :=
  100 + (120 + (300 + Crypto.X86_64.callSteps 33 + Crypto.X86_64.callSteps 37)*rounds a.preset)*width m a
abbrev Log := List (Val × Instr)
abbrev origin (e : Env) := e.base + 832#64

def rawImage (_ : Preset) := lantern_compute_committee.bytes0
theorem relocationTargets : lantern_compute_committee.relocations0 =
    [⟨172,"lantern_compute_shuffled_index","rel32"⟩] := by decide

def imageBytes (pr : Preset) : ByteArray :=
  ⟨(((((rawImage pr).data.set! 172 0x60).set! 173 0xfc).set! 174 0xff).set! 175 0xff)⟩

abbrev i0 : Instr := ⟨.push .q (.reg .rbx),1⟩
abbrev i1 : Instr := ⟨.push .q (.reg .rbp),1⟩
abbrev i2 : Instr := ⟨.push .q (.reg .r12),2⟩
abbrev i4 : Instr := ⟨.push .q (.reg .r13),2⟩
abbrev i6 : Instr := ⟨.push .q (.reg .r14),2⟩
abbrev i8 : Instr := ⟨.push .q (.reg .r15),2⟩
abbrev i10 : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 72),4⟩
abbrev i14 : Instr := ⟨.mov .q (.reg .rbx) (.reg .rdi),3⟩
abbrev i17 : Instr := ⟨.mov .q (.reg .rbp) (.reg .rsi),3⟩
abbrev i20 : Instr := ⟨.mov .q (.reg .r14) (.reg .r8),3⟩
abbrev i23 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}),4⟩
abbrev i27 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax),5⟩
abbrev i32 : Instr := ⟨.mov .q (.reg .rsi) (.mem {base := some .rdx}),3⟩
abbrev i35 : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rcx}),3⟩
abbrev i38 : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx),3⟩
abbrev i41 : Instr := ⟨.jcc .e (180),6⟩
abbrev i47 : Instr := ⟨.mov .q (.reg .r8) (.reg .rax),3⟩
abbrev i50 : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 1),4⟩
abbrev i54 : Instr := ⟨.jcc .e (160),6⟩
abbrev i60 : Instr := ⟨.muldiv .mul .q (.reg .rsi),3⟩
abbrev i63 : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx),3⟩
abbrev i66 : Instr := ⟨.jcc .ne (148),6⟩
abbrev i72 : Instr := ⟨.mov .q (.reg .rsi) (.reg .rax),3⟩
abbrev i75 : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
abbrev i78 : Instr := ⟨.mov .q (.reg .r13) (.reg .rax),3⟩
abbrev i81 : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi),3⟩
abbrev i84 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r8),3⟩
abbrev i87 : Instr := ⟨.bin .xor .d (.reg .rdx) (.reg .rdx),2⟩
abbrev i89 : Instr := ⟨.muldiv .div .q (.reg .rcx),3⟩
abbrev i92 : Instr := ⟨.mov .q (.reg .r12) (.reg .rax),3⟩
abbrev i95 : Instr := ⟨.bin .cmp .q (.reg .r12) (.reg .r13),3⟩
abbrev i98 : Instr := ⟨.jcc .e (5),2⟩
abbrev i100 : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .r13),3⟩
abbrev i103 : Instr := ⟨.jcc .b (122),2⟩
abbrev i105 : Instr := ⟨.mov .q (.reg .rax) (.reg .r13),3⟩
abbrev i108 : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .r12),3⟩
abbrev i111 : Instr := ⟨.lea .q .rdx {index := some .rax, scale := .s8, disp := 24},8⟩
abbrev i119 : Instr := ⟨.bin .cmp .q (.mem {base := some .r9}) (.reg .rdx),3⟩
abbrev i122 : Instr := ⟨.jcc .b (110),2⟩
abbrev i124 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 8}) (.imm 24),8⟩
abbrev i132 : Instr := ⟨.mov .q (.mem {base := some .r9, disp := 16}) (.reg .rax),4⟩
abbrev i136 : Instr := ⟨.lea .q .r15 {base := some .r9, disp := 24},4⟩
abbrev i140 : Instr := ⟨.bin .cmp .q (.reg .r12) (.reg .r13),3⟩
abbrev i143 : Instr := ⟨.jcc .ae (58),2⟩
abbrev i145 : Instr := ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .r12),5⟩
abbrev i150 : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 40},5⟩
abbrev i155 : Instr := ⟨.lea .q .rsi {base := some .rsp, disp := 32},5⟩
abbrev i160 : Instr := ⟨.mov .q (.reg .rdx) (.reg .rbp),3⟩
abbrev i163 : Instr := ⟨.mov .q (.reg .rcx) (.reg .r14),3⟩
abbrev i166 : Instr := ⟨.lea .q .r8 {base := some .rsp, disp := 48},5⟩
abbrev i171 : Instr := ⟨.call (.rel (-928)),5⟩
abbrev i176 : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩
abbrev i179 : Instr := ⟨.jcc .ne (24),2⟩
abbrev i181 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 48}),5⟩
abbrev i186 : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, index := some .rax, scale := .s8, disp := 24}),5⟩
abbrev i191 : Instr := ⟨.mov .q (.mem {base := some .r15}) (.reg .rax),3⟩
abbrev i194 : Instr := ⟨.bin .add .q (.reg .r15) (.imm 8),4⟩
abbrev i198 : Instr := ⟨.un .inc .q (.reg .r12),3⟩
abbrev i201 : Instr := ⟨.jmp (.rel (-63)),2⟩
abbrev i203 : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
abbrev i205 : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 72),4⟩
abbrev i209 : Instr := ⟨.pop .q (.reg .r15),2⟩
abbrev i211 : Instr := ⟨.pop .q (.reg .r14),2⟩
abbrev i213 : Instr := ⟨.pop .q (.reg .r13),2⟩
abbrev i215 : Instr := ⟨.pop .q (.reg .r12),2⟩
abbrev i217 : Instr := ⟨.pop .q (.reg .rbp),1⟩
abbrev i218 : Instr := ⟨.pop .q (.reg .rbx),1⟩
abbrev i219 : Instr := ⟨.ret,1⟩
abbrev i220 : Instr := ⟨.mov .d (.reg .rax) (.imm 4),5⟩
abbrev i225 : Instr := ⟨.jmp (.rel (-22)),2⟩
abbrev i227 : Instr := ⟨.mov .d (.reg .rax) (.imm 5),5⟩
abbrev i232 : Instr := ⟨.jmp (.rel (-29)),2⟩
abbrev i234 : Instr := ⟨.mov .d (.reg .rax) (.imm 1),5⟩
abbrev i239 : Instr := ⟨.jmp (.rel (-36)),2⟩

def program (_ : Preset) : List (Nat × Instr × List UInt8) :=
  [(0,i0,[0x53]),
   (1,i1,[0x55]),
   (2,i2,[0x41, 0x54]),
   (4,i4,[0x41, 0x55]),
   (6,i6,[0x41, 0x56]),
   (8,i8,[0x41, 0x57]),
   (10,i10,[0x48, 0x83, 0xec, 0x48]),
   (14,i14,[0x48, 0x89, 0xfb]),
   (17,i17,[0x48, 0x89, 0xf5]),
   (20,i20,[0x4d, 0x89, 0xc6]),
   (23,i23,[0x48, 0x8b, 0x43, 0x10]),
   (27,i27,[0x48, 0x89, 0x44, 0x24, 0x20]),
   (32,i32,[0x48, 0x8b, 0x32]),
   (35,i35,[0x48, 0x8b, 0x09]),
   (38,i38,[0x48, 0x85, 0xc9]),
   (41,i41,[0x0f, 0x84, 0xb4, 0x00, 0x00, 0x00]),
   (47,i47,[0x49, 0x89, 0xc0]),
   (50,i50,[0x48, 0x83, 0xc6, 0x01]),
   (54,i54,[0x0f, 0x84, 0xa0, 0x00, 0x00, 0x00]),
   (60,i60,[0x48, 0xf7, 0xe6]),
   (63,i63,[0x48, 0x85, 0xd2]),
   (66,i66,[0x0f, 0x85, 0x94, 0x00, 0x00, 0x00]),
   (72,i72,[0x48, 0x89, 0xc6]),
   (75,i75,[0x48, 0xf7, 0xf1]),
   (78,i78,[0x49, 0x89, 0xc5]),
   (81,i81,[0x48, 0x89, 0xf0]),
   (84,i84,[0x4c, 0x29, 0xc0]),
   (87,i87,[0x31, 0xd2]),
   (89,i89,[0x48, 0xf7, 0xf1]),
   (92,i92,[0x49, 0x89, 0xc4]),
   (95,i95,[0x4d, 0x39, 0xec]),
   (98,i98,[0x74, 0x05]),
   (100,i100,[0x4d, 0x39, 0xe8]),
   (103,i103,[0x72, 0x7a]),
   (105,i105,[0x4c, 0x89, 0xe8]),
   (108,i108,[0x4c, 0x29, 0xe0]),
   (111,i111,[0x48, 0x8d, 0x14, 0xc5, 0x18, 0x00, 0x00, 0x00]),
   (119,i119,[0x49, 0x39, 0x11]),
   (122,i122,[0x72, 0x6e]),
   (124,i124,[0x49, 0xc7, 0x41, 0x08, 0x18, 0x00, 0x00, 0x00]),
   (132,i132,[0x49, 0x89, 0x41, 0x10]),
   (136,i136,[0x4d, 0x8d, 0x79, 0x18]),
   (140,i140,[0x4d, 0x39, 0xec]),
   (143,i143,[0x73, 0x3a]),
   (145,i145,[0x4c, 0x89, 0x64, 0x24, 0x28]),
   (150,i150,[0x48, 0x8d, 0x7c, 0x24, 0x28]),
   (155,i155,[0x48, 0x8d, 0x74, 0x24, 0x20]),
   (160,i160,[0x48, 0x89, 0xea]),
   (163,i163,[0x4c, 0x89, 0xf1]),
   (166,i166,[0x4c, 0x8d, 0x44, 0x24, 0x30]),
   (171,i171,[0xe8, 0x60, 0xfc, 0xff, 0xff]),
   (176,i176,[0x48, 0x85, 0xc0]),
   (179,i179,[0x75, 0x18]),
   (181,i181,[0x48, 0x8b, 0x44, 0x24, 0x30]),
   (186,i186,[0x48, 0x8b, 0x44, 0xc3, 0x18]),
   (191,i191,[0x49, 0x89, 0x07]),
   (194,i194,[0x49, 0x83, 0xc7, 0x08]),
   (198,i198,[0x49, 0xff, 0xc4]),
   (201,i201,[0xeb, 0xc1]),
   (203,i203,[0x31, 0xc0]),
   (205,i205,[0x48, 0x83, 0xc4, 0x48]),
   (209,i209,[0x41, 0x5f]),
   (211,i211,[0x41, 0x5e]),
   (213,i213,[0x41, 0x5d]),
   (215,i215,[0x41, 0x5c]),
   (217,i217,[0x5d]),
   (218,i218,[0x5b]),
   (219,i219,[0xc3]),
   (220,i220,[0xb8, 0x04, 0x00, 0x00, 0x00]),
   (225,i225,[0xeb, 0xea]),
   (227,i227,[0xb8, 0x05, 0x00, 0x00, 0x00]),
   (232,i232,[0xeb, 0xe3]),
   (234,i234,[0xb8, 0x01, 0x00, 0x00, 0x00]),
   (239,i239,[0xeb, 0xdc])]

theorem encodingMatches (pr : Preset) : (program pr).flatMap (·.2.2) = (imageBytes pr).data.toList := by
  cases pr <;> decide
def instrAt (pr : Preset) (offset : Nat) : Option Instr :=
  ((program pr).find? (·.1 == offset)).map (·.2.1)
theorem bodySize (pr : Preset) : (imageBytes pr).size = 241 := by cases pr <;> decide

abbrev tailFetch := ShuffledIndex.fetch
def tailLoaded (pr : Preset) (e : Env) (mem : Mem) :=
  bytesLoaded (ShuffledIndex.imageBytes pr) (ShuffledIndex.origin e) mem ∧ ShuffledIndex.tailLoaded e mem
def tailEnv (pr : Preset) (e : Env) (s : Cpu) : Env :=
  { e with cpu := s, entryOffset := 80, bound := 832, fetch := tailFetch pr e, loaded := tailLoaded pr e }
def fetch (pr : Preset) (e : Env) (s : Cpu) :=
  (tailFetch pr e s).or (fetchAt (imageBytes pr) (instrAt pr) (origin e) s)
structure Image (e : Env) (pr : Preset) : Prop where
  offset : e.entryOffset = 832
  space : 1073 ≤ shaOffset e
  tail : ShuffledIndex.Image (tailEnv pr e e.cpu) pr
  name : e.calleeName (ShuffledIndex.origin e) = "lantern_compute_shuffled_index"
  fetchEq : e.fetch = fetch pr e
  loaded : e.loaded = fun mem => bytesLoaded (imageBytes pr) (origin e) mem ∧ tailLoaded pr e mem

def machine : Lantern.Contract.Machine Args :=
  { Lantern.Proofs.X86_64.Contract.machine spec argsList (fun _ => True) with
    admissible := fun e m a => Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 960
    returned := fun e f => Returned e f ∧ Crypto.X86_64.platformState f = Crypto.X86_64.platformState e.cpu }
abbrev admitted (e : Env) (m : Memory) (a : Args) :=
  Image e a.preset ∧ Admissible (argsList a) (Readable a) (Writable a) e m ∧ e.bound = 960

variable {pr : Preset}

theorem Image.placed (h : Image e pr) : e.base.toNat + e.textSize ≤ 2^64 := h.tail.placed
theorem initial (ha : admitted e m a) : bytesLoaded (imageBytes a.preset) (origin e) e.cpu.mem ∧ tailLoaded a.preset e e.cpu.mem :=
  by have h := ha.2.1.loaded;rw [ha.1.loaded] at h;exact h

theorem liftRun {l : Log} (h : Image e pr) (r : Run (tailFetch pr e) s l t) : Run e.fetch s l t := by
  induction r with
  | nil => exact .nil _
  | step live ok _ ih =>
    exact .step live (by rw [h.fetchEq,fetch,ok];rfl) ih

private theorem shaOps_lt {disp : Val} {n : Nat} {i : Instr} (h : ShuffledIndex.shaOps disp n = some i) :
    69 ≤ n → False := by
  intro hge
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge
  simp [ShuffledIndex.shaOps,Lantern.Proofs.X86_64.lantern_sha256_short.instrAt] at h

private theorem fetchAt_localOnly (disp : Val) (base : Val) (s : Cpu)
    (h : 69 ≤ (s.rip - base).toNat) :
    fetchAt (linkedBytes disp) (ShuffledIndex.shaOps disp) base s = none := by
  unfold fetchAt
  dsimp only
  cases hi : ShuffledIndex.shaOps disp (s.rip - base).toNat with
  | none => rfl
  | some ins => exact absurd hi (fun h' => shaOps_lt h' h)


theorem absent (h : Image e pr) (pc : s.rip = origin e + addr i) (bound : i < 241) :
    tailFetch pr e s = none := by
  have x := h.space
  have y := h.placed
  have z : shaOffset e + 1200 = e.textSize := by unfold shaOffset at *;omega
  have gap : (s.rip - e.base).toNat = 832+i := by
    rw [pc,origin,BitVec.add_assoc,BitVec.add_comm e.base,BitVec.add_sub_cancel,
      show (832#64 : Val) = addr 832 from rfl,← BitVec.ofNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have far : ¬(s.rip - shaAddress e).toNat < Crypto.X86_64.codeEnd := by
    have cancel (x y z : Val) : x + y - (x+z) = y-z := by bv_omega
    rw [pc,origin,BitVec.add_assoc,shaAddress,cancel,
      show (832#64 : Val) = addr 832 from rfl,← BitVec.ofNat_add,BitVec.toNat_sub,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 832+i < 2^64),
      Nat.mod_eq_of_lt (by omega : shaOffset e < 2^64),Nat.mod_eq_of_lt (by omega)]
    unfold Crypto.X86_64.codeEnd
    omega
  have away : Crypto.X86_64.fetch (shaAddress e) s = none := by
    simp only [Crypto.X86_64.fetch,guard,far,ite_false]
    rfl
  have no : fetchAt (ShuffledIndex.imageBytes pr) (ShuffledIndex.instrAt pr) (ShuffledIndex.origin e) s = none := by
    have off : (s.rip - ShuffledIndex.origin e).toNat = 752+i := by
      have eq : s.rip - ShuffledIndex.origin e = addr (752+i) := by
        rw [pc,origin,ShuffledIndex.origin];unfold addr;rw [BitVec.ofNat_add];bv_omega
      rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    unfold fetchAt
    dsimp only
    split
    · rw [off,ShuffledIndex.bodySize,ite_eq_right (by omega)]
    · rfl
  rw [tailFetch,ShuffledIndex.fetch,ShuffledIndex.tailFetch,fetchWithSha,
    fetchAt_localOnly _ _ _ (by omega),away,no];rfl

theorem getOp (h : Image e pr) (load : bytesLoaded (imageBytes pr) (origin e) s.mem)
    {op : Instr} (pc : s.rip = origin e + addr i) (code : instrAt pr i = some op)
    (bound : i < 241 ∧ i + op.len ≤ 241) : e.fetch s = some op := by
  rw [h.fetchEq,fetch,absent h pc bound.1]
  exact fetchAt_of_loaded _ _ _ _ i op load pc code (by rw [bodySize];exact bound.2) (by omega)

end Lantern.X86_64.ComputeCommittee
