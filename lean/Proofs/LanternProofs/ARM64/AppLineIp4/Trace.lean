import LanternProofs.ARM64.AppLineIp4.Ops

namespace Lantern.ARM64.AppLineIp4

open Arm64 Lantern.Contract Lantern.Models Lantern.Models.ARM64
open Lantern.Reference Lantern.Reference.AppLineIp4
open Lantern.Proofs.ARM64.Contract Lantern.Proofs.ARM64.Helpers Lantern.Proofs.ARM64.Helpers.Mem
open Lantern.Proofs.ARM64.lantern_app_store_slot
  (r get put load movZ regOp retInst event loadStep movZStep immOp subResult cmpStep subC subZ addRegStep subRegStep conditionZero conditionLo retStep
    getPutSame getPutOther getNext getPc pcAt advancePcAt pcForward)

open Lantern.Proofs.ARM64.lantern_node_size (lsl lsr lslStep lsrStep)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : State} {i n k : Nat} {bs : List Byte}

abbrev Trail := List Event
abbrev Play := Runs

structure Core (e : Env) (a : Args) (k i n : Nat)  (s : State) : Prop where
  pc : At e a s k
  ptr : get s 0 = addr a.value
  line : get s 1 = addr a.line
  ten : get s 10 = addr 10
  used : get s 11 = addr (a.used+n)
  pos : get s 12 = addr i

def lastLog (e : Env) (a : Args) : Trail :=
  [⟨pcAt e 26,e.state.sp,[⟨true,addr a.line,8⟩],none⟩,quiet e 27,quiet e 28]

def divLog (e : Env) : Nat → Trail → Trail
  | 0,tail => tail
  | k+1,tail => quiet e 10 :: quiet e 11 :: quiet e 12 :: quiet e 13 :: quiet e 14 :: quiet e 15 :: quiet e 16 :: divLog e k tail

def sendLog (e : Env) (a : Args) : Nat → Nat → Trail → Trail
  | _,0,tail => quiet e 24 :: quiet e 25 :: tail
  | n,k+1,tail =>
      quiet e 17 :: quiet e 18 :: (if a.used+n < 512 then quiet e 19 :: ⟨pcAt e 20,e.state.sp,[⟨true,addr (dst a+n),1⟩],none⟩ :: quiet e 21 :: quiet e 22 :: quiet e 23 :: sendLog e a (n+1) k tail else lastLog e a)

def beginLog (e : Env) (a : Args) (i : Nat) (tail : Trail) : Trail :=
  quiet e 3 :: ⟨pcAt e 4,e.state.sp,[⟨false,addr (a.value + i),1⟩],none⟩ :: quiet e 5 :: quiet e 6 :: quiet e 7 :: quiet e 8 :: (if i+1 = 4 then tail else quiet e 9 :: tail)

def groupLog (e : Env) (a : Args) : Nat → Nat → Nat → Trail
  | _,_,0 => lastLog e a
  | i,n,k+1 =>
      beginLog e a i (divLog e (digits a.ip[i]!.toNat).length
        (sendLog e a n (part a.ip i).length (groupLog e a (i+1) (n+(part a.ip i).length) k)))

def trace (e : Env) (a : Args) : Trail :=
  ⟨pcAt e 0,e.state.sp,[⟨false,addr a.line,8⟩],none⟩ :: quiet e 1 :: quiet e 2 :: groupLog e a 0 0 4

end Lantern.ARM64.AppLineIp4
