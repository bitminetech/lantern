import LanternProofs.X86_64.AppLineIp4.Ops

namespace Lantern.X86_64.AppLineIp4

open X86 Lantern.Models Lantern.Models.X86_64
open Lantern.Reference Lantern.Reference.AppLineIp4 Lantern.Contract
open Lantern.Proofs.X86_64.Contract Lantern.Proofs.X86_64.Helpers Lantern.Proofs.X86_64.Helpers.Mem

open Lantern.Proofs.X86_64.lantern_node_size (shift shlStep shrStep)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

set_option maxHeartbeats 4000000

variable {e : Env} {m : Lantern.Reference.Memory} {a : Args} {s : Cpu} {i n k : Nat} {bs : List Byte}

structure LiveAt (e : Env) (k : Nat) (s : Cpu) : Prop where
  atPC : At e s k s.mem
  code : bytesLoaded imageBytes e.base s.mem

abbrev Trail := Log × List DataAccess
def cons (e : Env) (pc : Nat) (op : Instr) (d : List DataAccess) (t : Trail) : Trail :=
  ((e.base+addr pc,op)::t.1,d++t.2)
def Play (e : Env) (m : Memory) (a : Args) (s : Cpu) (t : Trail) :=
  Runs e m a s t.1 t.2

theorem pre {t : Cpu} (ha : admitted e m a) (h : LiveAt e k s) {op : Instr}
    (enc : Enc k op) (eq : t = step op s)
    (nr : isReturn op = false) (nc : isCall op = false) (nm : callName e s op = none)
    (d : List DataAccess) (obs : accessOf op s = d) (tail : Trail)
    (rest : Play e m a t tail) : Play e m a s (cons e k op d tail) :=
  prepend ha h.atPC h.code enc.1 enc.2 eq nr nc nm obs rest

theorem LiveAt.next {t : Cpu} {j : Nat} (h : LiveAt e k s) (atPC : At e t j s.mem) :
    LiveAt e j t := ⟨atPC.self,atPC.memory.symm ▸ h.code⟩

structure Core (e : Env) (a : Args) (k i n : Nat)  (s : Cpu) : Prop where
  pc : LiveAt e k s
  ptr : s.regs.get .rdi = addr a.value
  line : s.regs.get .rsi = addr a.line
  ten : s.regs.get .rcx = addr 10
  used : s.regs.get .r8 = addr (a.used+n)
  pos : s.regs.get .r9 = addr i

def lastLog (e : Env) (a : Args) : Trail :=
  cons e 95 i95 [⟨true,addr a.line,8⟩] ((exitPath e 98,returnData e))

def divLog (e : Env) : Nat → Trail → Trail
  | 0,tail => tail
  | k+1,tail => cons e 41 i41 [] (cons e 43 i43 [] (cons e 46 i46 [] (cons e 50 i50 [] (cons e 54 i54 [] (cons e 57 i57 [] (cons e 60 i60 [] (divLog e k tail)))))))

def sendLog (e : Env) (a : Args) : Nat → Nat → Trail → Trail
  | _,0,tail => cons e 89 i89 [] (cons e 93 i93 [] (tail))
  | n,k+1,tail =>
      cons e 62 i62 [] (cons e 69 i69 [] ((if a.used+n < 512 then cons e 71 i71 [⟨true,addr (dst a+n),1⟩] (cons e 76 i76 [] (cons e 80 i80 [] (cons e 84 i84 [] (cons e 87 i87 [] (sendLog e a (n+1) k tail))))) else lastLog e a)))

def beginLog (e : Env) (a : Args) (i : Nat) (tail : Trail) : Trail :=
  cons e 14 i14 [⟨false,addr (a.value + i),1⟩] (cons e 19 i19 [] (cons e 23 i23 [] (cons e 29 i29 [] (cons e 33 i33 [] ((if i+1 = 4 then tail else cons e 35 i35 [] (tail)))))))

def groupLog (e : Env) (a : Args) : Nat → Nat → Nat → Trail
  | _,_,0 => lastLog e a
  | i,n,k+1 =>
      beginLog e a i (divLog e (digits a.ip[i]!.toNat).length
        (sendLog e a n (part a.ip i).length (groupLog e a (i+1) (n+(part a.ip i).length) k)))

def trace (e : Env) (a : Args) : Trail :=
  cons e 0 i0 [⟨false,addr a.line,8⟩] (cons e 3 i3 [] (cons e 8 i8 [] (groupLog e a 0 0 4)))

end Lantern.X86_64.AppLineIp4
