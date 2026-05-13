import Mathlib.Data.Real.Basic
import Library.Basic
import Library.Tactic.ModEq

math2001_init

def Congreuent (x y n:ℤ)  := ∃ k:ℤ, k*n=x-y --First define Congruency as relation

lemma CongReflexive (x n:ℤ) : Congreuent x x n  := by -- Prove its Reflexiive
use 0
ring

lemma CongSymmetric (x y n:ℤ) (h:Congreuent x y n): Congreuent y x n := by
obtain ⟨k,hk⟩ := h
use -k
calc
 -k*n=-(k*n):= by ring
 _=-(x-y):= by rw [hk]
 _=y-x:= by ring

lemma notCongAntiSymm :∃ (x y n:ℤ), Congreuent x y n ∧ Congreuent y x n  ∧ x≠y  := by
use 0, 5, 5
constructor
.
 use -1
 ring
.
 constructor
 .
  use 1
  ring
 .
  numbers

lemma CongTranstive {x y z n : ℤ}
 (h1 : Congreuent x y n) (h2 : Congreuent y z n) : Congreuent x z n := by
obtain ⟨k,hk⟩ := h1
obtain ⟨k1,hk1⟩ := h2
use k+k1
calc
(k+k1)*n=(k*n)+(k1*n):= by ring
_= x-y + (y-z):= by rw[hk,hk1]
_=x-z:=by ring
--Proving arethmeitc operatrions
lemma CongAdd {x y a b n : ℤ}  (h1 : Congreuent x y n) (h2 : Congreuent a b n) :
Congreuent (x+a) (y+b) n:= by
obtain ⟨k,hk⟩ := h1
obtain ⟨k1,hk1⟩ := h2
use k + k1
calc
(k+k1)*n=(k*n)+(k1*n):= by ring
_=(x-y)+(a-b):= by rw[hk,hk1]
_=x+a - (y+b):= by ring

lemma CongSub {x y a b n : ℤ}  (h1 : Congreuent x y n) (h2 : Congreuent a b n) :
Congreuent (x-a) (y-b) n:= by
obtain ⟨k,hk⟩ := h1
obtain ⟨k1,hk1⟩ := h2
use k - k1
calc
(k-k1)*n=(k*n)-(k1*n):= by ring
_=(x-y)-(a-b):= by rw[hk,hk1]
_=x-a - (y-b):= by ring

lemma CongMul {x y a b n : ℤ}  (h1 : Congreuent x y n) (h2 : Congreuent a b n) :
Congreuent (x*a) (y*b) n:= by
obtain ⟨k,hk⟩ := h1
obtain ⟨k1,hk1⟩ := h2
use k*a + k1*y
calc
(k*a+k1*y)*n=(k*n)*a+(k1*n)*y:= by ring
_=(x-y)*a+(a-b)*y:= by rw[hk,hk1]
_=x*a-y*a+y*a-y*b:= by ring
_=x*a-y*b:= by ring

lemma CongmulSq {x y n : ℤ}  (h1 : Congreuent x y n):
Congreuent (x*x) (y*y) n:= by
apply CongMul h1 h1

lemma CongMulbyConst {x y n : ℤ}  (h1 : Congreuent x y n): Congreuent (c*x) (c*y) n:= by
obtain ⟨k,hk⟩ := h1
use c*k

calc
c* k*n = c*(k*n):= by ring
_=c*(x-y):= by rw[hk]
_=c*x- c*y := by ring

lemma CongAddbyConst {x y n a: ℤ}  (h1 : Congreuent x y n): Congreuent (x+a) (y+a) n:= by
obtain ⟨k,hk⟩ := h1
use k
calc
k*n=k*n+a-a := by ring
_= x-y +a-a:= by rw[hk]
_= x+a-(y+a):= by ring


lemma CongModOne {x y:ℤ}: Congreuent x y 1:= by
use x-y
ring

lemma CongModZero {x y:ℤ} (h : Congreuent x y 0): x=y:= by
obtain ⟨k,hk⟩ := h
calc
 x=(x-y)+y:= by ring
 _=(k*0)+y:= by rw[hk]
 _=y:= by ring
