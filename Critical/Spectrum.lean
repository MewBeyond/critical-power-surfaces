import Critical.Dual
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Split reduction tests. For each odd character we start from the two
Euler histograms. For double covers we start from the two signed integral
coefficients. The finite field counts themselves are audited separately. -/
namespace Critical.Spectrum

/-- The exponent 720720 in a chain of small powers. -/
def liftPow (x q : ℕ) : ℕ :=
  (((((x^16 % q)^9 % q)^5 % q)^7 % q)^11 % q)^13 % q

theorem liftPow_eq (x q : ℕ) : liftPow x q = x^720720 % q := by
  have step (u a b : ℕ) : (u^a % q)^b % q = u^(a*b) % q := by
    rw [pow_mul,← Nat.pow_mod]
  unfold liftPow
  rw [step,step,step,step,step]

/-- A short trial-division test on both primes. -/
def smallPrime (q : ℕ) : Bool :=
  decide (Nat.Prime q)

structure Witness where
  k : ℕ
  key : List ℕ
  p : ℕ
  q : ℕ
  z : ℕ
  hist₁ : List ℤ
  hist₂ : List ℤ
  roots : List ℕ
  limit : ℕ
  rigid : Bool

def residue (q : ℕ) (x : ℤ) := (x%(q:ℤ)).toNat

def hist (A : List ℤ) (z : ℕ) := A.foldr (fun n a => n+(z:ℤ)*a) (0:ℤ)

def Witness.coeff (w : Witness) (z : ℕ) : ℕ × ℕ :=
  if w.k == 2 then
    (residue w.q (w.hist₁.getD 0 0),residue w.q (w.hist₂.getD 0 0))
  else
    let a := 1 + hist w.hist₁ z
    (residue w.q a, residue w.q (a + hist w.hist₂ z))

/-- Vieta and duality. The nonzero check fixes the leading determinant
coefficient uniquely from the first two coefficients and their conjugates. -/
def Witness.vieta (w : Witness) : Bool :=
  let q := w.q
  let p := w.p
  let (a,b) := w.coeff w.z
  let (u,v) := w.coeff (w.z^(w.k-1) % q)
  match w.roots with
  | [x,y,z] =>
    let d := (q-(x*y*z % q)) % q
    (x+y+z+a)%q == 0 && (x*y+x*z+y*z)%q == b &&
      (u != 0 || v != 0) && d*u % q == b*p % q &&
      d*v % q == a*p^2 % q
  | [x,y,z,r] =>
    let d := (x*y*z*r)%q
    let s := x*y*z+x*y*r+x*z*r+y*z*r
    (x+y+z+r+a)%q == 0 && (x*y+x*z+y*z+x*r+y*r+z*r)%q == b &&
      (if w.k == 2 then d == p^2 % q && (s+a*p)%q == 0
       else v != 0 && (d*u+s*p)%q == 0 && d*v%q == b*p^2%q)
  | _ => false

def pairs (q target : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: l => (l.filter (fun y => x*y % q == target)).length + pairs q target l

def Witness.valid (w : Witness) : Bool :=
  let q := w.q
  let raised := w.roots.map fun x => liftPow x q
  smallPrime w.p && smallPrime q && w.p < q &&
    (w.k == 2 || w.k == 3 || w.k == 5) && w.p % w.k == 1 &&
    1 < w.z && w.z < q && w.z^w.k % q == 1 &&
    w.roots.all (fun x => 0 < x && x < q) && decide w.roots.Nodup &&
    w.vieta && (!w.rigid || decide raised.Nodup) &&
    pairs q (liftPow w.p q) raised == w.limit

/-- The discriminant in the two-prime obstruction. -/
theorem rosati {K : Type} [Field K] {F p a b : K} (h : F ≠ 0)
    (e : F^4+a*F^3+b*F^2+a*p*F+p^2 = 0) :
    (2*(F+p/F)+a)^2 = a^2-4*(b-2*p) := by
  field_simp
  linear_combination 4*e

end Critical.Spectrum
