import Critical.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The signed model and the ramification tensor. -/
namespace Critical
open Finset

structure Quad (K : Type) where
  A : K
  B : K
  C : K

namespace Quad
variable {K : Type} [Field K]

def atVal (F : Quad K) (x : K) := F.A*x^2+F.B*x+F.C
def disc (F : Quad K) := F.B^2-4*F.A*F.C

def shift (F : Quad K) (t : K) : Quad K :=
  ⟨F.A,F.B+2*t*F.A,F.atVal t⟩

theorem translated (F : Quad K) (t x : K) : (F.shift t).atVal x = F.atVal (x+t) := by
  unfold shift atVal
  dsimp
  ring

theorem translatedDisc (F : Quad K) (t : K) : (F.shift t).disc = F.disc := by
  simp only [shift,disc,atVal]
  ring

theorem step (F : Quad K) (x h : K) :
    F.atVal (x+2*h)-2*F.atVal (x+h)+F.atVal x = 2*F.A*h^2 := by
  unfold atVal
  ring

theorem third (F : Quad K) (x h : K) :
    F.atVal (x+3*h)-3*F.atVal (x+2*h)+3*F.atVal (x+h)-F.atVal x = 0 := by
  unfold atVal
  ring

theorem secant {F : Quad K} {x y : K} (n : x ≠ y) (e : F.atVal x = F.atVal y) :
    F.A*(x+y)+F.B = 0 := by
  apply (mul_eq_zero.mp (show (x-y)*(F.A*(x+y)+F.B) = 0 from ?_)).resolve_left (sub_ne_zero.mpr n)
  unfold atVal at e
  linear_combination e

theorem three {F : Quad K} {x y z : K}
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (hx : F.atVal x = 0) (hy : F.atVal y = 0) (hz : F.atVal z = 0) :
    F.A = 0 ∧ F.B = 0 ∧ F.C = 0 := by
  have e := secant a (hx.trans hy.symm)
  have f := secant b (hx.trans hz.symm)
  have k : F.A*(y-z) = 0 := by linear_combination e - f
  have r := (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr c)
  rw [r, zero_mul,zero_add] at e
  exact ⟨r,e,by simpa [atVal,r,e] using hx⟩

theorem same {F G : Quad K} {x y z : K}
    (a : x ≠ y) (b : x ≠ z) (c : y ≠ z)
    (hx : F.atVal x = G.atVal x) (hy : F.atVal y = G.atVal y)
    (hz : F.atVal z = G.atVal z) : F = G := by
  let L : Quad K := ⟨F.A-G.A,F.B-G.B,F.C-G.C⟩
  have u : ∀ t, L.atVal t = F.atVal t - G.atVal t := by
    intro t
    simp only [L,atVal]
    ring
  obtain ⟨p,q,r⟩ := three a b c ((u x).trans (sub_eq_zero.mpr hx))
    ((u y).trans (sub_eq_zero.mpr hy)) ((u z).trans (sub_eq_zero.mpr hz))
  dsimp [L] at p q r
  cases F
  cases G
  simp_all only [sub_eq_zero]

variable [CharZero K]

theorem centered (F : Quad K) (t : K) (nonzero : t ≠ 0) :
    F.atVal t = F.atVal (-t) ↔ F.B = 0 := by
  constructor
  · intro h
    have n : t ≠ -t := by
      intro e
      have j : (2:K)*t = 0 := by linear_combination e
      exact nonzero ((mul_eq_zero.mp j).resolve_left (by norm_num))
    simpa using secant n h
  · intro h
    simp [atVal,h]

omit [CharZero K] in
/-- Monic in the affine chart, with two distinct finite roots. -/
theorem opposite {r s : K} (h : s = -r) :
    (Quad.mk 1 (-(r+s)) (r*s)).B = 0 := by simp [h]

end Quad

namespace Surface
variable {K : Type} [Field K] {I : Type} [Fintype I]

def Signed (k : ℕ) (marks roots : I → K) (F : Quad K) : Prop :=
  (∃ i, roots i ≠ 0) ∧ ∀ i, F.atVal (marks i) = roots i ^ k

theorem independent {F : Quad K} {marks roots : I → K} {k : ℕ}
    (hk : 1 < k) (inj : Function.Injective marks) (s : Signed k marks roots F)
    (u : I → K) (rel : (∑ i, u i) = 0) (rel' : (∑ i, u i * marks i) = 0)
    (jac : ∀ i, u i * roots i^(k-1) = 0) : ∀ i, u i = 0 := by
  classical
  have zero (i) (hu : u i ≠ 0) : F.atVal (marks i) = 0 := by
    have w := (mul_eq_zero.mp (jac i)).resolve_left hu
    rw [s.2]
    have z : roots i = 0 := pow_eq_zero w
    rw [z, zero_pow (by omega : k ≠ 0)]
  intro i
  by_contra hi
  by_cases h : ∃ j, j ≠ i ∧ u j ≠ 0
  · obtain ⟨j,hji,hj⟩ := h
    have van (l : I) (hli : l ≠ i) : u l * (marks l-marks j) = 0 := by
      by_cases e : l = j
      · simp [e]
      by_cases v : u l = 0
      · simp [v]
      obtain ⟨a,b,c⟩ := Quad.three (inj.ne hji) (inj.ne (Ne.symm e)) (inj.ne hli.symm)
        (zero j hj) (zero i hi) (zero l v)
      obtain ⟨r,hr⟩ := s.1
      have : roots r ^ k = 0 := by rw [← s.2]; simp [Quad.atVal,a,b,c]
      exact False.elim (hr (pow_eq_zero this))
    have er : (∑ l, u l*(marks l-marks j)) = 0 := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,← sum_mul,rel,rel',zero_mul,sub_zero]
    rw [sum_eq_single i (fun l _ hli => van l hli) (by simp)] at er
    exact (inj.ne hji.symm) (sub_eq_zero.mp ((mul_eq_zero.mp er).resolve_left hi))
  · rw [sum_eq_single i (fun j _ hji => by
        by_contra v
        exact h ⟨j,hji,v⟩) (by simp)] at rel
    exact hi rel

theorem tensor (a b u v : K) :
    (a+b)*(u+v)*(a*v+b*u)-(a*v+b*u)^2-a*b*(u+v)^2 =
      (a-b)^2*u*v := by ring

theorem branchChart (s t x y r : K) (k : ℕ) :
    s*t*(r*x^k*y)-(r*x^k*y)^2-x^(k+1)*t^2 =
    x^k*(r*s*t*y-r^2*x^k*y^2-x*t^2) := by
  rw [pow_succ]
  ring

theorem mobius (a b c d x y : K) :
    (a*x+b)*(c*y+d)-(a*y+b)*(c*x+d) = (a*d-b*c)*(x-y) := by ring

def numbers (n k : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  let D := k^(n-3)
  let r := (n-3)*k-n
  let e := D*((r^2+(n-3)*k^2-n)/2)
  let χ := (r^2*D+e)/12
  (D,r^2*D,e,χ,χ-1,e-2)

theorem invariants :
    numbers 8 2 = (32,128,256,32,31,254) ∧
    numbers 6 3 = (27,243,405,54,53,403) ∧
    numbers 5 5 = (25,625,875,125,124,873) := by decide +kernel

end Surface
end Critical
