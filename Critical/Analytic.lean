import Critical.Dual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Finite algebra in the uniformization certificates. The interval
inclusions for the ODE solutions are verified outside Lean. -/
namespace Critical.Analytic
open Finset

/-- The two indicial exponents of a marked pole. -/
theorem indicial (u : ℝ) :
    ((1+u)/2)*((1+u)/2-1)+(1-u^2)/4 = 0 ∧
    ((1-u)/2)*((1-u)/2-1)+(1-u^2)/4 = 0 := by
  constructor <;> ring

/-- The residue at a pole after a fractional-linear substitution. -/
theorem transformed (s L v t a : ℝ) (hl : L ≠ 0) (hv : v ≠ 1)
    (ht : t ≠ 1) (hne : t ≠ v) :
    let w := L*t/(1-t)-L*v/(1-v)
    let c := L*a/(1-v)^2+2*s/(1-v)
    (s/w^2+a/w)*(L/(1-t)^2)^2 =
      s/(t-v)^2+c/(t-v) +
        c/(1-t)+(L*a/(1-v)+s)/(1-t)^2+L*a/(1-t)^3 := by
  have e : L*t/(1-t)-L*v/(1-v) = L*(t-v)/((1-t)*(1-v)) := by
    have a₁ := sub_ne_zero.mpr hv.symm
    have a₂ := sub_ne_zero.mpr ht.symm
    field_simp
    ring
  have a₁ := sub_ne_zero.mpr hv.symm
  have a₂ := sub_ne_zero.mpr ht.symm
  have a₃ := sub_ne_zero.mpr hne
  dsimp
  rw [e]
  field_simp
  ring

theorem connection (u v du dv f g df dg k : ℝ) (wr : u*dv-v*du = 2/k)
    (hk : k ≠ 0) :
    let a := (dv*f+v*df)*k/2
    let b := (-du*f-u*df)*k/2
    let c := (dv*g+v*dg)*k/2
    let d := (-du*g-u*dg)*k/2
    u*a+v*b=f ∧ du*a+dv*b= -df ∧
    u*c+v*d=g ∧ du*c+dv*d= -dg ∧
    a*d-b*c = (g*df-f*dg)*k/2 := by
  have e := (eq_div_iff hk).mp wr
  dsimp
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination f*e/2
  · linear_combination -df*e/2
  · linear_combination g*e/2
  · linear_combination -dg*e/2
  · linear_combination (g*df-f*dg)*k*e/4

/-- The circle identities are polynomial identities after clearing
denominators. Here x is the real part and z is the squared modulus. -/
theorem circles (a b c d x z : ℝ) :
    a*b*(c^2+2*c*d*x+d^2*z) - c*d*(a^2+2*a*b*x+b^2*z) =
      (a*d-b*c)*(b*d*z-a*c) := by ring

theorem inverse (a b c d u w : ℝ) (e : (a+b*w)*u=c+d*w)
    (h : b*u-d ≠ 0) : w = (c-a*u)/(b*u-d) := by
  apply (eq_div_iff h).mpr
  linear_combination e

/-- A single induction step for the absolutely convergent majorant.
The weighted convolution is bounded by a geometric derivative sum. -/
theorem majorize {n : ℕ} (A B : Fin n → ℝ) (C D w : ℝ)
    (hd : 0 < D) (hc : 0 ≤ C) (hw : |w| * D ≤ ∑ j, |A j|)
    (h : ∀ j, |A j| ≤ C*B j) (s : ∑ j, B j ≤ D) : |w| ≤ C := by
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ ∑ j, |A j| := hw
    _ ≤ ∑ j, C*B j := sum_le_sum (fun i _ => h i)
    _ = C*∑ j, B j := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left s hc

/-- The two scaled geometric series bounds at the first inductive index. -/
theorem tail_constants :
    32*(1/2:ℝ)*(5/8) < 100*101*(5/8-1/2)^2 ∧
    32*(5/6:ℝ)*(9/10) < 100*101*(9/10-5/6)^2 := by norm_num

/-- Exact form of the Cauchy and finite-difference margin for the
Brouwer box, simultaneously for the three parameter counts. -/
theorem cauchy_margin (q : ℝ) (hq : q ≤ 3) :
    let D : ℝ := 1/10^10
    let η : ℝ := 1/10^55
    let ε : ℝ := 1/10^115
    (1/10^30+1000*2000*q*η/D^2)*ε+1000*(1/10^140+2000*(ε/D)^2) < ε/2 := by
  dsimp
  norm_num
  linarith

/-- Trace of the product and trace of its square using determinant one. -/
theorem trace (a b c d : ℝ) (h : a*d-b*c=1) :
    a^2+b*c+c*b+d^2 = (a+d)^2-2 := by
  linear_combination -2*h

theorem rotations (c s L R : ℝ) (h : c^2+s^2=1) :
    c*c+s*(R*s)+(-s)*(-L*s)+c*c = 2+2*((L+R)/2-1)*s^2 := by
  linear_combination 2*h

end Critical.Analytic
