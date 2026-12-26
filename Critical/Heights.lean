import Critical.Dual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Height descent. H is the height in the original projective coordinates.
D is the logarithmic root discriminant, or the relative ramification
charge. W is 1 in the first case and the base error weight in the second.
This module takes the indicated Vojta inequalities as hypotheses. -/
namespace Critical.Height
open Finset

/-- The second canonical presentation is (J + bA) - (r-1)K. -/
structure Presentations (H c D W C₀ C₁ : ℝ) where
  r : ℝ
  b : ℝ
  η : ℝ
  J : ℝ
  K₀ : ℝ
  K₁ : ℝ
  hr : 1 ≤ r
  coeff : b = r*(c+η)
  nonnegative : 0 ≤ J
  equality : K₁ = J+b*H-(r-1)*K₀
  upper₀ : K₀ ≤ D+η*H+C₀*W
  upper₁ : K₁ ≤ D+η*H+C₁*W

theorem eliminate {H c D W C₀ C₁ C : ℝ} (P : Presentations H c D W C₀ C₁)
    (hw : 0 ≤ W) (c₀ : C₀ ≤ C) (c₁ : C₁ ≤ C) : c*H ≤ D+C*W := by
  have hr : 0 < P.r := by linarith [P.hr]
  have e0 := P.upper₀.trans (add_le_add_left (mul_le_mul_of_nonneg_right c₀ hw) _)
  have e1 := P.upper₁.trans (add_le_add_left (mul_le_mul_of_nonneg_right c₁ hw) _)
  have m := mul_le_mul_of_nonneg_left e0 (sub_nonneg.mpr P.hr)
  rw [P.equality, P.coeff] at e1
  apply le_of_mul_le_mul_left _ hr
  linarith only [m,e1,P.nonnegative]

theorem surface {H a c D W C : ℝ}
    (upper : a*H ≤ D+(a-c)*H+C*W) : c*H ≤ D+C*W := by
  linarith

/-- A finite cover consists of the surface chart, curve charts with
two presentations and a finite exceptional family of direct estimates. -/
inductive Bound (H c D W C : ℝ) : Prop where
  | global (a : ℝ) (upper : a*H ≤ D+(a-c)*H+C*W)
  | curve (c₀ c₁ : ℝ) (P : Presentations H c D W c₀ c₁)
      (le₀ : c₀ ≤ C) (le₁ : c₁ ≤ C)
  | finite (hc : c*H ≤ C) (hp : 0 ≤ C)

theorem descend {I X : Type} (S : Finset I) (H D W : X → ℝ) (C : I → ℝ)
    (c : ℝ) (nonneg : ∀ x, 0 ≤ D x) (weight : ∀ x, 1 ≤ W x)
    (cover : ∀ x, ∃ i ∈ S, Bound (H x) c (D x) (W x) (C i)) (x : X) :
    c*H x ≤ D x + (∑ i ∈ S, |C i|) * W x := by
  obtain ⟨i,hi,cert⟩ := cover x
  have hw : 0 ≤ W x := le_trans (by norm_num) (weight x)
  have hC : C i ≤ (∑ j ∈ S, |C j|) := (le_abs_self _).trans
    (single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j)) hi)
  apply le_trans _ (add_le_add_left (mul_le_mul_of_nonneg_right hC hw) (D x))
  cases cert with
  | global a h => exact surface h
  | curve c₀ c₁ P l₀ l₁ => exact eliminate P hw l₀ l₁
  | finite h p =>
    have u := mul_le_mul_of_nonneg_left (weight x) p
    linarith only [nonneg x,h,u]

theorem scale {B H D W C : ℝ} (hb : 0 < B)
    (h : (1/B)*H ≤ D+C*W) : H ≤ B*D+(B*C)*W := by
  have t := mul_le_mul_of_nonneg_left h hb.le
  rw [← mul_assoc,mul_one_div,div_self hb.ne',one_mul,mul_add,← mul_assoc] at t
  exact t

theorem fixed_field {B H D D₀ C : ℝ} (hb : 0 < B)
    (h : (1/B)*H ≤ D+C*1) (tower : D ≤ D₀) : H ≤ B*D₀+B*C := by
  have t := scale hb h
  rw [mul_one] at t
  exact t.trans (add_le_add_right (mul_le_mul_of_nonneg_left tower hb.le) _)

/-- Absorb the interpolation bound on the point discriminant.
Strictness is essential. -/
theorem absorb {H D c R C L : ℝ} (ev : c*H ≤ D + C)
    (disc : D ≤ 2*R*H + L) (gap : 2*R < c) :
    H ≤ (C+L)/(c-2*R) := by
  apply (le_div_iff₀ (sub_pos.mpr gap)).mpr
  linarith

/-- Galois actions are kept abstract. The hypotheses say that a point
lies on a unique geometric component, equivariantly for the action. -/
theorem component_fix {G X Y : Type} (g : G) (onX : G → X → X)
    (onY : G → Y → Y) (lies : X → Y → Prop)
    (equiv : ∀ x y, lies x y → lies (onX g x) (onY g y))
    {x : X} {y : Y} (hx : onX g x = x) (hy : lies x y)
    (unique : ∀ z, lies x z → z = y) : onY g y = y := by
  apply unique
  simpa only [hx] using equiv x y hy

theorem lift_fix {X Y : Type} (g : X → X) (γ : Y → Y) (ν : Y → X)
    (commute : ∀ y, ν (γ y) = g (ν y)) (y : Y)
    (single : ∀ z, ν z = ν y → z = y) : γ y = y ↔ g (ν y) = ν y := by
  constructor
  · intro u
    rw [← commute,u]
  · intro u
    exact single _ ((commute _).trans u)

end Critical.Height
