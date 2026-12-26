import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Integer tests for small linear relations. An enclosure is a separate
hypothesis. Kernel computation only needs multiplication of integer tables. -/
namespace Critical.Dual
open Finset

structure Data (n : ℕ) where
  tick : Fin n → ℤ
  w : Fin n → Fin n → ℤ
  q : Fin n → Fin n → ℤ
  t : Fin n → Fin n → ℤ
  last : Fin n → ℤ
  scale : ℤ
  cap : ℤ

variable {n : ℕ}

def check (d : Data n) (B : ℤ) : Prop :=
  0 < d.scale ∧ 0 ≤ d.cap ∧ 2 * B * d.cap < d.scale ∧
  (∀ i, |d.last i| ≤ d.cap) ∧ (∀ i j, |d.w i j| ≤ d.cap) ∧
  (∀ i j, d.w i j + d.last i * d.tick j = d.scale * d.q i j) ∧
  (∀ i j, (∑ k, d.t i k * d.q k j) = if i = j then 1 else 0)

instance (d : Data n) (B : ℤ) : Decidable (check d B) := by
  unfold check
  infer_instance

def mass (a : Fin n → ℤ) : ℤ := ∑ j, |a j|

def fits (d : Data n) (x : Fin n → ℝ) : Prop :=
  ∀ i, |(d.tick i : ℝ) - (10:ℝ)^84 * x i| ≤ 1

def Free (x : Fin n → ℝ) (B : ℤ) : Prop :=
  ∀ a : Fin n → ℤ, mass a ≤ B → (∑ i, x i * (a i : ℝ)) = 0 → ∀ i, a i = 0

theorem residual (d : Data n) (x : Fin n → ℝ) (a : Fin n → ℤ)
    (h : fits d x) (hz : (∑ i, x i * (a i : ℝ)) = 0) :
    |∑ i, d.tick i * a i| ≤ mass a := by
  have e : (∑ i, (d.tick i : ℝ) * (a i : ℝ)) =
      ∑ i, ((d.tick i : ℝ) - (10:ℝ)^84 * x i) * (a i : ℝ) := by
    simp_rw [sub_mul, mul_assoc]
    rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero]
  have t : |∑ i, (d.tick i : ℝ) * (a i : ℝ)| ≤ ∑ i, |(a i : ℝ)| := by
    rw [e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (h i)
  unfold mass
  exact_mod_cast t

theorem invert (d : Data n) (a : Fin n → ℤ)
    (ht : ∀ i j, (∑ k, d.t i k * d.q k j) = if i = j then 1 else 0)
    (hz : ∀ k, (∑ j, d.q k j * a j) = 0) (i : Fin n) : a i = 0 := by
  calc
    a i = ∑ j, (if i = j then (1:ℤ) else 0) * a j := by simp
    _ = ∑ j, (∑ k, d.t i k * d.q k j) * a j := by simp_rw [ht]
    _ = ∑ k, d.t i k * (∑ j, d.q k j * a j) := by
      simp_rw [sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ = 0 := by simp [hz]

theorem exclude {d : Data n} {B : ℤ} (good : check d B)
    (a : Fin n → ℤ) (ha : mass a ≤ B) (hr : |∑ j, d.tick j * a j| ≤ B) :
    ∀ i, a i = 0 := by
  obtain ⟨hs,hc,hlim,hl,hw,he,ht⟩ := good
  apply invert d a ht
  intro k
  have e : d.scale * (∑ j, d.q k j * a j) =
      (∑ j, d.w k j * a j) + d.last k * (∑ j, d.tick j * a j) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc, ← he, add_mul, mul_assoc]
  have b : |∑ j, d.w k j * a j| ≤ d.cap * B := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left ha hc)
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hw k j) (abs_nonneg _)
  have c : |d.last k * (∑ j, d.tick j * a j)| ≤ d.cap * B := by
    rw [abs_mul]
    exact mul_le_mul (hl k) hr (abs_nonneg _) hc
  have u : |d.scale * (∑ j, d.q k j * a j)| < d.scale := by
    rw [e]
    apply lt_of_le_of_lt (abs_add_le _ _) ((add_le_add b c).trans_lt ?_)
    linarith
  rw [abs_mul, abs_of_pos hs] at u
  by_contra ne
  have hn : (1:ℤ) ≤ |∑ j, d.q k j * a j| := by
    have := abs_pos.mpr ne
    omega
  exact (not_le.mpr u) (le_mul_of_one_le_right hs.le hn)

theorem certified {d : Data n} {B : ℤ} (h : check d B)
    {x : Fin n → ℝ} (hx : fits d x) : Free x B := by
  intro a ha hz
  exact exclude h a ha ((residual d x a hx hz).trans ha)

end Critical.Dual
