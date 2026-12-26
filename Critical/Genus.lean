import Critical.Contacts
import Critical.Surface

/-! Positive slopes, residual symmetry and the two explicit divisors. -/
namespace Critical.Contacts
open Finset
variable {I : Type} [Fintype I] {n k H B g d : ℤ}

theorem double_slope (hk : 2 ≤ k) (degree : H = k*d)
    (D : Double n k g H I) : (n*(k-1)-4*k)*d ≤ 2*(2*g-2) := by
  have hsum := sum_nonneg (s := univ) (fun i _ => (local_bound hk (D.p i)).1)
  have b := mul_nonneg (show 0 ≤ k by omega) D.away
  have e := budget D
  subst H
  apply le_of_mul_le_mul_left _ (show 0 < k by omega)
  linarith

theorem split_slope (hk : 2 ≤ k) (hB : B ≤ H)
    (shape : 4*k ≤ n*(k-1)) (degree : H+B = k*d) (p : I → Place k)
    (visits : (∑ i, (p i).t) = n*H) (diagonal : (∑ i, (p i).j) = H+B)
    (rh : n*H - ∑ i, (p i).v ≤ 2*g-2+2*H) :
    (n*(k-1)-4*k+2)*d ≤ 2*(2*g-2) := by
  have w := sum_le_sum (s := univ) (fun i _ => split_bound hk (p i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, visits,diagonal] at w
  have e := mul_le_mul_of_nonneg_left rh (show 0 ≤ k by omega)
  have c := mul_le_mul_of_nonneg_left hB (show 0 ≤ k-1 by omega)
  have hs : (n*(k-1)-4*k+2)*H ≤ k*(2*g-2) := by linarith
  have hi := mul_le_mul_of_nonneg_left (show k*d ≤ 2*H by omega)
    (show 0 ≤ n*(k-1)-4*k+2 by omega)
  apply le_of_mul_le_mul_left _ (show 0 < k by omega)
  linarith

theorem repeated_slope (hk : 2 ≤ k) (d0 : 0 < d)
    (e : 2*(2*g-2) = (n*(k-1)-2*k)*d) :
    (n*(k-1)-4*k)*d < 2*(2*g-2) := by
  rw [e]
  exact mul_lt_mul_of_pos_right (by omega) d0

/-- The diagonal, the discriminant and a marked tensor chart. -/
theorem disc_chart {K : Type} [CommRing K] (S P dS dP : K) :
    16*(S*dS*dP-dP^2-P*dS^2) =
      4*(S^2-4*P)*dS^2-(2*S*dS-4*dP)^2 := by ring

theorem marked_zero {K : Type} [CommRing K] (j : ℕ) (s a b : K) :
    s*(0:K)*a*b-s^2*(0:K)^(j+1)*b^2-(0:K)*a^2 = 0 := by simp

theorem opposite_roots {K : Type} [Field K] (a b : K)
    (distinct : a ≠ b) (cosets : b = a ∨ b = -a) :
    (Quad.mk 1 (-(a+b)) (a*b)).B = 0 := by
  exact Quad.opposite (cosets.resolve_left (Ne.symm distinct))

theorem fixed_exclusion {X R : Type} (α β : X → R) (ι : R → R)
    (onto : Function.Surjective α) (y : R) (hy : ι y = y)
    (graph : ∀ x, β x = ι (α x)) (avoids : ∀ x, α x = y → β x ≠ y) : False := by
  obtain ⟨x,hx⟩ := onto y
  exact avoids x hx (by rw [graph,hx,hy])

def symmetric (k m : ℕ) (fixed : Bool) :=
  let a := m + if fixed then 1 else 0
  let δ := (a:ℤ)*(k-1:ℤ)-2*k
  (k^m,k^(a-2),(k:ℤ)^(a-2)*δ)

theorem families :
    2^((8:ℕ)-1) = (128:ℕ) ∧
    symmetric 2 4 false = (16,4,0) ∧ symmetric 3 3 false = (27,3,0) ∧
    symmetric 5 2 true = (25,5,10) ∧
    3^(6-2)*(6*(3-1)-2*3) = (486:ℕ) ∧
    5^(5-2)*(5*(5-1)-2*5) = (1250:ℕ) := by decide +kernel

end Critical.Contacts
