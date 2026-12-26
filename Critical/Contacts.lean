import Critical.Dual
import Mathlib.Tactic.LinearCombination

/-! Ordering the two roots. The integers t, j, b, v denote contact
order, diagonal order, branch excess and the indicator of a visit. -/
namespace Critical.Contacts
open Finset

theorem critical {n k : ℕ} (hk : 2 ≤ k) (h : n*(k-1) = 4*k) :
    (n = 8 ∧ k = 2) ∨ (n = 6 ∧ k = 3) ∨ (n = 5 ∧ k = 5) := by
  have e : n*(k-1) = 4*(k-1)+4 := by omega
  have p : 4 < n := by
    by_contra hp
    have := Nat.mul_le_mul_right (k-1) (show n ≤ 4 by omega)
    omega
  have q := Nat.mul_le_mul_right (k-1) p
  have : k ≤ 5 := by omega
  have h2 : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases h2 with h2|h2|h2|h2 <;> subst k <;> norm_num at h <;> omega

structure Place (k : ℤ) where
  t : ℤ
  j : ℤ
  b : ℤ
  v : ℤ
  nonneg : 0 ≤ t ∧ 0 ≤ j
  branch : b = 0 ∨ b = 1
  mark : (t = 0 ∧ v = 0) ∨ (1 ≤ t ∧ v = 1)
  diagonal : b ≤ j
  separated : j = 0 → 0 < t → k ≤ t
  collision : b = 1 → 0 < t → k ≤ t ∧ t ≤ j

variable {k : ℤ}

def excess (p : Place k) := p.t + k*p.j - k*(p.b+p.v)

theorem local_bound (hk : 2 ≤ k) (p : Place k) :
    0 ≤ excess p ∧ (excess p = 0 →
       (p.v = 1 → p.j = 0 ∧ p.t = k) ∧ p.j = p.b) := by
  obtain ⟨ht,hj⟩ := p.nonneg
  have he := p.diagonal
  have sep := p.separated
  have co := p.collision
  unfold excess
  rcases p.branch with hb|hb <;> rcases p.mark with ⟨h,hv⟩|⟨h,hv⟩
  · rw [hb,hv,h]
    constructor
    · nlinarith
    · intro u
      exact ⟨by omega, by nlinarith⟩
  · by_cases z : p.j = 0
    · have := sep z h
      rw [z,hb,hv]
      constructor
      · linarith
      · intro u
        exact ⟨fun _ => ⟨rfl, by linarith⟩,rfl⟩
    · have h1 : 1 ≤ p.j := by omega
      have u : 0 < p.t+k*p.j-k*(p.b+p.v) := by rw [hb,hv]; nlinarith
      exact ⟨u.le,fun e => False.elim (u.ne' e)⟩
  · rw [hb,hv,h]
    have : 1 ≤ p.j := by omega
    constructor
    · nlinarith
    · intro u
      exact ⟨by omega, by nlinarith⟩
  · obtain ⟨u,v⟩ := co hb h
    have h2 : 2 ≤ p.j := by omega
    have w : 0 < p.t+k*p.j-k*(p.b+p.v) := by rw [hb,hv]; nlinarith
    exact ⟨w.le,fun e => False.elim (w.ne' e)⟩

theorem split_bound (hk : 2 ≤ k) (p : Place k) : k*p.v ≤ p.t+(k-1)*p.j := by
  have h := p.nonneg.2
  rcases p.mark with ⟨ht,hv⟩|⟨ht,hv⟩
  · rw [ht,hv]
    nlinarith
  · rw [hv]
    by_cases z : p.j = 0
    · have := p.separated z ht
      rw [z]
      linarith
    · have : 1 ≤ p.j := by omega
      nlinarith

variable {I : Type} [Fintype I] {n H B g : ℤ}

theorem split_impossible (hk : 2 ≤ k) (hH : 0 < H) (hB : B ≤ H)
    (shape : 4*k ≤ n*(k-1)) (p : I → Place k)
    (visits : (∑ i, (p i).t) = n*H) (diagonal : (∑ i, (p i).j) = H+B)
    (rh : n*H - ∑ i, (p i).v ≤ 2*g-2+2*H) (low : g ≤ 1) : False := by
  have w := sum_le_sum (s := univ) (fun i _ => split_bound hk (p i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, visits,diagonal] at w
  have u := mul_le_mul_of_nonneg_left rh (show 0 ≤ k by omega)
  have v := mul_le_mul_of_nonneg_right shape hH.le
  have d := mul_le_mul_of_nonneg_left hB (show 0 ≤ k-1 by omega)
  have h := mul_le_mul_of_nonneg_left low (show 0 ≤ k by omega)
  linarith

/-- The remainder R counts ramification away from marked fibres on the
ordered double cover. Its nonnegativity is the Riemann--Hurwitz input. -/
structure Double (n k g H : ℤ) (I : Type) [Fintype I] where
  p : I → Place k
  R : ℤ
  away : 0 ≤ R
  visits : (∑ i, (p i).t) = n*H
  diagonal : (∑ i, (p i).j) = 2*H
  rh : 2*(2*g-2)+(∑ i, (p i).b)+2*H = n*H-(∑ i, (p i).v)+R

theorem budget (D : Double n k g H I) :
    2*k*(2*g-2) = (n*(k-1)-4*k)*H + k*D.R + ∑ i, excess (D.p i) := by
  unfold excess
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_add_distrib,D.visits,D.diagonal]
  linear_combination k * D.rh

theorem rigidity (hk : 2 ≤ k) (hH : 0 < H)
    (shape : 4*k ≤ n*(k-1)) (D : Double n k g H I) (low : g ≤ 1) :
    n*(k-1) = 4*k ∧ g = 1 ∧ D.R = 0 ∧
    ∀ i, ((D.p i).v = 1 → (D.p i).j = 0 ∧ (D.p i).t = k) ∧
      (D.p i).j = (D.p i).b := by
  have ma : 0 < k := by omega
  have hj := fun i (_ : i ∈ @univ I _) => (local_bound hk (D.p i)).1
  have hsum := sum_nonneg hj
  have a := mul_nonneg (sub_nonneg.mpr shape) hH.le
  have b := mul_nonneg ma.le D.away
  have c := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*k by omega)
    (show 2*g-2 ≤ 0 by omega)
  have e := budget D
  have en : n*(k-1) = 4*k := by
    have u : (n*(k-1)-4*k)*H = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right hH.ne')
  have eg : g = 1 := by
    have u : (2*k)*(2*g-2) = 0 := by linarith
    have := (mul_eq_zero.mp u).resolve_left (show 2*k ≠ 0 by omega)
    omega
  have er : D.R = 0 := by
    have u : k*D.R = 0 := by linarith
    exact (mul_eq_zero.mp u).resolve_left ma.ne'
  have es : (∑ i, excess (D.p i)) = 0 := by linarith
  exact ⟨en,eg,er,fun i => (local_bound hk (D.p i)).2
    ((sum_eq_zero_iff_of_nonneg hj).mp es i (mem_univ i))⟩

end Critical.Contacts
