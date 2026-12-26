import Critical.Dual
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.IntervalCases

/-! A short integer relation forced by a mirror subdivision. -/
namespace Critical.Reflection
open Finset Dual

def M : ℕ := 2000000000000

theorem boxes {n r : ℕ} (hn : 4 ≤ n) (hu : n ≤ 6) (hr : r < n) :
    (n*42*M+1)^r < (M+1)^n := by
  interval_cases n <;> interval_cases r <;> decide +kernel

theorem collision {n r : ℕ} (hn : 4 ≤ n) (hu : n ≤ 6) (hr : r < n)
    (A : Fin n → Fin r → ℕ) (cap : ∀ i j, A i j ≤ 42) :
    ∃ x y : Fin n → Fin (M+1), x ≠ y ∧
    ∀ j, (∑ i, A i j * (x i).val) = ∑ i, A i j * (y i).val := by
  let f : (Fin n → Fin (M+1)) → (Fin r → Fin (n*42*M+1)) := fun z j =>
    ⟨∑ i, A i j * (z i).val, by
      apply Nat.lt_succ_of_le
      calc
        _ ≤ ∑ _i : Fin n, 42*M := by
          exact sum_le_sum (fun i _ => Nat.mul_le_mul (cap i j) (Nat.le_of_lt_succ (z i).isLt))
        _ = _ := by simp [mul_assoc]⟩
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa only [Fintype.card_fun, Fintype.card_fin] using boxes hn hu hr)
  exact ⟨x,y,h,fun j => congrArg Fin.val (congrFun e j)⟩

theorem noTiles {n r : ℕ} (hn : 4 ≤ n) (hu : n ≤ 6) (hr : r < n)
    {s : Fin n → ℝ} (free : Free s 12000000000000)
    (u : Fin r → ℝ) (A : Fin n → Fin r → ℕ) (cap : ∀ i j, A i j ≤ 42)
    (decompose : ∀ i, s i = ∑ j, (A i j : ℝ) * u j) : False := by
  obtain ⟨x,y,hne,h⟩ := collision hn hu hr A cap
  let z : Fin n → ℤ := fun i => ((x i).val : ℤ) - ((y i).val : ℤ)
  have hz : mass z ≤ 12000000000000 := by
    calc
      _ ≤ ∑ _i : Fin n, (M : ℤ) := by
        apply sum_le_sum
        intro i _
        apply abs_le.mpr
        have hx := (x i).isLt
        have hy := (y i).isLt
        dsimp [z]
        omega
      _ = (n:ℤ)*M := by simp
      _ ≤ _ := by unfold M; omega
  have cz (j : Fin r) : (∑ i, (A i j : ℝ) * (z i : ℝ)) = 0 := by
    have e : (∑ i, (A i j : ℝ) * ((x i).val : ℝ)) =
        ∑ i, (A i j : ℝ) * ((y i).val : ℝ) := by exact_mod_cast h j
    simp only [z, Int.cast_sub, Int.cast_natCast, mul_sub, sum_sub_distrib, e, sub_self]
  have eq : (∑ i, s i * (z i : ℝ)) = 0 := by
    simp_rw [decompose, sum_mul]
    rw [sum_comm]
    refine sum_eq_zero ?_
    intro j _
    calc
      _ = (∑ i, (A i j : ℝ) * (z i : ℝ)) * u j := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i _
        ring
      _ = 0 := by rw [cz,zero_mul]
  apply hne
  funext i
  apply Fin.ext
  have e := free z hz eq i
  dsimp [z] at e
  omega

/-- For the elementary gap of hyperbolic triangles, the maximal sum of
three reciprocals strictly below one is 41/42. -/
theorem triangle (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hyp : b*c+a*c+a*b < a*b*c) :
    42*(b*c+a*c+a*b) ≤ 41*(a*b*c) := by
  have scale (p q r : ℕ) (hp : p ≤ a) (hq : q ≤ b) (hr : r ≤ c)
      (test : 42*(q*r+p*r+p*q) ≤ 41*(p*q*r)) (pos : 0 < p*q*r) :
      42*(b*c+a*c+a*b) ≤ 41*(a*b*c) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ ≤ 42*(q*r+p*r+p*q)*(a*b*c) := by
        have i := Nat.mul_le_mul_right (42*q*r*b*c) hp
        have j := Nat.mul_le_mul_right (42*p*r*a*c) hq
        have l := Nat.mul_le_mul_right (42*p*q*a*b) hr
        linarith
      _ ≤ _ := by
        apply (Nat.mul_le_mul_right (a*b*c) test).trans
        exact le_of_eq (by ring)
  by_cases h4 : 4 ≤ a
  · exact scale 4 4 4 h4 (by omega) (by omega) (by decide) (by decide)
  by_cases h3 : a = 3
  · have hc : 4 ≤ c := by
      by_contra hi
      have : b = 3 := by omega
      have : c = 3 := by omega
      subst_vars
      omega
    exact scale 3 3 4 (by omega) (by omega) hc (by decide) (by decide)
  have ea : a = 2 := by omega
  subst a
  by_cases h5 : 5 ≤ b
  · exact scale 2 5 5 le_rfl h5 (by omega) (by decide) (by decide)
  interval_cases b
  · omega
  · exact scale 2 3 7 le_rfl le_rfl (by omega) (by decide) (by decide)
  · exact scale 2 4 5 le_rfl le_rfl (by omega) (by decide) (by decide)

theorem pentagon (angles : ℝ) (h : angles ≤ 5/2) (k : ℕ) (hk : 2 ≤ k)
    (area : (k:ℝ)*(3-angles) = 1) : k = 2 ∧ angles = 5/2 := by
  have v : (2:ℝ) ≤ k := by exact_mod_cast hk
  have e : (k:ℝ) = 2 := by nlinarith
  exact ⟨by exact_mod_cast e, by rw [e] at area; linarith⟩

/-- A quadrilateral containing a corner of order divisible by ten cannot
have area pi divided by an integer at least two. In the all-right-other
case its normalized area lies strictly between 1/3 and 1/2. -/
theorem tenth (area : ℝ) (k : ℕ) (hk : 2 ≤ k) (ha : (k:ℝ)*area = 1)
    (angle : (2/5 ≤ area ∧ area < 1/2) ∨ 17/30 ≤ area) : False := by
  have v : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases angle with h|h
  · by_cases u : k = 2
    · subst k
      norm_num at ha
      linarith
    · have w : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      nlinarith
  · nlinarith

end Critical.Reflection
