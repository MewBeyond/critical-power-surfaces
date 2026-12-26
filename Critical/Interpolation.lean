import Critical.Dual
import Mathlib.Tactic.IntervalCases

/-! Algebra and dimension accounting in the split-relation lemma. -/
namespace Critical.Interpolation
open Finset

/-- P is the earlier partial product, L the next factor and R the
remaining product. The product omitting L detects w but the full
product kills the preceding degree. This argument allows repetitions. -/
theorem survives {A : Type} [CommRing A] (P L R w : A)
    (prev : Set A) (full : ∀ z ∈ prev, P*L*R*z = 0)
    (partial_ne : P*R*w ≠ 0) :
    ¬ ∃ a z, z ∈ prev ∧ P*a = 0 ∧ w = a+L*z := by
  rintro ⟨a,z,hz,ha,hw⟩
  apply partial_ne
  calc
    P*R*w = R*(P*a) + P*L*R*z := by rw [hw]; ring
    _ = 0 := by rw [ha,full z hz]; ring

/-- The dimension of successive quotients of a descending chain
telescopes. Here H records cumulative dimensions up to the target. -/
theorem telescope (l : ℕ) (H : ℕ → ℕ) (h : ∀ i, i < l → H (i+1) ≤ H i) :
    (∑ i ∈ range l, (H i - H (i+1))) + H l = H 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have v := ih (fun i hi => h i (by omega))
    rw [sum_range_succ, add_assoc, Nat.sub_add_cancel (h l (by omega))]
    exact v

/-- A record of successive surviving quotients, with no fixed branching
factor. The arguments are excess degree and cumulative dimension. -/
inductive Cuts (k : ℕ) : ℕ → ℕ → Prop where
  | stop {N} (positive : 1 ≤ N) : Cuts k 0 N
  | split {e N l : ℕ} (hl : 1 ≤ l) (hu : l ≤ k) (child : Fin l → ℕ)
      (sum_bound : (∑ i, child i) ≤ N)
      (below : ∀ i, Cuts k (e+1-l) (child i)) : Cuts k e N

def Exponent (k : ℕ) : Prop := k = 2 ∨ k = 3 ∨ k = 5

theorem branch {k l : ℕ} (h : Exponent k) (hl : 1 ≤ l) (hu : l ≤ k) :
    k^(l-1) ≤ l^(k-1) := by
  rcases h with rfl|rfl|rfl <;> interval_cases l <;> decide +kernel

theorem growth {k e N : ℕ} (hp : 0 < k)
    (step : ∀ l, 1 ≤ l → l ≤ k → k^(l-1) ≤ l^(k-1))
    (h : Cuts k e N) : k^e ≤ N^(k-1) := by
  induction h with
  | stop positive => simpa using Nat.one_le_pow (k-1) _ positive
  | @split e N l hl hu child bound _ ih =>
    have hne : (univ : Finset (Fin l)).Nonempty := ⟨⟨0,by omega⟩,mem_univ _⟩
    obtain ⟨i,_,hi⟩ := exists_min_image univ child hne
    have hsum : l * child i ≤ N := by
      calc
        _ = ∑ _j : Fin l, child i := by simp
        _ ≤ ∑ j, child j := sum_le_sum hi
        _ ≤ _ := bound
    calc
      k^e ≤ k^(l-1+(e+1-l)) := Nat.pow_le_pow_right hp (by omega)
      _ = k^(l-1)*k^(e+1-l) := pow_add _ _ _
      _ ≤ l^(k-1)*(child i)^(k-1) := Nat.mul_le_mul (step l hl hu) (ih i)
      _ = (l*child i)^(k-1) := (mul_pow _ _ _).symm
      _ ≤ N^(k-1) := Nat.pow_le_pow_left hsum _

theorem excess_impossible {k h d r t N : ℕ} (hk : Exponent k)
    (hd : d < k^h) (small : N ≤ d) (idx : t+1 = (k-1)*h+r)
    (cuts : Cuts k (t+1-r) N) : False := by
  have kpos : 1 < k := by rcases hk with rfl|rfl|rfl <;> decide
  have g := growth (by omega : 0 < k) (fun _ => branch hk) cuts
  have e : t+1-r = h*(k-1) := by rw [idx,Nat.add_sub_cancel,Nat.mul_comm]
  rw [e, pow_mul] at g
  exact (not_lt_of_ge g)
    (Nat.pow_lt_pow_left (lt_of_le_of_lt small hd) (show k-1 ≠ 0 by omega))

def r (k h : ℕ) :=
  if k = 2 then h/4+1 else if k = 3 then (h+1)/2 else h
def t (k h : ℕ) := (k-1)*h+r k h-1
def smallInputs (k h : ℕ) :=
  if k = 2 then 2*h+2*r k h+2 else 2*h+4+(h+1)/2
def interp (k h : ℕ) := (k-1)*smallInputs k h + r k h + t k h + 1 - 3*k
def many (h : ℕ) := 16*h+9
def few (k d : ℕ) := 5+4*d/(k-1)
def chosen (k h d : ℕ) := min (many h) (few k d)

/-- The rational square case with h=1 uses degree zero directly.
The geometric interpolation step otherwise has the necessary slopes. -/
theorem constants {k h : ℕ} (hk : Exponent k) (hh : 1 ≤ h) :
    1 ≤ r k h ∧ 1 ≤ t k h ∧
    t k h + 1 = (k-1)*h + r k h ∧
    ((k = 2 ∧ h = 1) ∨ (k-1)*smallInputs k h ≥ 4*k) ∧
    (k-1)*smallInputs k h + 4 ≥ 4*k + 2*t k h ∧
    interp k h + 3*k = (k-1)*smallInputs k h + r k h + t k h + 1 ∧
    4*interp k h + 4*k < (k-1)*many h ∧
    2*smallInputs k h ≥ 5*h+2 := by
  unfold interp many smallInputs t r
  rcases hk with rfl|rfl|rfl <;> norm_num <;> omega

theorem linear_alternative {k d : ℕ} (hk : Exponent k) (hd : 1 ≤ d) :
    4*(d-1)+4*k < (k-1)*few k d := by
  unfold few
  rcases hk with rfl|rfl|rfl <;> norm_num <;> omega

theorem induction_room {k d h : ℕ} (hk : Exponent k) (hd : k ≤ d) :
    chosen k h (d/k) + 1 ≤ chosen k (h+1) d := by
  unfold chosen many few
  rcases hk with rfl|rfl|rfl <;> norm_num <;> omega

theorem degree_escape {k d e f : ℕ} (hk : 0 < k) (he : d/k < e) (hf : e*k ≤ f) :
    d < f := lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hk).mp he) hf

/-- Numerical contradiction in the base-curve argument. -/
theorem no_curve {t e g δ : ℤ} (ht : 2*(t-2) ≤ δ) (he : 0 < e)
    (slope : δ*e ≤ 2*(2*g-2)) (hsec : 2*g-2 < (t-2)*e) : False := by
  have := mul_le_mul_of_nonneg_right ht he.le
  linarith

end Critical.Interpolation
