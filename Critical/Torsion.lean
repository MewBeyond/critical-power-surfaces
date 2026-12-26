import Critical.Surface

/-! Local arithmetic and the last degree-two map in the comparison of
the square and cubic torsion fields. All finite tests reduce in the kernel. -/
namespace Critical.Torsion

def rationalDegree (n : ℕ) : Prop :=
  n ≤ 19 ∨ n = 21 ∨ n = 25 ∨ n = 27 ∨ n = 37 ∨ n = 43 ∨ n = 67 ∨ n = 163

/-- Apply the degree list after adjoining a cyclic group of order four. -/
theorem no_fourfold {p : ℕ} (hp : 5 ≤ p) : ¬ rationalDegree (4*p) := by
  unfold rationalDegree
  omega

theorem no_roots :
    (∀ r : Fin 3, (r.val^2+4*r.val+11) % 3 ≠ 0) ∧
    (∀ r : Fin 2, (r.val^2+r.val+7) % 2 ≠ 0) ∧
    (∀ r : Fin 5, (r.val^2+r.val+7) % 5 ≠ 0) ∧
    (∀ r : Fin 5, (r.val^2+5*r.val-4*r.val+19) % 5 = 0 ↔ r.val = 2) := by
  decide +kernel

theorem counts :
    Nat.gcd 12 16 = 4 ∧
    ((19:ℤ)^2+1)^2-(4^2-2*19)^2 = 130560 ∧
    (130560:ℕ) % 25 ≠ 0 ∧ (2:ℕ)^4 % 5 = 1 := by
  decide +kernel

/-- Coefficients in the basis 1,T modulo T²+T+7, reduced modulo p. -/
def residue (p : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let r := residue p n
    ((-7*r.2) % p, (r.1-r.2) % p)

theorem residue_test : residue 2 1 ≠ (1,0) ∧ residue 5 8 ≠ (1,0) := by
  decide +kernel

/-- Squaring interchanges the two nontrivial cube roots of one mod 9. -/
theorem residue_nine (a : ℕ) :
    (-5:ℤ)^(2^a) % 9 = 4 ∨ (-5:ℤ)^(2^a) % 9 = 7 := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    rw [pow_succ (2:ℕ) a, pow_mul, sq, Int.mul_emod]
    rcases ih with h|h <;> rw [h] <;> decide +kernel

theorem no_order_nine (a : ℕ) : (-5:ℤ)^(2^a) % 9 ≠ 1 := by
  rcases residue_nine a with h|h <;> omega

section
variable {K : Type} [Field K]

theorem tangent (u v : K) :
    2*u^3-3*v^3+(3*v-2*u)^3 = -6*(u-v)^2*(u-4*v) := by ring

theorem cycle {a b c : K} (ha : 2*a^3 = -3*c) (hb : -3*b^3 = c) :
    2*a^3 = 9*b^3 := by
  linear_combination ha + 3*hb

theorem pencil (t z : K) :
    (z*(t^2-1)-t)^2 - (3*t^2-2)*(6*t^2-5) =
    (t^2-1)*((z^2-18)*t^2-2*z*t+10-z^2) := by ring

theorem discriminant (z : K) :
    (-2*z)^2 - 4*(z^2-18)*(10-z^2) = 4*(z^2-12)*(z^2-15) := by ring

/-- A repeated root of the pencil would force a square root of 12 or 15. -/
theorem unbranched {z t : K} (four : (4:K) ≠ 0)
    (a : z^2 ≠ 12) (b : z^2 ≠ 15)
    (e : (z^2-18)*t^2-2*z*t+10-z^2 = 0) :
    2*(z^2-18)*t-2*z ≠ 0 := by
  intro d
  have f : (-2*z)^2 - 4*(z^2-18)*(10-z^2) = 0 := by
    linear_combination (2*(z^2-18)*t-2*z)*d - 4*(z^2-18)*e
  rw [discriminant] at f
  exact mul_ne_zero (mul_ne_zero four (sub_ne_zero.mpr a)) (sub_ne_zero.mpr b) f

def upper (a : K) (v : K × K) := (v.1 + a*v.2,v.2)
def lower (b : K) (v : K × K) := (v.1,v.2 + b*v.1)

/-- In a basis of their distinct fixed lines these transvections
cannot commute, even on the first basis vector. -/
theorem noncommuting {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    upper a (lower b (1,0)) ≠ lower b (upper a (1,0)) := by
  intro eq
  have e := congrArg Prod.fst eq
  simp [upper,lower] at e
  exact e.elim ha hb

end

/-- A stable subset in the irreducibility dichotomy cannot be the whole
space when the two transvections act through an abelian quotient on it. -/
theorem no_odd {K : Type} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (S : Set (K × K)) (stable : (∀ x ∈ S, x = 0) ∨ S = Set.univ)
    (abelian : ∀ x ∈ S, upper a (lower b x) = lower b (upper a x)) :
    ∀ x ∈ S, x = 0 := by
  rcases stable with h|rfl
  · exact h
  · exact (noncommuting ha hb (abelian (1,0) (Set.mem_univ _))).elim

end Critical.Torsion
