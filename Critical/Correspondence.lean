import Critical.Division
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial correspondences. Each finite set of admissible pairs has
the indicated cardinal bound, with no assumption on the ambient cardinality.
The two projections need not be injective. -/
namespace Critical.Correspondence
open Finset Polynomial

variable {K I : Type} [Field K] [DecidableEq K]

theorem three {S : Finset I} {y : I → K} (h : ∀ i ∈ S, y i ^ 3 = 1) :
    (S.image y).card ≤ 3 := by
  have hsub : (S.image y).val ⊆ nthRoots 3 (1:K) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (Finset.mem_val.mp hb)
    exact (mem_nthRoots (by decide : 0 < 3)).mpr (h i hi)
  exact (Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)).trans
    (card_nthRoots 3 1)

theorem rows (T : Finset I) (x : I → K) (p : K[X]) (nz : p ≠ 0)
    (eq : ∀ i ∈ T, p.eval (x i) = 0)
    (two : ∀ a : K, (T.filter fun i => x i = a).card ≤ 2) :
    T.card ≤ 2 * p.natDegree := by
  apply (card_le_mul_card_image (f := x) T 2 (fun a _ => two a)).trans
  apply Nat.mul_le_mul_left
  apply card_le_degree_of_subset_roots
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (Finset.mem_val.mp ha)
  exact (mem_roots nz).mpr (eq i hi)

/-- The geometric hypotheses provide nonzero horizontal specializations
p at the cubic ratios, vertical degrees at most two, the field tower and
the multiplicity of lifts. The root and fibre counts are proved here. -/
theorem bound (S : Finset I) (x y : I → K) (p : K → K[X]) (d : ℕ)
    (degree : ∀ i ∈ S, ∃ J n a : ℕ, 0 < n ∧ n ≤ 2 ∧ J = 2^a*n ∧
      (3 ∣ J ↔ ¬ (y i)^3 = 1))
    (horizontal : ∀ b ∈ S.image y, p b ≠ 0 ∧ (p b).natDegree ≤ d)
    (eq : ∀ i ∈ S, (p (y i)).eval (x i) = 0)
    (lifts : ∀ a b : K, (S.filter fun i => y i = b ∧ x i = a).card ≤ 2) :
    S.card ≤ 6*d := by
  have cube : ∀ i ∈ S, y i ^ 3 = 1 := by
    intro i hi
    obtain ⟨_,_,_,pos,small,tower,cm⟩ := degree i hi
    exact (Division.obstruction tower cm).2 pos small
  have row : ∀ b ∈ S.image y, (S.filter fun i => y i = b).card ≤ 2*d := by
    intro b hb
    obtain ⟨nz,hdeg⟩ := horizontal b hb
    refine (rows _ x (p b) nz ?_ ?_).trans (Nat.mul_le_mul_left 2 hdeg)
    · intro i hi
      obtain ⟨h,rfl⟩ := mem_filter.mp hi
      exact eq i h
    · intro a
      rw [Finset.filter_filter]
      exact lifts a b
  calc
    S.card ≤ (2*d)*(S.image y).card := card_le_mul_card_image S (2*d) row
    _ ≤ 2*d*3 := Nat.mul_le_mul_left _ (three cube)
    _ = 6*d := by ring

/-- Squares of the eight ratios, recorded as numerator and denominator. -/
def candidate (i : Fin 4) : ℕ × ℕ :=
  if i = 0 then (1,1) else if i = 1 then (5,9) else if i = 2 then (1,3) else (5,3)

/-- i encodes a square, the first Boolean its sign, j the third root
of unity and the last Boolean the lift on the square model. -/
abbrev Slot := Fin 4 × Bool × Fin 3 × Bool

def closes (s : Slot) : Bool :=
  let q := candidate s.1
  if s.2.2.1 = 0 then decide (q.1 = q.2) else decide (3*q.1 = q.2)

theorem sharp :
    Fintype.card (Fin 4 × Bool × Fin 3) = 24 ∧
    (Finset.univ.filter fun s : Slot => closes s = true).card = 12 := by
  decide +kernel

end Critical.Correspondence
