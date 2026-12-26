import Critical.Dual
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.BigOperators

/-! Two independence arguments used for shifted elliptic covers. -/
namespace Critical.Characters
open Finset

/-- No faithfulness or cyclicity assumption on the family of operators.
The vectors can already incorporate the entries of the endomorphism row. -/
theorem eigen_sum {I G K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (T : G → V →ₗ[K] V) (χ : I → G → K)
    (sep : ∀ i j, i ≠ j → ∃ g, χ i g ≠ χ j g)
    (S : Finset I) (v : I → V)
    (eigen : ∀ i g, T g (v i) = χ i g • v i)
    (row : ∑ i ∈ S, v i = 0) : ∀ i ∈ S, v i = 0 := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => simp
  | @insert j S hnot ih =>
    rw [sum_insert hnot] at row
    have van (i : I) (hi : i ∈ S) : v i = 0 := by
      obtain ⟨g,hg⟩ := sep i j (fun h => hnot (h ▸ hi))
      let w : I → V := fun l => (χ l g-χ j g) • v l
      have ew (l : I) (a : G) : T a (w l) = χ l a • w l := by
        simp only [w,map_smul,eigen,smul_comm (χ l g-χ j g)]
      have zer : ∑ l ∈ S, w l = 0 := by
        have f := congrArg (T g) row
        rw [map_add,map_sum,map_zero,eigen] at f
        have b := congrArg (fun u => χ j g • u) row
        simp only [smul_add,Finset.smul_sum,smul_zero] at b
        simp_rw [eigen] at f
        simp only [w,sub_smul,sum_sub_distrib]
        exact sub_eq_zero.mpr (add_left_cancel (f.trans b.symm))
      have z := ih w ew zer i hi
      calc
        v i = (χ i g-χ j g)⁻¹ • w i := by
          simp only [w,smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr hg),one_smul]
        _ = 0 := by rw [z,smul_zero]
    rw [sum_eq_zero van,add_zero] at row
    intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact row
    · exact van i e

/-- For a nonzero row, choose the largest active translate in a
separating real direction. At its outermost branch value the sum of
local valuations is its coefficient alone. -/
theorem extreme {I J K : Type} [AddCommGroup K] [Fintype I] [Fintype J]
    [Nonempty J] (c : I → ℝ) (u : J → ℝ)
    (hc : Function.Injective c) (hu : Function.Injective u) (a : I → K)
    (eq : ∀ y : ℝ, ∑ i, ∑ j, (if c i+u j = y then a i else 0) = 0) :
    ∀ i, a i = 0 := by
  classical
  intro i
  by_contra hi
  let S := univ.filter fun l => a l ≠ 0
  obtain ⟨l,hl,maxc⟩ := exists_max_image S c ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨t,_,maxu⟩ := exists_max_image univ u univ_nonempty
  have h := eq (c l+u t)
  have off (b : I) (_ : b ∈ univ) (ne : b ≠ l) :
      (∑ j, (if c b + u j = c l + u t then a b else 0)) = 0 := by
    apply sum_eq_zero
    intro j _
    by_cases e : a b = 0
    · simp [e]
    have lt := lt_of_le_of_ne (maxc b (mem_filter.mpr ⟨mem_univ _,e⟩)) (hc.ne ne)
    exact if_neg (ne_of_lt (add_lt_add_of_lt_of_le lt (maxu j (mem_univ _))))
  rw [sum_eq_single l off (by simp),sum_eq_single t _ (by simp),if_pos rfl] at h
  · exact (mem_filter.mp hl).2 h
  · intro j _ ne
    exact if_neg (fun e => hu.ne ne (add_left_cancel e))

end Critical.Characters
