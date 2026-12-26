import Critical.General

/-! An integer arithmetic-geometric mean inequality, used to control
the shifts of the graded pieces without computing any logarithms. -/
namespace Critical.Mean
open Finset

theorem balance {a b M : ℕ} (hi : M < a) (lo : b < M) :
    a*b ≤ M*(a+b-M) := by
  have r : a*b = (a-M)*b + M*b := by rw [← add_mul,Nat.sub_add_cancel hi.le]
  rw [show a+b-M = (a-M)+b by omega, r, mul_add]
  have e := Nat.mul_le_mul_left (a-M) lo.le
  rw [mul_comm (a-M) M] at e
  exact Nat.add_le_add_right e _

theorem amgm {I : Type} (s : Finset I) (f : I → ℕ) (M : ℕ)
    (h : ∑ i ∈ s, f i ≤ s.card*M) : ∏ i ∈ s, f i ≤ M^s.card := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases small : ∀ i ∈ s, f i ≤ M
    · exact prod_le_pow_card s f M small
    push Not at small
    obtain ⟨i,hi,up⟩ := small
    have low : ∃ j ∈ s, f j < M := by
      by_contra! no
      have r := sum_lt_sum no ⟨i,hi,up⟩
      simp only [sum_const,smul_eq_mul] at r
      exact (not_lt_of_ge h) r
    obtain ⟨j,hj,down⟩ := low
    have ji : j ≠ i := fun e => by subst j; omega
    have hj' := mem_erase.mpr ⟨ji,hj⟩
    let t := s.erase i
    let u := t.erase j
    let g : I → ℕ := fun x => if x = j then f i+f j-M else f x
    have eqs : ∑ x ∈ u, g x = ∑ x ∈ u, f x := by
      apply sum_congr rfl
      intro x hx
      exact if_neg (mem_erase.mp hx).1
    have eqp : ∏ x ∈ u, g x = ∏ x ∈ u, f x := by
      apply prod_congr rfl
      intro x hx
      exact if_neg (mem_erase.mp hx).1
    have sz : s.card = t.card+1 := (card_erase_add_one hi).symm
    have sh : ∑ x ∈ t, g x ≤ t.card*M := by
      have es : ∑ x ∈ s, f x = (∑ x ∈ u, f x)+f j+f i := by
        rw [← sum_erase_add _ _ hi,← sum_erase_add _ _ hj']
      rw [es,sz,add_mul,one_mul] at h
      rw [← sum_erase_add _ _ hj',eqs]
      have gj : g j = f i+f j-M := if_pos rfl
      rw [gj]
      omega
    have recurse := ih t (erase_ssubset hi) g sh
    have ep : ∏ x ∈ s, f x = (∏ x ∈ u, f x) * f j * f i := by
      rw [← prod_erase_mul _ _ hi,← prod_erase_mul _ _ hj']
    have gp : ∏ x ∈ t, g x = (∏ x ∈ u, f x) * (f i+f j-M) := by
      rw [← prod_erase_mul _ _ hj',eqp]
      exact congrArg _ (show g j = f i+f j-M from if_pos rfl)
    rw [gp] at recurse
    rw [ep,sz,pow_succ]
    calc
      _ = (∏ x ∈ u, f x) * (f i*f j) := by ring
      _ ≤ (∏ x ∈ u, f x) * (M*(f i+f j-M)) :=
        Nat.mul_le_mul_left _ (balance up down)
      _ = (∏ x ∈ u, f x)*(f i+f j-M)*M := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ recurse

/-- A horizontal layer involving l of k successive quotients costs
l(l-1) units of doubled first moment. -/
theorem layer {k l e : ℕ} (f : ℕ → ℕ) (low : 1 ≤ l) (high : l ≤ k)
    (total : (∑ i ∈ range l, f i) ≤ e) :
    k^(l*(l-1)) * (∏ i ∈ range l, f i)^(k-1) ≤ e^(l*(k-1)) := by
  have a : (∑ i ∈ range l, l * f i) ≤ (range l).card*e := by
    rw [← Finset.mul_sum,card_range]
    exact Nat.mul_le_mul_left _ total
  have g := amgm (range l) (fun i => l * f i) e a
  rw [prod_mul_distrib,prod_const,card_range] at g
  have b := Nat.pow_le_pow_left (Interpolation.all_branches k l low high) l
  rw [← pow_mul,← pow_mul, Nat.mul_comm (l-1) l,Nat.mul_comm (k-1) l] at b
  calc
    _ ≤ l^(l*(k-1)) * (∏ i ∈ range l, f i)^(k-1) := Nat.mul_le_mul_right _ b
    _ = (l^l*(∏ i ∈ range l, f i))^(k-1) := by rw [mul_pow,← pow_mul]
    _ ≤ (e^l)^(k-1) := Nat.pow_le_pow_left g _
    _ = _ := by rw [pow_mul]

end Critical.Mean
