import Critical.Mean

/-! A first-moment estimate for graded filtrations with nonincreasing
quotient lengths. Transposing the diagram reduces the estimate to AM-GM. -/
namespace Critical.Mean
open Finset

def width (k : ℕ) (f : ℕ → ℕ) (u : ℕ) :=
  ((range k).filter fun i => u < f i).card

def Decreasing (k : ℕ) (f : ℕ → ℕ) :=
  ∀ i j : ℕ, i ≤ j → j < k → f j ≤ f i

variable {k : ℕ} {f : ℕ → ℕ}

theorem initial (dec : Decreasing k f) (u : ℕ) :
    ((range k).filter fun i => u < f i) = range (width k f u) := by
  apply eq_of_subset_of_card_le _ (by rw [card_range]; exact le_rfl)
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  have lt := mem_range.mp a
  have sub : range (j+1) ⊆ ((range k).filter fun i => u < f i) := by
    intro i hi
    have h := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), lt_of_lt_of_le b (dec i j (by omega) lt)⟩
  have c := card_le_card sub
  rw [card_range] at c
  exact mem_range.mpr c

theorem width_le (k : ℕ) (f : ℕ → ℕ) (u : ℕ) : width k f u ≤ k :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem vertical {e : ℕ} (total : ∑ i ∈ range k, f i = e)
    {i : ℕ} (hi : i ∈ range k) :
    ((range e).filter fun u => u < f i) = range (f i) := by
  have le : f i ≤ e := total ▸ single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi
  ext u
  simp only [mem_filter,mem_range]
  omega

theorem transpose_mul {e : ℕ} (dec : Decreasing k f)
    (total : ∑ i ∈ range k, f i = e) (g : ℕ → ℕ) :
    (∏ u ∈ range e, ∏ i ∈ range (width k f u), g i) =
    ∏ i ∈ range k, (g i)^(f i) := by
  simp_rw [← initial dec,prod_filter]
  rw [prod_comm]
  apply prod_congr rfl
  intro i hi
  rw [← prod_filter,vertical total hi,prod_const,card_range]

theorem transpose_sum {e : ℕ} (dec : Decreasing k f)
    (total : ∑ i ∈ range k, f i = e) (g : ℕ → ℕ) :
    (∑ u ∈ range e, ∑ i ∈ range (width k f u), g i) =
    ∑ i ∈ range k, f i * g i := by
  simp_rw [← initial dec,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,vertical total hi,sum_const,card_range,smul_eq_mul]

theorem triangle (l : ℕ) : ∑ i ∈ range l, 2*i = l*(l-1) := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    cases n with
    | zero => decide
    | succ n => simp only [Nat.add_sub_cancel]; ring

theorem payment {e : ℕ} (dec : Decreasing k f)
    (total : ∑ i ∈ range k, f i = e) :
    k^(∑ i ∈ range k, f i*(2*i)) * (∏ i ∈ range k, f i^(f i))^(k-1)
      ≤ e^(e*(k-1)) := by
  have rows (u : ℕ) :
      k^(width k f u*(width k f u-1)) * (∏ i ∈ range (width k f u), f i)^(k-1)
          ≤ e^(width k f u*(k-1)) := by
    by_cases h : width k f u = 0
    · simp [h]
    apply layer f (Nat.pos_of_ne_zero h) (width_le k f u)
    exact (sum_le_sum_of_subset (range_mono (width_le k f u))).trans_eq total
  have area : (∑ u ∈ range e, width k f u) = e := by
    simpa [total] using transpose_sum dec total (fun _ => 1)
  have shift : (∑ u ∈ range e, width k f u*(width k f u-1)) =
      ∑ i ∈ range k, f i*(2*i) := by
    simpa only [triangle] using transpose_sum dec total (fun i => 2*i)
  have p := prod_le_prod' (s := range e) (fun u _ => rows u)
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,shift,Finset.prod_pow,
    transpose_mul dec total,prod_pow_eq_pow_sum,← sum_mul,area] at p
  exact p

/-- Finite first-moment tree. The last parameter is the doubled
degree sum in a graded quotient of length e. A leaf models a quotient
in z alone. A node records the shift by i in its ith child. -/
inductive Diagram (k r : ℕ) : ℕ → ℕ → Prop where
  | leaf {e m : ℕ} (bound : m ≤ (r-1)*e) : Diagram k r e m
  | node {e : ℕ} (f b : ℕ → ℕ) (dec : Decreasing k f)
      (total : ∑ i ∈ range k, f i = e)
      (sub : ∀ i ∈ range k, Diagram k r (f i) (b i)) :
      Diagram k r e ((∑ i ∈ range k, f i*(2*i)) + ∑ i ∈ range k, b i)

theorem moment {r e m : ℕ} (hk : 2 ≤ k) (diag : Diagram k r e m) :
    k^m ≤ k^((r-1)*e) * (e^e)^(k-1) := by
  induction diag with
  | @leaf e m small =>
    have pos : 1 ≤ e^e := by
      cases e with
      | zero => simp
      | succ n => exact Nat.one_le_pow _ _ (by omega)
    exact (Nat.pow_le_pow_right (by omega) small).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ pos))
  | @node e f b dec total _ ih =>
    have h := prod_le_prod' (s := range k) (fun i hi => ih i hi)
    rw [prod_pow_eq_pow_sum,prod_mul_distrib,prod_pow_eq_pow_sum,
        ← Finset.mul_sum,total,Finset.prod_pow] at h
    have d := payment dec total
    rw [pow_add]
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [mul_left_comm]
    rw [pow_mul] at d
    exact Nat.mul_le_mul_left _ d

theorem strict_moment {r e m h : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (pos : 0 < e) (small : e < k^h) (diag : Diagram k r e m) :
    m < ((k-1)*h+r-1)*e := by
  have a := moment hk diag
  have b : (e^e)^(k-1) < ((k^h)^e)^(k-1) :=
    Nat.pow_lt_pow_left (Nat.pow_lt_pow_left small (by omega)) (by omega)
  have c : k^m < k^(((k-1)*h+r-1)*e) := by
    refine lt_of_le_of_lt a ?_
    apply lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left b (by positivity))
    rw [← pow_mul,← pow_mul,← pow_add, Nat.add_sub_assoc hr]
    ring
  exact lt_of_not_ge fun h' => c.not_ge (Nat.pow_le_pow_right (by omega) h')

/-- Combine the first moment, the genus bound from a finite section and
the numerical slope inequality. All inequalities are written without
integer subtraction of the genus or of the section degree. -/
theorem no_base_curve {k r h e m g δ : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r)
    (pos : 0 < e) (small : e < k^h) (diag : Diagram k r e m)
    (margin : 2*((k-1)*h+r-1) ≤ δ+4)
    (genus : 2*g + 2*e ≤ m+2) (slope : δ*e+4 ≤ 4*g) : False := by
  have upper := strict_moment hk hr pos small diag
  have lower := Nat.mul_le_mul_right e margin
  rw [Nat.mul_assoc,Nat.add_mul] at lower
  omega

end Critical.Mean
