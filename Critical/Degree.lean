import Critical.Jets

/-! Sum the local length estimates without rounding any summand. The
index set J records only positive normal slots; zero is always present. -/
namespace Critical.Jets

def slot (m : ℕ) (J : List ℕ) : ℕ :=
  (m+1)*(J.map (fun j => m+1-j)).prod

/-- L is a sum of isolated local lengths on the common component group.
Powers is the product of the p^j, and T is the normal threshold. -/
structure LocalLengths (P : Profile) (J : List ℕ) (number : ℕ) where
  L : ℕ
  T : ℕ
  powers : ℕ
  t : ℕ
  ht : 0 < T
  scale : t = T*P.N.getD J.length 0
  normal : number*T^(J.length+1) ≤
    (J.length+1).factorial*powers*slot P.m J*L
  bezout : 20*powers*J.prod*L ≤
    (J.length+1)*(37*P.D*(P.k+3))*t^(J.length+1)

theorem local_term {P : Profile} {J : List ℕ} {n : ℕ}
    (h : LocalLengths P J n) (div : P.m.factorial % J.prod = 0) :
    20*P.m.factorial*n ≤ term P J := by
  have b : h.powers*(20*J.prod)*h.L ≤
      (J.length+1)*(37*P.D*(P.k+3))*h.t^(J.length+1) := by
    rw [show h.powers*(20*J.prod) = 20*h.powers*J.prod by ring]
    exact h.bezout
  have k := cluster h.ht h.scale h.normal b
  have f := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero div)
  calc
    _ = (P.m.factorial/J.prod)*(20*J.prod*n) := by
      conv => lhs; rw [← f]
      ring
    _ ≤ _ := (Nat.mul_le_mul_left (P.m.factorial/J.prod) k).trans (by
      unfold term numerator slot
      exact le_of_eq (by ring))

theorem sum_terms (P : Profile) (N : List ℕ → ℕ)
    (S : List (List ℕ)) (h : ∀ J ∈ S, 20*P.m.factorial*N J ≤ term P J) :
    20*P.m.factorial*(S.map N).sum ≤ (S.map (term P)).sum := by
  induction S with
  | nil => simp
  | cons j s ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h j (by simp)) (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

structure Collection (P : Profile) (degree : ℕ) where
  N : List ℕ → ℕ
  cover : degree ≤ ((subsets P.m).map N).sum+(P.k+3)*P.D
  lengths : ∀ J ∈ subsets P.m, LocalLengths P J (N J)

theorem budget {P : Profile} (ok : checked P) {d : ℕ} (C : Collection P d) :
    d ≤ total P ∧ total P < 10^P.exp := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bound,_,_,dv,e⟩ := ok
  have h := sum_terms P C.N (subsets P.m)
    (fun J hj => local_term (C.lengths J hj) (dv J hj))
  refine ⟨?_,bound⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 20*P.m.factorial by
    exact Nat.mul_pos (by decide) (Nat.factorial_pos _))
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ C.cover
    _ ≤ totalNum P := by
      rw [Nat.mul_add]
      unfold totalNum
      exact Nat.add_le_add h (le_of_eq (by ring))
    _ = _ := e.trans (Nat.mul_comm _ _)

theorem curve_slope {P : Profile} (ok : checked P) (d g : ℕ) (hg : 2 ≤ g)
    (C : 10*P.M*g < d → Nonempty (Collection P d)) :
    2*d ≤ 10^P.exp*g :=
  slope ok d g hg (fun e => (budget ok (Classical.choice (C e))).1)

/-- Clearing the two independent pole bounds in degree nu and slot i. -/
theorem scaling {m i ν : ℕ} (hm : 1 ≤ m) (hν : 1 ≤ ν) (hi : i ≤ m) :
    2*ν-1+(m-i) ≤ (m+1)*ν-i := by
  have := Nat.mul_le_mul_left (m-1) hν
  have u : (m-1)*ν+ν = m*ν := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]
  rw [Nat.add_mul,one_mul]
  rw [Nat.mul_one] at this
  omega

end Critical.Jets
