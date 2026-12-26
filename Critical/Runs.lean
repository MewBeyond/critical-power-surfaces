import Critical.Surface
import Mathlib.Data.Fintype.Pigeonhole

/-! Consecutive windows and the ordinate-progression correspondence. -/
namespace Critical.Quad
variable {K : Type} [Field K] [CharZero K]

def Nonconstant (F : Quad K) : Prop := F.A ≠ 0 ∨ F.B ≠ 0
def Proportional (F G : Quad K) : Prop :=
  ∃ r : K, r ≠ 0 ∧ F.A = r*G.A ∧ F.B = r*G.B ∧ F.C = r*G.C

/-- Distinct translates are distinct even after forgetting the scale. -/
theorem shift_injective {F : Quad K} (h : Nonconstant F) {s t : K}
    (prop : Proportional (F.shift s) (F.shift t)) : s = t := by
  obtain ⟨r,_,ha,hb,hc⟩ := prop
  simp only [shift,atVal] at ha hb hc
  by_cases a : F.A = 0
  · have b := h.resolve_left (not_not.mpr a)
    simp only [a,mul_zero,add_zero,zero_mul,zero_add] at hb hc
    have u : r = 1 := mul_right_cancel₀ b (hb.symm.trans (one_mul _).symm)
    rw [u,one_mul] at hc
    exact mul_left_cancel₀ b (add_right_cancel hc)
  · have u : r = 1 := mul_right_cancel₀ a (ha.symm.trans (one_mul _).symm)
    rw [u,one_mul] at hb
    exact mul_left_cancel₀ (by norm_num : (2:K) ≠ 0)
      (mul_right_cancel₀ a (add_left_cancel hb))

theorem window {F : Quad K} (h : Nonconstant F) (L q : ℕ) (hq : 1 ≤ q)
    {I : Type} [Fintype I] (list : Fin (L+1-q) → I)
    (hit : ∀ i j, list i = list j →
      Proportional (F.shift (i.val : K)) (F.shift (j.val : K))) :
    L ≤ q-1+Fintype.card I := by
  have hinj : Function.Injective list := by
    intro i j eq
    exact Fin.ext (Nat.cast_injective (shift_injective h (hit _ _ eq)))
  have := Fintype.card_le_of_injective list hinj
  rw [Fintype.card_fin] at this
  omega

theorem adjacent {F : Quad K} (h : Nonconstant F) (x y : K) (n : x ≠ y)
    (left : F.atVal x = F.atVal y)
    (right : F.atVal (x+1) = F.atVal (y+1)) : False := by
  have e := secant n left
  have f := secant (by exact fun u => n (add_right_cancel u)) right
  have a : F.A = 0 := by linear_combination (f-e)/2
  rw [a,zero_mul,zero_add] at e
  exact h.elim (fun ha => ha a) (fun hb => hb e)

omit [CharZero K] in
theorem reverse_disc (d s b : K) :
    (Quad.mk (d^2) (2*d*s) (s^2-b)).disc = 4*d^2*b := by
  simp only [disc]
  ring

omit [CharZero K] in
theorem reverse (d s b x t : K) (k : ℕ) (eq : (s+d*t)^2 = x^k+b) :
    (Quad.mk (d^2) (2*d*s) (s^2-b)).atVal t = x^k := by
  simp only [atVal]
  linear_combination eq

def X (F : Quad K) (u : K) := F.A*u
def Y (k : ℕ) (F : Quad K) (t : K) := F.A^((k+1)/2)*(t+F.B/(2*F.A))
def param (k : ℕ) (F : Quad K) := F.A^(k-1)*F.disc/4

theorem mordell (k : ℕ) (hk : k = 3 ∨ k = 5) (F : Quad K)
    (ha : F.A ≠ 0) (t u : K) (h : F.atVal t = u^k) :
    Y k F t ^ 2 = X F u ^ k + param k F := by
  simp only [Y,X,param,disc,mul_pow,← h,atVal]
  rcases hk with rfl|rfl <;> norm_num <;> field_simp <;> ring

def scaled (F : Quad K) (v : K) : Quad K := ⟨v*F.A,v*F.B,v*F.C⟩

theorem scaling (k : ℕ) (hk : k = 3 ∨ k = 5) (F : Quad K)
    (ha : F.A ≠ 0) (t u v : K) (hv : v ≠ 0) :
    let μ := v^((k+1)/2)
    X (F.scaled (v^k)) (v*u) = μ^2 * X F u ∧
    Y k (F.scaled (v^k)) t = μ^k * Y k F t ∧
    param k (F.scaled (v^k)) = μ^(2*k) * param k F := by
  rcases hk with rfl|rfl <;> simp only [scaled,X,Y,param,disc] <;>
    norm_num <;> constructor <;> first | ring1 | (constructor <;> field_simp)

theorem inverse (k : ℕ) (hk : k = 3 ∨ k = 5) (d s b t x : K) (hd : d ≠ 0) :
    let F := Quad.mk (d^2) (2*d*s) (s^2-b)
    X F x = d^2*x ∧ Y k F t = d^k*(s+d*t) ∧ param k F = d^(2*k)*b := by
  refine ⟨rfl,?_,?_⟩
  · rcases hk with rfl|rfl <;> norm_num [Y] <;> field_simp <;> ring
  · simp only [param,reverse_disc]
    rcases hk with rfl|rfl <;> norm_num <;> ring

end Critical.Quad
