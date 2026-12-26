import Critical.Interpolation

/-! Arithmetic of the logarithmic bound for arbitrary exponents. -/
namespace Critical.Interpolation

theorem increment (k n : ℕ) (h : n ≤ k) :
    (k+1)^n ≤ (n+1)*k^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      _ ≤ ((n+1)*k^n)*(k+1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = ((n+1)*(k+1))*k^n := by ring
      _ ≤ ((n+1+1)*k)*k^n := Nat.mul_le_mul_right _ (by linarith)
      _ = _ := by ring

/-- Elementary replacement for concavity of the logarithm. -/
theorem all_branches (k l : ℕ) (hl : 1 ≤ l) (h : l ≤ k) :
    k^(l-1) ≤ l^(k-1) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have z := increment n (l-1) (by omega)
    rw [Nat.sub_add_cancel hl] at z
    calc
      _ ≤ l*n^(l-1) := z
      _ ≤ l*l^(n-1) := Nat.mul_le_mul_left _ ih
      _ = l^(n-1+1) := by rw [pow_succ,Nat.mul_comm]
      _ = _ := by rw [show n-1+1 = n+1-1 by omega]

theorem mass_for_all {k h d r t N : ℕ} (hk : 2 ≤ k)
    (hd : d < k^h) (small : N ≤ d) (idx : t+1 = (k-1)*h+r)
    (cuts : Cuts k (t+1-r) N) : False := by
  have g := growth (by omega : 0 < k) (all_branches k) cuts
  have e : t+1-r = h*(k-1) := by rw [idx,Nat.add_sub_cancel,Nat.mul_comm]
  rw [e, pow_mul] at g
  exact (not_lt_of_ge g)
    (Nat.pow_lt_pow_left (lt_of_le_of_lt small hd) (show k-1 ≠ 0 by omega))

def pairSize (p : ℕ) := (p-1)/2
def singleSize (p : ℕ) := (p+6)/8
def packed (p h : ℕ) := pairSize p*(h/2)+singleSize p*(h%2)

theorem pair_capacity (b : ℕ) (hb : 3 ≤ b) :
    120*(2*b+1)^2 ≤ (b+1)*(b+2)*(b+3)*(b+4)*(b+5) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  have idn : (3+j+1)*(3+j+2)*(3+j+3)*(3+j+4)*(3+j+5) =
      120*(2*(3+j)+1)^2+(j^5+30*j^4+355*j^3+1590*j^2+2584*j+840) := by ring
  rw [idn]
  exact Nat.le_add_right _ _

theorem single_capacity (a : ℕ) (ha : 2 ≤ a) :
    2*(8*a+1) ≤ 2+12*a+15*a*(a-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [show 2+j-1=1+j by omega]
  have idn : 2+12*(2+j)+15*(2+j)*(1+j) =
      2*(8*(2+j)+1)+(15*j^2+41*j+22) := by ring
  rw [idn]
  exact Nat.le_add_right _ _

theorem capacity {p : ℕ} (hp : 7 ≤ p) (odd : p%2 = 1) (nine : p ≠ 9) :
    let b := pairSize p
    let a := singleSize p
    b < p ∧ a < p ∧
    120*p^2 ≤ (b+1)*(b+2)*(b+3)*(b+4)*(b+5) ∧
    (p = 7 ∨ 2*p ≤ 2+12*a+15*a*(a-1)) := by
  dsimp only
  have c := pair_capacity (pairSize p) (by unfold pairSize; omega)
  rw [show 2*pairSize p + 1 = p by unfold pairSize; omega] at c
  refine ⟨by unfold pairSize; omega,by unfold singleSize; omega,c,?_⟩
  by_cases eq : p = 7
  · exact Or.inl eq
  · right
    have a := single_capacity (singleSize p) (by unfold singleSize; omega)
    exact le_trans (by unfold singleSize; omega) a

theorem packed_bound {p h : ℕ} (hp : 7 ≤ p) (odd : p%2 = 1) (hh : 1 ≤ h) :
    let r := packed p h
    let n := 2*h+4+(h+1)/2
    let t := (p-1)*h+r-1
    let D := (p-1)*n+r+t+1-3*p
    (p-1)*n + 4 ≥ 4*p + 2*t ∧
    4*D+4*p < (p-1)*(16*h+9) := by
  dsimp only
  have e : 2*pairSize p = p-1 := by unfold pairSize; omega
  have g := congrArg (fun j => j*(h/2)) e
  dsimp only at g
  have cap : 8*singleSize p ≤ p+6 := by unfold singleSize; omega
  have pos : 1 ≤ (p-1)*h := Nat.mul_pos (by omega) hh
  have top : 3*p ≤ (p-1)*(2*h+4+(h+1)/2)+packed p h+((p-1)*h+packed p h-1)+1 := by
    have l := Nat.mul_le_mul_left (p-1) (show 4 ≤ 2*h+4+(h+1)/2 by omega)
    omega
  have p1 := Nat.sub_add_cancel (show 1 ≤ p by omega)
  have ph : (p-1)*h = (p-1)*(2*(h/2)+h%2) := congrArg ((p-1)*·) (by omega)
  have step : (h+1)/2 = h/2+h%2 := by omega
  have c1 : (p-1)*h+packed p h-1+1 = (p-1)*h+packed p h := by omega
  have c2 := Nat.sub_add_cancel top
  rcases (show h%2 = 0 ∨ h%2 = 1 by omega) with rem|rem <;>
    unfold packed at * <;> simp only [step,rem] at c1 c2 ph ⊢ <;> constructor <;> linarith

theorem signed_linear (h : ℕ) (hh : 1 ≤ h) :
    4*h+3 ≤ 16*h+9 ∧ 4*h+3-4 = 2*(2*h-1)+1 ∧
    (h+2)+h+1 = 2*h-1+4 := by omega

end Critical.Interpolation
