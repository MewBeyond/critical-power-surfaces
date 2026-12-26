import Critical.Dual
import Mathlib.Data.Nat.Choose.Basic

/-! Character orbits, the determinant of the elliptic sublattice and
the two-prime test for the genus-two constituents. -/
namespace Critical.Picard

def words (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (words k n).flatMap fun t => (List.range k).map (· :: t)

def support (a : List ℕ) := (a.filter (· != 0)).length

def representatives (n k : ℕ) :=
  (words k n).filter fun a =>
    4 ≤ support a && a.sum % k == 0 && a.find? (· != 0) == some 1

def hol (k j : ℕ) (a : List ℕ) := ((a.map (fun u => u*j % k)).sum/k)-1

def dim (n k : ℕ) :=
  (1 + (k-1)*((representatives n k).map (fun a => Nat.choose (support a-2) 2)).sum,
    ((representatives n k).map fun a =>
       ((List.range (k-1)).map fun i => Nat.choose (hol k (i+1) a) 2).sum).sum)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem dimensions :
    dim 8 2 = (254,31) ∧ dim 6 3 = (403,53) ∧ dim 5 5 = (873,124) := by
  decide +kernel

def pieces (n k s : ℕ) := (representatives n k).filter (fun a => support a == s)

def balanced (n k : ℕ) := (pieces n k 4).filter (fun a =>
  (List.range (k-1)).all fun j => hol k (j+1) a == 1)

def small (k : ℕ) (a b : List ℕ) := (List.range (k-1)).all (fun j =>
    hol k (j+1) a == hol k (j+1) b+1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem supports :
    (pieces 8 2 6).length = 28 ∧ (balanced 8 2).length = 70 ∧
    (pieces 6 3 5).length = 30 ∧ (pieces 6 3 6).length = 11 ∧
    (balanced 6 3).length = 45 ∧ (balanced 5 5).length = 45 ∧
    (pieces 5 5 5).length = 51 := by decide +kernel

theorem hodge_difference :
    small 3 [0,1,1,2,1,1] [1,1,1] ∧ small 3 [1,1,2,1,1,0] [1,1,1] ∧
    small 5 [1,2,4,2,1] [1,2,2] ∧ small 5 [1,3,2,3,1] [1,3,1] ∧
    small 5 [1,1,3,3,2] [1,3,1] ∧ small 5 [1,4,4,3,3] [3,4,3] := by
  decide +kernel

theorem chebyshev {K : Type} [CommRing K] (x : K) :
    x^3-3*x-2 = (x+1)^2*(x-2) ∧ x^3-3*x+2 = (x-1)^2*(x+2) := by
  constructor <;> ring

def eval (k m j : ℕ) : ℤ := (k:ℤ)^(m-1)*(1-(j:ℤ))
def mult (k m j : ℕ) := Nat.choose m j*(k-1)^j
def product (k m : ℕ) : ℤ :=
  ((List.range (m+1)).map fun j =>
    if j == 1 then 1 else (eval k m j)^(mult k m j)).prod
def kernelDet (k m : ℕ) : ℤ := (k:ℤ)^(m*((m-1)*(k-1)+1)-2*(m-1))

theorem determinants :
    2^4-mult 2 4 1 = 12 ∧ 3^3-mult 3 3 1 = 21 ∧
    product 2 4 = -3*2^30 * kernelDet 2 4 ∧
    product 3 3 = 2^8*3^31 * kernelDet 3 3 := by decide +kernel

theorem free_kernel {A I : Type} [AddCommGroup A] (inj : I → A →+ ℤ)
    (h : ∀ a, (∀ i, inj i a = 0) → a = 0)
    {x : A} {n : ℕ} (hn : 0 < n) (e : n • x = 0) : x = 0 := by
  apply h
  intro i
  have hv := congrArg (inj i) e
  rw [map_nsmul, map_zero, nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by positivity)

end Critical.Picard
