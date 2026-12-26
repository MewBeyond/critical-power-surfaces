import Critical.Dual
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp

/-! The finite numerical part of the geometric jet estimate.
In the notation of the paper D is the surface degree and E is its Euler number. -/
namespace Critical.Jets

structure Profile where
  k : ℕ
  D : ℕ
  E : ℕ
  m : ℕ
  M : ℕ
  N : List ℕ
  common : ℕ
  exp : ℕ

def square : Profile := ⟨2,32,256,5,34,[10^8,10^6,40000,3300,720,300],9900000000,22⟩
def cube : Profile := ⟨3,27,405,3,53,[10^6,50000,2200,430],473000000,16⟩
def fifth : Profile := ⟨5,25,875,3,7,[10^6,3300,280,83],19173000000,13⟩

/-- Denominator sixty is common to all positive slot numbers here. -/
def H (m : ℕ) := ((List.range m).map fun j => 60/(j+1)).sum
def V (m : ℕ) := ((List.range m).map fun j => 3600/(j+1)^2).sum

def gain (P : Profile) :=
  P.M*(P.k^2*(H P.m)^2-P.k*(P.k+4)*V P.m) -
    2*P.k*H P.m*(2*P.m+2)*60

def subsets : ℕ → List (List ℕ)
  | 0 => [[]]
  | m+1 => let v := subsets m
           v ++ v.map ((m+1) :: ·)

/-- After cancellation of the powers of p, clear the normal ratio by m!. -/
def numerator (m : ℕ) (J : List ℕ) : ℕ :=
  (m+1)*(m.factorial / J.prod)*(J.map (fun j => m+1-j)).prod

def term (P : Profile) (J : List ℕ) : ℕ :=
  let c := J.length+1
  37*P.D*(P.k+3)*c*c.factorial*numerator P.m J*(P.N.getD J.length 0)^c

def totalNum (P : Profile) := ((subsets P.m).map (term P)).sum +
  20*P.m.factorial*(P.k+3)*P.D

def total (P : Profile) := totalNum P / (20*P.m.factorial)

def weight (P : Profile) := (P.N.map fun d => P.common / d).sum

def checked (P : Profile) : Prop :=
  0 < P.D ∧ 2 ≤ P.k ∧ P.k ≤ 5 ∧ 0 < P.m ∧ P.m ≤ 5 ∧ 0 < P.M ∧
  P.N.length = P.m+1 ∧ 0 < P.common ∧
  2*P.E = P.D*(2*P.k^2 + 4*P.k) ∧
  2*P.k*H P.m*(2*P.m+2)*60 + P.M*P.k*(P.k+4)*V P.m <
    P.M*P.k^2*(H P.m)^2 ∧
  10*P.M*(P.k+3)*weight P ≤ 9*P.common ∧
  20*P.M < 10^P.exp ∧ total P < 10^P.exp ∧
  50*weight P < P.common ∧ (∀ d ∈ P.N, 0 < d ∧ P.common % d = 0) ∧
  (∀ J ∈ subsets P.m, P.m.factorial % J.prod = 0) ∧
  totalNum P = total P * (20*P.m.factorial)

instance (P : Profile) : Decidable (checked P) := by unfold checked; infer_instance

set_option maxHeartbeats 3000000 in
theorem parameters :
    checked square ∧ checked cube ∧ checked fifth ∧
    total square = 7892416320383424000160 ∧
    total cube = 4982125639248162 ∧
    total fifth = 9557861927880 := by decide +kernel

theorem margin (P : Profile) (ok : checked P) :
    (2:ℝ)*P.k*(H P.m)*(2*(P.m:ℝ)+2)*60 +
      P.M*P.k*((P.k:ℝ)+4)*V P.m < P.M*(P.k:ℝ)^2*(H P.m:ℝ)^2 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,y,_⟩ := ok
  exact_mod_cast y

/-- The two diagonal terms have coefficient (h^2+v), the two
off-diagonal terms have coefficient h^2. -/
theorem chern (k D E h v L M s : ℝ) (e : 2*E = D*(2*k^2+4*k)) :
    M^2*((D*k^2-2*E)*(h^2+v)+2*E*h^2) -
      2*M*k*D*h*(s+1)+D*s*(s+1)+L =
      D*M*(M*(k^2*h^2-k*(k+4)*v)-2*k*h*(s+1))+D*s*(s+1)+L := by
  have a : E = D*(2*k^2+4*k)/2 := by linarith
  rw [a]
  ring

theorem asymptotic_section {rank scale chi h2 h1 h0 gain err : ℝ}
    (rk : 0 < rank) (hs : 0 < scale) (he : err < gain)
    (rr : h0-h1+h2 = chi) (nn : 0 ≤ h1)
    (diff : rank*scale*(gain-err) ≤ chi-h2) : 0 < h0 := by
  have := mul_pos (mul_pos rk hs) (sub_pos.mpr he)
  linarith

theorem vanishing {t q lambda b k d g M : ℝ}
    (ht : 0 < t) (hq : 0 ≤ q) (hu : q ≤ t)
    (hm : 0 < M) (hd : 0 < d) (exceptional : 10*M*g < d)
    (twist : t ≤ 10*M*(lambda-(k+3)*b))
    (symbol : (lambda-(k+3)*b)*d ≤ q*g) : False := by
  have v := mul_le_mul_of_nonneg_right twist hd.le
  have w := mul_le_mul_of_nonneg_left symbol (show 0 ≤ 10*M by positivity)
  by_cases e : 0 ≤ g
  · have u := mul_le_mul_of_nonneg_right hu e
    have x := mul_le_mul_of_nonneg_left u (show 0 ≤ 10*M by positivity)
    have y := mul_lt_mul_of_pos_left exceptional ht
    linarith
  · have x := mul_nonpos_of_nonneg_of_nonpos hq (not_le.mp e).le
    have y := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10*M by positivity) x
    have z := mul_pos ht hd
    linarith

/-- Each lower-slot summand of joint weight p^j costs at least
(m+1-j) p^j for the pole valuation. -/
theorem carry {m j : ℕ} (parts : Fin (j+1) → ℕ) (P : ℕ)
    (h : (∑ i, parts i) = P) :
    (m+1-j)*P ≤ ∑ i, (m+1-i.val)*parts i := by
  rw [← h, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ =>
    Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.le_of_lt_succ i.isLt) _))

theorem slot_cost {j m : ℕ} (hj : 0 < j) (hjm : j ≤ m) (hm : m ≤ 5) :
    5*(2*j-1) ≤ 9*j := by omega

/-- Two inequalities for the lengths on one common set of normal slots. -/
theorem cluster {N L c A P f T t U R V : ℕ}
    (hT : 0 < T) (scale : t = T*R)
    (lo : N*T^c ≤ f*P*V*L)
    (hi : P*A*L ≤ c*U*t^c) :
    A*N ≤ f*V*c*U*R^c := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < T^c by positivity)
  calc
    _ = A*(N*T^c) := by ring
    _ ≤ A*(f*P*V*L) := Nat.mul_le_mul_left A lo
    _ = f*V*(P*A*L) := by ring
    _ ≤ f*V*(c*U*t^c) := Nat.mul_le_mul_left _ hi
    _ = _ := by rw [scale, mul_pow]; ring

/-- Degree of a single nonexceptional curve from the total bound. -/
theorem slope {P : Profile} (ok : checked P) (d g : ℕ) (hg : 2 ≤ g)
    (tiny : 10*P.M*g < d → d ≤ total P) :
    2*d ≤ 10^P.exp*g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,big,small,_⟩ := ok
  by_cases e : 10*P.M*g < d
  · have u := Nat.mul_le_mul_left (10^P.exp) hg
    have v := tiny e
    linarith
  · have u := Nat.mul_le_mul_right g big.le
    linarith

end Critical.Jets
