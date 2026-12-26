import Critical.RankClosure

/-! Simultaneous rank drops for two nonisogenous powers. -/
namespace Critical.Strata
open Set Optima
variable {X I : Type} [TopologicalSpace X] [PartialOrder I]

/-- r and s are point ranks, a and b are torsion dimensions,
d and e are dimensions in the two projections. -/
structure Pair (g : Geometry X I) where
  r : X → ℕ
  s : X → ℕ
  a : I → ℕ
  b : I → ℕ
  d : I → ℕ
  e : I → ℕ
  ranks : ∀ x, g.rank x = r x + s x
  total : ∀ W, g.ell W = a W + b W
  bound : ∀ W x, x ∈ g.car W → r x ≤ a W ∧ s x ≤ b W

namespace Pair
variable {g : Geometry X I} (q : Pair g)

/-- Count of independent differentials, choosing from the first group
modulo the second before extending inside the first group. -/
theorem independent (i j d e n : ℕ) (hd : i ≤ d) (he : j ≤ e)
    (ht : i+j ≤ n) (de : n ≤ d+e) (left : d ≤ n) (right : e ≤ n) :
    min i (n-e) ≤ i ∧ n-e ≤ d ∧ i+j ≤ e+min i (n-e) ∧
    i-min i (n-e) ≤ d-(n-e) ∧ d-(n-e) ≤ e ∧ i ≤ n := by omega

def Good (W : I) (i j : ℕ) : Prop :=
  i ≤ q.d W ∧ j ≤ q.e W ∧ i+j ≤ g.dim W

/-- Existence of a torsion slice through the chosen open, with upper
bounds in both projections. The two ranks need not be specified on it. -/
def Slices : Prop :=
  ∀ W U, IsOpen U → (g.car W ∩ U).Nonempty →
  ∀ i j, q.Good W i j → ∃ V, V ≤ W ∧ (g.car V ∩ U).Nonempty ∧
    g.dim V + i+j = g.dim W ∧ q.a V+i ≤ q.a W ∧ q.b V+j ≤ q.b W

/-- The reduced defect of the slice cannot be smaller away from the
proper optima. Equality in the sum forces equality in each projection. -/
theorem exact_pair {W : I} (finite : g.FiniteList W) (full : g.Full)
    (slices : q.Slices) (i j : ℕ) (good : q.Good W i j)
    (U : Set X) (op : IsOpen U) (met : (g.car W ∩ U).Nonempty) :
    ∃ x ∈ g.car W ∩ U, q.r x+i = q.a W ∧ q.s x+j = q.b W := by
  let S := {Z | Optimal g.cost W Z ∧ Z < W}
  have fS : S.Finite := Set.Finite.subset finite (fun _ h => h.1)
  have miss (Z) (hz : Z ∈ S) : ¬ W ≤ Z := hz.2.not_ge
  obtain ⟨O,ho,sub,int,dis⟩ := g.avoid W S fS miss U op met
  obtain ⟨V,le,vi,hv,capA,capB⟩ := slices W O ho int i j good
  have ge : g.cost W ≤ g.cost V := by
    by_contra! lt
    obtain ⟨Z,vz,zw,hz⟩ := proper_cover g.dim g.cost W g.strict V le lt
    obtain ⟨x,hx,hO⟩ := vi
    exact dis Z ⟨hz,zw⟩ x hO (g.order.mp vz hx)
  obtain ⟨x,hx,r⟩ := full V O ho vi
  have limits := q.bound V x hx.1
  have sw := g.size W
  have sv := g.size V
  have vw := q.total W
  have vv := q.total V
  have sum := q.ranks x
  unfold Geometry.cost at ge
  refine ⟨x,⟨g.order.mp le hx.1, sub hx.2⟩,?_⟩
  omega

/-- The alternatives for an excessive drop are exactly the inequalities
which permit a proper-optimum descent. -/
theorem failed (W : I) (r s : ℕ) (a : r ≤ q.a W) (b : s ≤ q.b W)
    (bad : ¬ q.Good W (q.a W-r) (q.b W-s)) :
    r < q.a W - q.d W ∨ s < q.b W - q.e W ∨ r+s < g.cost W := by
  unfold Geometry.cost
  rw [q.total]
  unfold Good at bad
  omega

theorem curve_cases (i j : ℕ) (h : i+j ≤ 1) :
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega

theorem coupled :
    6*(2*11-2) = 12*(3*4+4*3-2*1-12) ∧
    6*(2*13-2) = 12*(3*4+4*3-12) ∧
    3*(12/4+12/3) = (21:ℕ) := by decide +kernel

end Pair
end Critical.Strata
