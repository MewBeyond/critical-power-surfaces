import Critical.Optima
import Mathlib.Topology.Irreducible

/-! A rank interval for every optimum. The two specialization inputs are
separate from the topological argument. Finiteness is only needed for the
optima of the input, not separately for each slice. -/
namespace Critical.Strata
open Set Optima
variable {X I : Type} [TopologicalSpace X] [PartialOrder I]

/-- The index type parameterizes irreducible subvarieties in a fixed
ambient fibre. Space is the set of algebraic points with its Zariski
topology. The parameter ell is the dimension of a torsion coset. -/
structure Geometry (X I : Type) [TopologicalSpace X] [PartialOrder I] where
  car : I → Set X
  dim : I → ℕ
  ell : I → ℕ
  rank : X → ℕ
  order : ∀ {U V}, U ≤ V ↔ car U ⊆ car V
  closed : ∀ Z, IsClosed (car Z)
  irr : ∀ Z, IsIrreducible (car Z)
  strict : StrictMono dim
  mono : Monotone ell
  size : ∀ Z, dim Z ≤ ell Z
  point : ∀ x, ∃ P, car P = {x} ∧ dim P = 0 ∧ ell P = rank x

namespace Geometry
variable (g : Geometry X I)

def cost (W : I) := g.ell W - g.dim W

def FiniteList (Y : I) := {W | Optimal g.cost Y W}.Finite

def layer (Y : I) (t : ℕ) :=
  {W | Optimal g.cost Y W ∧ g.cost W ≤ t ∧ t ≤ g.ell W}

/-- Hilbert specialization at maximal rank. -/
def Full : Prop := ∀ W U, IsOpen U → (g.car W ∩ U).Nonempty →
  ∃ x ∈ g.car W ∩ U, g.rank x = g.ell W

/-- Dominant coordinate projections followed by specialization to torsion.
The upper bound for ell can be strict a priori. -/
def Slices : Prop := ∀ W U, IsOpen U → (g.car W ∩ U).Nonempty →
  ∀ h ≤ g.dim W, ∃ V, V ≤ W ∧ (g.car V ∩ U).Nonempty ∧
    g.dim V + h = g.dim W ∧ g.ell V + h ≤ g.ell W

theorem above (Y : I) (x : X) (hx : x ∈ g.car Y) :
    ∃ W ∈ g.layer Y (g.rank x), x ∈ g.car W := by
  obtain ⟨P,hp,hd,he⟩ := g.point x
  have mem : P ≤ Y := g.order.mpr (by rw [hp]; exact singleton_subset_iff.mpr hx)
  obtain ⟨W,hPW,hw,hδ⟩ := enlarge g.dim g.cost Y g.strict P mem
  have hxW : x ∈ g.car W := g.order.mp hPW (by rw [hp]; exact mem_singleton _)
  refine ⟨W,⟨hw,?_,?_⟩,hxW⟩
  · simpa only [cost,hd,he,Nat.sub_zero] using hδ
  · rw [← he]
    exact g.mono hPW

theorem avoid (W : I) (S : Set I) (fin : S.Finite)
    (miss : ∀ Z ∈ S, ¬ W ≤ Z) (U : Set X) (op : IsOpen U)
    (met : (g.car W ∩ U).Nonempty) :
    ∃ O : Set X, IsOpen O ∧ O ⊆ U ∧ (g.car W ∩ O).Nonempty ∧
      ∀ Z ∈ S, ∀ x ∈ O, x ∉ g.car Z := by
  induction S, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨U,op,Subset.rfl,met,fun Z h => (notMem_empty Z h).elim⟩
  | @insert Z S _ _ ih =>
    obtain ⟨O,ho,sub,int,dis⟩ := ih (fun V hv => miss V (mem_insert_of_mem _ hv))
    have fail := mt g.order.mpr (miss Z (mem_insert _ _))
    obtain ⟨z,hw,hz⟩ := Set.not_subset.mp fail
    have c := (g.closed Z).isOpen_compl
    have both := (g.irr W).2 O (g.car Z)ᶜ ho c int ⟨z,hw,hz⟩
    refine ⟨O ∩ (g.car Z)ᶜ, ho.inter c, fun x hx => sub hx.1, both, ?_⟩
    intro V hv x hx
    rcases mem_insert_iff.mp hv with rfl|hs
    · exact hx.2
    · exact dis V hs x hx.1

/-- It suffices to remove the lower-cost members of the one given list. -/
theorem realize {Y W : I} (finite : g.FiniteList Y) (full : g.Full) (slices : g.Slices)
    {t : ℕ} (w : W ∈ g.layer Y t) (U : Set X) (op : IsOpen U)
    (met : (g.car W ∩ U).Nonempty) :
    ∃ x ∈ g.car W ∩ U, g.rank x = t := by
  let S := {Z | Optimal g.cost Y Z ∧ g.cost Z < g.cost W}
  have fS : S.Finite := Set.Finite.subset finite (fun _ h => h.1)
  have miss (Z) (hz : Z ∈ S) : ¬ W ≤ Z := by
    intro le
    rcases le.eq_or_lt with rfl | lt
    · exact lt_irrefl _ hz.2
    · exact (not_lt.mpr hz.2.le) (w.1.2 Z lt hz.1.1)
  obtain ⟨O,ho,sub,int,dis⟩ := g.avoid W S fS miss U op met
  let h := g.ell W - t
  have a : g.ell W - g.dim W ≤ t := w.2.1
  have b : t ≤ g.ell W := w.2.2
  have hh : h ≤ g.dim W := by unfold h; omega
  obtain ⟨V,le,vi,d,e⟩ := slices W O ho int h hh
  have ge : g.cost W ≤ g.cost V := by
    by_contra! lt
    obtain ⟨Z,hv,hz,hd⟩ := enlarge g.dim g.cost Y g.strict V (le.trans w.1.1)
    obtain ⟨z,hv',ho'⟩ := vi
    exact dis Z ⟨hz,hd.trans_lt lt⟩ z ho' (g.order.mp hv hv')
  have eql : g.ell V = t := by
    have := g.size W
    have := g.size V
    unfold cost at ge
    unfold h at d e
    omega
  obtain ⟨x,hx,r⟩ := full V O ho vi
  exact ⟨x,⟨g.order.mp le hx.1,sub hx.2⟩,r.trans eql⟩

/-- Compute the closure of the points of *exact* rank, including
intermediate ranks and the empty stratum. -/
theorem exact_closure (Y : I) (t : ℕ) (finite : g.FiniteList Y)
    (full : g.Full) (slices : g.Slices) :
    closure {x ∈ g.car Y | g.rank x = t} = ⋃ W ∈ g.layer Y t, g.car W := by
  have fs : (g.layer Y t).Finite := Set.Finite.subset finite (fun _ h => h.1)
  apply Subset.antisymm
  · apply closure_minimal _ (fs.isClosed_biUnion fun W _ => g.closed W)
    intro x hx
    obtain ⟨W,hw,hxw⟩ := g.above Y x hx.1
    rw [hx.2] at hw
    exact mem_iUnion₂.mpr ⟨W,hw,hxw⟩
  · intro x hx
    obtain ⟨W,hw,hxw⟩ := mem_iUnion₂.mp hx
    apply mem_closure_iff.mpr
    intro U op hxU
    obtain ⟨z,hz,r⟩ := g.realize finite full slices hw U op ⟨x,hxw,hxU⟩
    exact ⟨z,hz.2,g.order.mp hw.1.1 hz.1,r⟩

end Geometry
end Critical.Strata
