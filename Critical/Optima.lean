import Critical.Dual

/-! The order argument is independent of the arithmetic input. The family of
irreducible closed subsets may be infinite, including through a fixed point. -/
namespace Critical.Optima
open Finset

variable {I : Type} [PartialOrder I]
variable (dim δ : I → ℕ) (Y : I)

def Optimal (Z : I) : Prop :=
  Z ≤ Y ∧ ∀ W, Z < W → W ≤ Y → δ Z < δ W

theorem enlarge (inc : StrictMono dim) (x : I) (hx : x ≤ Y) :
    ∃ Z, x ≤ Z ∧ Optimal δ Y Z ∧ δ Z ≤ δ x := by
  suffices h : ∀ n Z, Z ≤ Y → dim Y - dim Z ≤ n →
      ∃ V, Z ≤ V ∧ Optimal δ Y V ∧ δ V ≤ δ Z from
    h _ x hx le_rfl
  intro n
  induction n with
  | zero =>
    intro Z hZ h
    exact ⟨Z,le_rfl,⟨hZ,by
      intro W h₁ h₂
      have := inc h₁
      have := inc.monotone h₂
      omega⟩,le_rfl⟩
  | succ n ih =>
    intro Z hZ h
    by_cases e : ∀ W, Z < W → W ≤ Y → δ Z < δ W
    · exact ⟨Z,le_rfl,⟨hZ,e⟩,le_rfl⟩
    push_neg at e
    obtain ⟨W,h₁,h₂,h₃⟩ := e
    obtain ⟨V,hle,hopt,hd⟩ := ih W h₂ (by have := inc h₁; omega)
    exact ⟨V,h₁.le.trans hle,hopt,hd.trans h₃⟩

theorem proper_cover (inc : StrictMono dim) (x : I) (hx : x ≤ Y)
    (drop : δ x < δ Y) : ∃ Z, x ≤ Z ∧ Z < Y ∧ Optimal δ Y Z := by
  obtain ⟨Z,hz,ho,hd⟩ := enlarge dim δ Y inc x hx
  exact ⟨Z,hz,lt_of_le_of_ne ho.1 (fun e => by rw [e] at hd; omega),ho⟩

theorem curve (inc : StrictMono dim) (hd : dim Y = 1)
    (x : I) (hx : x < Y) : Optimal δ Y x ↔ δ x < δ Y := by
  constructor
  · exact fun e => e.2 Y hx le_rfl
  · intro h
    obtain ⟨Z,hz,hZ,ho⟩ := proper_cover dim δ Y inc x hx.le h
    have : x = Z := eq_of_le_of_not_lt hz (by
      intro hlt
      have := inc hlt
      have := inc hZ
      omega)
    rwa [this]

/-- The modular contribution b and the fixed rank a both cancel. -/
theorem threshold (b a r m s : ℕ) (hs : s ≤ m) :
    b+a+r < b+m+a-s ↔ r < m-s := by omega

theorem blocks (inc : StrictMono dim) (x : I) (hx : x ≤ Y)
    (b a r m s : ℕ) (hs : s ≤ m)
    (ambient : δ Y = b+m+a-s) (point : δ x = b+a+r) (low : r < m-s) :
    ∃ Z, x ≤ Z ∧ Z < Y ∧ Optimal δ Y Z := by
  apply proper_cover dim δ Y inc x hx
  rw [point,ambient]
  exact (threshold _ _ _ _ _ hs).mpr low

theorem one_block (inc : StrictMono dim) (hd : dim Y = 1)
    (x : I) (hx : x < Y) (b a r m : ℕ) (hm : 2 ≤ m)
    (ambient : δ Y = b+m+a-1) (point : δ x = b+a+r) :
    Optimal δ Y x ↔ r ≤ m-2 := by
  rw [curve dim δ Y inc hd x hx,ambient,point]
  omega

/-- A recursive function need not be increasing. We use a maximum on a
finite list of degrees and numbers of components. -/
theorem max_bound {A J : Type} (D N : A → ℕ) (F : ℕ → ℕ)
    (S : Finset A) (a : A) (ha : a ∈ S)
    (parts : Finset J) (degree : J → ℕ)
    (count : parts.card = N a) (bound : ∀ j ∈ parts, degree j ≤ F (D a)) :
    (∑ j ∈ parts, degree j) ≤ S.sup (fun z => N z * F (D z)) := by
  calc
    _ ≤ ∑ _j ∈ parts, F (D a) := sum_le_sum bound
    _ = N a * F (D a) := by simp [count]
    _ ≤ _ := le_sup (f := fun z => N z * F (D z)) ha

theorem genus_examples :
    2*(2*161-2) = 128*(9*(2-1)-2*2) ∧ 2^(9-2) = (128:ℕ) ∧
    4^4/128 = (2:ℕ) ∧ 3*(2*7-2) = 9*(5*(3-1)-2*3) ∧
    3*4*128/4 = (384:ℕ) ∧ 3*2*9/3 = (18:ℕ) := by decide +kernel

end Critical.Optima
