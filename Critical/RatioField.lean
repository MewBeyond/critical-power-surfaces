import Critical.Torsion

/-! The common-field argument and the complete list at the bottom of
the tower. The local and global curve-theoretic inputs are named fields
of the data, with no assumption about equality of the two ratios. -/
namespace Critical.RatioField

/-- The indices F represent subfields of a chosen algebraic closure,
ordered by inclusion. X and Y represent the two sets of torsion points.
The maps f and g give fields generated over base by their ratios.
The inputs describe each model separately. -/
structure Tower (X Y F : Type) [Preorder F] where
  base : F
  abelian : F
  level : ℕ → F
  f : X → F
  g : Y → F
  sign : X → Prop
  unit : Y → Prop
  cm : ∀ y, g y ≤ abelian
  odd : ∀ x, f x ≤ abelian → ∃ i, f x ≤ level i
  cubic : ∀ i y, g y ≤ level i → unit y
  diagonal : ∀ y, unit y → g y = base
  pencil : ∀ x, f x = base ↔ sign x

variable {X Y F : Type} [Preorder F]

theorem common (d : Tower X Y F) (x : X) (y : Y) :
    d.f x = d.g y ↔ d.sign x ∧ d.unit y := by
  constructor
  · intro e
    obtain ⟨a,h⟩ := d.odd x (e.le.trans (d.cm y))
    have t := d.cubic a y (e.symm.le.trans h)
    exact ⟨(d.pencil x).mp (e.trans (d.diagonal y t)), t⟩
  · rintro ⟨s,t⟩
    exact ((d.pencil x).mpr s).trans (d.diagonal y t).symm

/-- The same proof allows inclusion in both directions to be replaced
by containment in the abelian field and in a common two-division level. -/
theorem separate (d : Tower X Y F) (x : X) (y : Y)
    (hx : d.f x ≤ d.abelian) (hy : ∀ i, d.f x ≤ d.level i → d.g y ≤ d.level i) :
    d.g y = d.base := by
  obtain ⟨i,r⟩ := d.odd x hx
  exact d.diagonal y (d.cubic i y (hy i r))

/-- The two signs are a,b on the first model and j encodes the
exponent of the chosen primitive cube root on the second model. -/
abbrev Entry := Bool × Bool × Fin 3

def one (a : Bool) : ℤ := if a then 1 else -1

def root (j : Fin 3) : ℤ × ℤ :=
  if j = 0 then (1,0) else if j = 1 then (0,1) else (-1,-1)

def difference (a : Bool) (j : Fin 3) : ℤ × ℤ :=
  (one a - (root j).1, -(root j).2)

def shift (e : Entry) := difference e.1 e.2.2

theorem unique_parameters :
    ∀ a b : Bool, ∀ i j : Fin 3, difference a i = difference b j → a = b ∧ i = j := by
  decide +kernel

theorem rational :
    ∀ a : Bool, ∀ j : Fin 3, (difference a j).2 = 0 ↔ j = 0 := by
  decide +kernel

theorem exactly_two (a : Bool) (j : Fin 3) (e : Entry) :
    shift e = difference a j ↔ e = (a,false,j) ∨ e = (a,true,j) := by
  rcases e with ⟨b,r,i⟩
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := unique_parameters b a i j h
    cases r <;> simp
  · rintro (h|h) <;> rw [h] <;> rfl

theorem rational_fibre (e : Entry) (d : ℤ) :
    shift e = (d,0) ↔
      (d = 0 ∧ (e = (true,false,0) ∨ e = (true,true,0))) ∨
      (d = -2 ∧ (e = (false,false,0) ∨ e = (false,true,0))) := by
  constructor
  · intro h
    have eq : e.2.2 = 0 := (rational e.1 e.2.2).mp (congrArg Prod.snd h)
    rcases e with ⟨a,b,j⟩
    change j = 0 at eq
    subst j
    cases a <;> cases b <;> simp [shift,difference,root,one] at h ⊢ <;> omega
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> rcases h with rfl|rfl <;> rfl

theorem twelve : Fintype.card Entry = 12 := by
  decide +kernel

end Critical.RatioField
