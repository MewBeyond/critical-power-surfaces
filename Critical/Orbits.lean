import Critical.Correspondence

/-! The square quotient, row counts and the obstruction modulo eight. -/
namespace Critical.Orbits

variable {K : Type} [Field K]

def cubic (u : K) := u*(u^2+54*u+9)
def fourth (u : K) := (u^2-9)*((u^2+9)^2+108*u*(u^2+9)+36*u^2)

theorem tangent (u : K) :
    (3*u^2+108*u+9)^2-4*cubic u*(54+2*u) = (u^2-9)^2 := by
  unfold cubic
  ring

theorem quadruple (u : K) :
    let a := (u^2-9)^2
    let b := 4*cubic u
    a*(a^2+54*a*b+9*b^2) = fourth u ^ 2 := by
  dsimp only [cubic, fourth]
  ring

theorem branch (u b : K) (hb : b^2+54*b+9 = 0) :
    (u^2-9)^2-4*b*cubic u = (u^2-2*b*u+9)^2 := by
  unfold cubic
  calc
    _ = (u^2-2*b*u+9)^2 - 4*u^2*(b^2+54*b+9) := by ring
    _ = _ := by rw [hb,mul_zero,sub_zero]

theorem orderEight (u a : K) :
    (u^2-9)^2-4*a*cubic u =
    (u^2+9)^2 - 4*a*u*(u^2+9) - (36+216*a)*u^2 := by
  unfold cubic
  ring

/-- Real orbits used in the first and second rows. The third is conjugate
to the second and uses the same real entries. The remaining contributions
are multiples of eight in the first row and four in the second. -/
def RationalRows (d n : ℕ) : Prop :=
  ∃ a b c f i j : ℕ, a+c ≤ 2 ∧ b+f ≤ 3 ∧
    8*i+a+2*b ≤ d ∧ 4*j+c+2*f ≤ d ∧
    n = 2*((8*i+a+2*b)+2*(4*j+c+2*f))

def maxPairs (d : ℕ) := if d%8 = 7 then 6*d-4 else 6*d

theorem loss {d n : ℕ} (h : RationalRows d n) : n ≤ maxPairs d := by
  obtain ⟨a,b,c,f,i,j,u,v,w,x,y⟩ := h
  unfold maxPairs
  split <;> omega

/-- The residue choices use the same large block index in both columns.
Only the two conjugate rows can use an additional four-element orbit.
This is a numerical witness. Realization by torsion subsets and smooth
interpolation is geometric. -/
theorem allocate (d : ℕ) :
    ∃ a b c f t : ℕ, a+c ≤ 2 ∧ b+f ≤ 3 ∧ t ≤ 1 ∧
      8*(d/8)+a+2*b ≤ d ∧ 8*(d/8)+4*t+c+2*f = d ∧
      maxPairs d = 2*((8*(d/8)+a+2*b)+2*d) := by
  unfold maxPairs
  have r : d%8 = 0 ∨ d%8 = 1 ∨ d%8 = 2 ∨ d%8 = 3 ∨ d%8 = 4 ∨
      d%8 = 5 ∨ d%8 = 6 ∨ d%8 = 7 := by omega
  rcases r with h|h|h|h|h|h|h|h
  · exact ⟨0,0,0,0,0,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨1,0,1,0,0,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨0,1,0,1,0,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨1,1,1,1,0,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨2,1,0,2,0,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨1,2,1,0,1,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨0,3,2,0,1,by rw [if_neg (show d%8 ≠ 7 by omega)]; omega⟩
  · exact ⟨1,2,1,1,1,by rw [if_pos h]; omega⟩

theorem achieve (d : ℕ) : RationalRows d (maxPairs d) := by
  obtain ⟨a,b,c,f,t,x,y,_,q,r,s⟩ := allocate d
  exact ⟨a,b,c,f,d/8,2*(d/8)+t,x,y,q,by omega,by omega⟩

theorem sharp (d : ℕ) :
    RationalRows d (maxPairs d) ∧ ∀ n, RationalRows d n → n ≤ maxPairs d :=
  ⟨achieve d, fun _ h => loss h⟩

/-- Over the quadratic field, two disjoint rows are enough. In this
case both may use a four-element orbit. -/
theorem independent (d : ℕ) :
    ∃ a b c f t : ℕ, a+c ≤ 2 ∧ b+f ≤ 3 ∧ t ≤ 1 ∧
      8*(d/8)+4*t+a+2*b = d ∧ 8*(d/8)+4*t+c+2*f = d := by
  have r : d%4 = 0 ∨ d%4 = 1 ∨ d%4 = 2 ∨ d%4 = 3 := by omega
  rcases r with h|h|h|h
  · exact ⟨0,0,0,0,(d%8)/4,by omega⟩
  · exact ⟨1,0,1,0,(d%8)/4,by omega⟩
  · exact ⟨0,1,0,1,(d%8)/4,by omega⟩
  · exact ⟨1,1,1,1,(d%8)/4,by omega⟩

end Critical.Orbits
