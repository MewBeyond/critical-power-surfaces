import Critical.Picard
import Critical.SpectrumData
import Critical.Orders

/-! Completeness of the support ledger and discriminant square classes. -/
namespace Critical.Spectrum
open Critical.Picard

def casesFor (k : ℕ) (key : List ℕ) : List Witness :=
  ledger.filter fun w => w.k == k && w.key == key

def Witness.rational (w : Witness) : ℤ × ℤ :=
  if w.k == 2 then (w.hist₁.headD 0,w.hist₂.headD 0) else
    let a := 1+w.hist₁.getD 0 0-w.hist₁.getD 1 0
    (a,a+w.hist₂.getD 0 0-w.hist₂.getD 1 0)

def Witness.disc (w : Witness) : ℤ :=
  let (a,b) := w.rational
  a^2 - 4*(b-2*w.p)

def Witness.compatible (w : Witness) : Bool :=
  w.rigid && w.limit == 2 && w.roots.length == 4 && 0 < w.disc &&
    (if w.k == 2 then w.hist₁.length == 1 && w.hist₂.length == 1 else
      w.k == 3 && w.hist₁.length == 3 && w.hist₂.length == 3 &&
      w.hist₁.getD 1 0 == w.hist₁.getD 2 0 &&
      w.hist₂.getD 1 0 == w.hist₂.getD 2 0)

/-- A candidate integer is accepted only after two strict comparisons. -/
def interval (D : ℕ) :=
  let j := (List.range 20).foldl (fun a _ => (a+D/a)/2) D
  decide (j^2 < D) && decide (D < (j+1)^2)

theorem not_square {D : ℕ} (h : interval D = true) : ∀ a : ℕ, D ≠ a^2 := by
  unfold interval at h
  dsimp only at h
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
  let j := (List.range 20).foldl (fun a _ => (a+D/a)/2) D
  change j^2 < D ∧ D < (j+1)^2 at h
  intro a e
  by_cases le : a ≤ j
  · exact (not_le.mpr h.1) (by rw [e]; exact Nat.pow_le_pow_left le 2)
  · have ge : j+1 ≤ a := by omega
    exact (not_le.mpr h.2) (by rw [e]; exact Nat.pow_le_pow_left ge 2)

def twoPrimes : List Witness → Bool
  | [w,v] =>
    let D := (w.disc*v.disc).toNat
    w.compatible && v.compatible && w.p != v.p && interval D
  | _ => false

def onePrime (v r : ℕ) : List Witness → Bool
  | [w] => w.limit == r && w.roots.length == v
  | _ => false

def indices (a : List ℕ) :=
  (List.range a.length).filter fun i => a.getD i 0 != 0

def mirrored (a : List ℕ) :=
  (a.zip a.reverse).all fun u => u.1+u.2 == a.headD 0+a.reverse.headD 0

def quadratics := (pieces 8 2 6).map indices

def pullbacks : List (List ℕ) :=
  [[0,1,1,2,1,1], [1,1,2,1,1,0], [1,2,4,2,1],
   [1,3,2,3,1], [1,1,3,3,2], [1,4,4,3,3]]

def quotient (a : List ℕ) :=
  (a.zip a.reverse).all fun u => u.1+u.2 == 3

def five (k : ℕ) := (pieces (if k == 3 then 6 else 5) k 5)

def testFive (k : ℕ) :=
  (five k).all fun a => onePrime 3 (if pullbacks.contains a then 1 else 0) (casesFor k a)

def positive (k : ℕ) := ((five k).filter (fun a => pullbacks.contains a)).length

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem two_row :
    (quadratics.filter mirrored).length = 8 ∧
    (quadratics.all (fun a => if mirrored a then onePrime 4 2 (casesFor 2 a)
      else twoPrimes (casesFor 2 a))) = true ∧
    twoPrimes (casesFor 2 [0,1,9,25,49]) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem three_row :
    testFive 3 = true ∧ positive 3 = 2 ∧
    ((pieces 6 3 6).filter quotient).length = 4 ∧
    ((pieces 6 3 6).all (fun a => if quotient a then twoPrimes (casesFor 3 a)
      else onePrime 4 0 (casesFor 3 a))) = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem five_row : testFive 5 = true ∧ positive 5 = 4 := by decide +kernel

/-- Each key of support above four has a witness of the required
kind, and the separate Vieta tests check the witnesses themselves. -/
theorem complete : ledger.all Witness.valid = true ∧
    testFive 3 = true ∧ testFive 5 = true ∧
    twoPrimes (casesFor 2 [0,1,9,25,49]) = true :=
  ⟨validated,three_row.1,five_row.1,two_row.2.2⟩

/-- Translate from rank per character to absolute rank. Each symmetric
six-set contributes one extra class on top of the polarization; the
full eight-set contributes one elliptic and one genus-two class. -/
def rho₂ := 1 + (balanced 8 2).length + (pieces 8 2 6).length +
    (quadratics.filter mirrored).length + 2
def rho₃ := 1 + 2*((balanced 6 3).length+positive 3+
    ((pieces 6 3 6).filter quotient).length)
def rho₅ := 1 + 4*((balanced 5 5).length+positive 5)

theorem ranks : rho₂ = 109 ∧ rho₃ = 103 ∧ rho₅ = 197 := by
  obtain ⟨a,b,_,_,c,d,_⟩ := supports
  unfold rho₂ rho₃ rho₅
  rw [a,b,c,d,two_row.1,three_row.2.1,three_row.2.2.1,five_row.2]
  exact ⟨rfl,rfl,rfl⟩

end Critical.Spectrum
