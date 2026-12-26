import Critical.Dual
import Mathlib.Data.Nat.Totient

/-! A common exponent for all possible torsion eigenvalues. -/
namespace Critical.Spectrum

theorem small_powers : ∀ p : Fin 14, ∀ e : Fin 4, Nat.Prime p.val →
    p.val^e.val*(p.val-1) ≤ 12 → p.val^(e.val+1) ∣ 720720 := by
  decide +kernel

theorem root_order {m : ℕ} (hm : 0 < m) (deg : Nat.totient m ≤ 12) :
    m ∣ 720720 := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
  intro p j hp hj
  cases j with
  | zero => simp
  | succ n =>
    have w := Nat.le_of_dvd (Nat.totient_pos.mpr hm) (Nat.totient_dvd_of_dvd hj)
    rw [Nat.totient_prime_pow_succ hp] at w
    have v := w.trans deg
    have p2 := hp.two_le
    have a : p^n ≤ 12 := by
      have : p^n*1 ≤ p^n*(p-1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have b : p < 14 := by
      have t : 1 ≤ p^n := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul_right (p-1) t
      omega
    have e : n < 4 := by
      by_contra h
      have := (Nat.pow_le_pow_left p2 4).trans
        (Nat.pow_le_pow_right (by omega : 0 < p) (show 4 ≤ n by omega))
      omega
    exact small_powers ⟨p,b⟩ ⟨n,e⟩ hp v

end Critical.Spectrum
