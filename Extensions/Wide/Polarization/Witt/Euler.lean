module

public import Wide.Polarization.Witt.First

/-!
# The kernel of the first Witt derivatives
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι K : Type} [CommRing K]

theorem coeff_euler (a : ι) (F : MvPolynomial ι K) (d : ι →₀ ℕ) :
    (X a * pderiv a F).coeff d = F.coeff d * (d a : K) := by
  classical
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG => simp [mul_add, hF, hG, add_mul]
  | monomial j c =>
    rw [X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast C, coeff_C_mul,
      coeff_monomial]
    split
    next h => rw [h, mul_comm]
    next => simp

variable {p : ℕ} [Fact p.Prime] [CharP K p] [IsDomain K]

/-- If the invariant derivative vanishes, the Euler equation pushes every
nonzero base residue down by p. The descent reaches an impossible exponent. -/
theorem residue_zero {F : MvPolynomial ι K} {x z : ι} (hx : x ≠ z)
    (h : X x * pderiv x F = X x ^ p * pderiv z F) (d : ι →₀ ℕ)
    (hd : (d x : K) ≠ 0) : F.coeff d = 0 := by
  generalize he : d x = n
  induction n using Nat.strong_induction_on generalizing d with
  | ind n ih =>
    have H := congrArg (fun G => G.coeff d) h
    rw [coeff_euler, X_pow_eq_monomial, coeff_monomial_mul'] at H
    refine (mul_eq_zero.mp (show F.coeff d * (d x : K) = 0 from ?_)).resolve_right hd
    rw [H]
    split
    next hle =>
      have hp := (Fact.out : p.Prime).pos
      have hn := Finsupp.single_le_iff.mp hle
      let d' := d - Finsupp.single x p + Finsupp.single z 1
      have hd' : d' x = d x - p := by simp [d', hx]
      have hc : (d' x : K) ≠ 0 := by
        rw [hd', Nat.cast_sub hn, CharP.cast_eq_zero K p, sub_zero]
        exact hd
      have hz := ih (d' x) (by omega) d' hc rfl
      rw [coeff_pderiv, hz, zero_mul, mul_zero]
    next => rfl

theorem both_zero {F : Scalar ι K} {i : ι} (h : gen p (i,false) F = 0) :
    pderiv (i,false) F = 0 ∧ pderiv (i,true) F = 0 := by
  rw [gen_base, sub_eq_zero] at h
  have he := congrArg (X (i,false) * ·) h
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos] at he
  have hx : pderiv (i,false) F = 0 := by
    refine (mul_eq_zero.mp (show X (i,false) * pderiv (i,false) F = 0 from ?_)).resolve_left
      (X_ne_zero _)
    ext d
    rw [coeff_euler]
    by_cases hd : (d (i,false) : K) = 0
    · simp [hd]
    · simp [residue_zero (by simp) he d hd]
  exact ⟨hx,(mul_eq_zero.mp (h.symm.trans hx)).resolve_left (pow_ne_zero _ (X_ne_zero _))⟩

end Singmaster.Polarization.Witt

