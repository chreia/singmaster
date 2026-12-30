module

public import Pascal.Rectangle.Bridge

/-!
# Integral ordinary arrays with a retained center and order tag

The rows are exactly the interpolation rows and the two probe blocks of
the ordinary arithmetic data. All three arrays have integral entries
before the field is chosen.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products MvPolynomial Majority

variable {Λ L : Type*}

def integralIdeal [DecidableEq Λ] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (J : ℕ) :
    Cuts.Features ℤ Λ (Jet J) L L L (Λ × Jet J) :=
  fun l j a b c q => ∑ u ∈ Finset.antidiagonal j.val,
    (Products.shift (z l) (F a * F b * F c)).coeff u.1 *
      if l = q.1 ∧ u.2 = q.2.val then 1 else 0

def ideal (K : Type*) [Field K] [DecidableEq Λ] (z : Λ → Fin 4 → ℤ)
    (F : L → Poly ℤ) (J : ℕ) : Cuts.Features K Λ (Jet J) L L L (Λ × Jet J) :=
  fun l j a b c q => (integralIdeal z F J l j a b c q : K)

theorem ideal_convolution (K : Type*) [Field K] [DecidableEq Λ]
    (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (J : ℕ) :
    ideal K z F J =
      convolution (castMatrix K (raw z F J)) (castMatrix K (raw z F J))
        (castMatrix K (raw z F J)) (indicator K Λ J) := by
  rw [raw_cast]
  funext l j a b c q
  rw [ideal_formula]
  unfold ideal integralIdeal
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Int.cast_mul]
  have h := map_coeff_shift (Int.castRingHom K) (w := castPoint K z l)
    (z := z l) (fun _ => rfl) (F a * F b * F c) u.1
  rw [shift_eq, map_mul (MvPolynomial.map (Int.castRingHom K)),
    map_mul (MvPolynomial.map (Int.castRingHom K))] at h
  rw [show ((Products.shift (z l) (F a * F b * F c)).coeff u.1 : K) =
      (Cuts.shift (castPoint K z l) (castRow K F a * castRow K F b * castRow K F c)).coeff u.1
    from h]
  simp

abbrev Label (x y : ℕ) := Fin x × Fin y
abbrev BaseRow (x y J : ℕ) := Subtype (Row x y J)
abbrev Tag (x y J : ℕ) := Label x y × Jet J

def interpolation (x y J : ℕ) : BaseRow x y J → Poly ℤ := monomials ℤ (Row x y J)

def primary (M N e L u C D : ℕ) : Probe M N e L u C D → Poly ℤ :=
  firstPoly ℤ (firstRows M N e L u D) (secondRows M N e L u C)

def secondary (M N e L k u J C D : ℕ) : Probe M N e L u C D → Poly ℤ :=
  secondPoly ℤ M (exponent L k u J D) (firstRows M N e L u D) (secondRows M N e L u C)

def difference (M N e L k u J C D : ℕ) : Probe M N e L u C D → Poly ℤ :=
  primary M N e L u C D - secondary M N e L k u J C D

variable {x y M N e L k u J C D : ℕ} (g : Centers x y)

theorem raw_interpolation (J : ℕ) :
    raw g.point (interpolation x y J) J = g.columns J 1 (Row x y J) := by
  funext i a
  exact (g.columns_eq _ i a).symm

theorem raw_primary (M N e L u J C D : ℕ) :
    raw g.point (primary M N e L u C D) J =
      g.S₁ J (firstRows M N e L u D) (secondRows M N e L u C) := by
  funext i a
  exact (g.S₁_eq i a).symm

theorem raw_secondary (M N e L k u J C D : ℕ) :
    raw g.point (secondary M N e L k u J C D) J =
      g.S₂ M (exponent L k u J D) J (firstRows M N e L u D) (secondRows M N e L u C) := by
  funext i a
  exact (g.S₂_eq i a).symm

theorem raw_difference (M N e L k u J C D : ℕ) :
    raw g.point (difference M N e L k u J C D) J =
      (fun i => g.S₁ J (firstRows M N e L u D) (secondRows M N e L u C) i -
        g.S₂ M (exponent L k u J D) J (firstRows M N e L u D) (secondRows M N e L u C) i) := by
  rw [← raw_primary, ← raw_secondary]
  funext i a
  simp only [difference, raw, Pi.sub_apply, map_sub, coeff_sub]

end Singmaster.Rectangle

