module

public import Wide.Polarization.Witt.Exchange
public import Wide.Polarization.Witt.Order

/-!
# Applying a linear map to every coefficient of a polynomial
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} [CommRing K]

abbrev Layer (τ ι K : Type) [CommRing K] := MvPolynomial τ (MvPolynomial ι K)

variable (L : MvPolynomial σ K →ₗ[K] MvPolynomial ι K)

/-- The outer variables remain unchanged. -/
def byCoeff : Layer τ σ K →ₗ[K] Layer τ ι K where
  toFun F := .ofCoeff <| F.coeff.mapRange L (map_zero L)
  map_add' F G := by
    ext d
    simp
  map_smul' r F := by
    ext d
    simp

@[simp] theorem coeff_byCoeff (F : Layer τ σ K) (d : τ →₀ ℕ) :
    (byCoeff L F).coeff d = L (F.coeff d) := by
  simp [byCoeff]

theorem byCoeff_one (hl : L 1 = 1) : byCoeff (τ := τ) L 1 = 1 := by
  classical
  ext d
  rw [coeff_byCoeff, coeff_one, coeff_one]
  split <;> simp [hl]

theorem byCoeff_X (j : τ) (F : Layer τ σ K) :
    byCoeff L (X j * F) = X j * byCoeff L F := by
  classical
  ext d
  rw [coeff_byCoeff, coeff_X_mul', coeff_X_mul']
  split <;> simp

theorem byCoeff_C (a : K) (F : Layer τ σ K) :
    byCoeff L (C (C a) * F) = C (C a) * byCoeff L F := by
  ext d
  rw [coeff_byCoeff, coeff_C_mul, coeff_C_mul, coeff_byCoeff, ← smul_eq_C_mul,
    ← smul_eq_C_mul, map_smul]

theorem byCoeff_outer (G : MvPolynomial τ K) (F : Layer τ σ K) :
    byCoeff L (MvPolynomial.map C G * F) =
      MvPolynomial.map C G * byCoeff L F := by
  induction G using MvPolynomial.induction_on generalizing F with
  | C => rw [map_C, byCoeff_C, map_C]
  | add G H hG hH => rw [map_add, map_add, add_mul, map_add, hG, hH, add_mul]
  | mul_X G j hG =>
    rw [map_mul (MvPolynomial.map C), map_mul (MvPolynomial.map C),
      map_X, map_X, mul_assoc, hG, byCoeff_X, mul_assoc]

def turn : Layer ι σ K →ₗ[K] Layer σ ι K where
  toFun := flipVars
  map_add' := map_add _
  map_smul' r F := by
    ext d e
    simp [coeff_flipVars]

theorem turn_apply (F : Layer ι σ K) : turn F = flipVars F := rfl

def byOuter : Layer σ τ K →ₗ[K] Layer ι τ K :=
  turn.comp ((byCoeff L).comp turn)

theorem byOuter_apply (F : Layer σ τ K) :
    byOuter L F = flipVars (byCoeff L (flipVars F)) := rfl

theorem byOuter_one (hl : L 1 = 1) : byOuter (τ := τ) L 1 = 1 := by
  rw [byOuter_apply, map_one, byCoeff_one L hl, map_one]

theorem byOuter_inner (G : MvPolynomial τ K) (F : Layer σ τ K) :
    byOuter L (C G * F) = C G * byOuter L F := by
  rw [byOuter_apply, byOuter_apply, map_mul, flipVars_C, byCoeff_outer, map_mul,
    flipVars_map_C]

end Singmaster.Polarization.Witt

