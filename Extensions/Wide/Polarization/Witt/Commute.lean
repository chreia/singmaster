module

public import Wide.Polarization.Witt.Series

/-!
# Commutation and restriction of invariant coefficient operators
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} [CommRing K] {p : ℕ} [Fact p.Prime] [CharP K p]

@[simp] theorem series_lift (a : ι → W p (Scalar σ K)) (b : W p (Scalar τ K)) :
    W.map (MvPolynomial.map (series a)) (W.map (MvPolynomial.map C) b) =
      W.map (MvPolynomial.map C) (W.map (MvPolynomial.map C) b) := by
  rw [lift_lift _ _ (C.comp C) (fun _ => series_C a _),
    lift_lift _ _ (C.comp C) (fun _ => rfl)]

@[simp] theorem flip_C (x : W p (Scalar σ K)) :
    W.map (flipVars (ι := ι × Bool)) (W.map C x) =
      W.map (MvPolynomial.map C) x := by
  ext <;> simp

@[simp] theorem flip_lift (x : W p (Scalar ι K)) :
    W.map (flipVars (σ := σ × Bool)) (W.map (MvPolynomial.map C) x) =
      W.map C x := by
  ext <;> simp

theorem series_comm (a : ι → W p (Scalar σ K)) (b : ι → W p (Scalar τ K)) :
    flipVars.comp ((MvPolynomial.map (series b)).comp (series a)) =
      (MvPolynomial.map (series a)).comp (series b) := by
  apply ext_coords (p := p) (by simp)
  intro i
  simp only [map_comp_apply, series_coordinate, map_add, lift_C, series_lift, flip_C,
    flip_lift]
  exact add_right_comm _ _ _

theorem along_comm (a : ι → W p (Scalar σ K)) (b : ι → W p (Scalar τ K))
    (d : σ × Bool →₀ ℕ) (e : τ × Bool →₀ ℕ) (F : Scalar ι K) :
    along a d (along b e F) = along b e (along a d F) := by
  have h := congrArg (fun G => (G.coeff e).coeff d) (DFunLike.congr_fun (series_comm a b) F)
  simpa only [RingHom.comp_apply, coeff_flipVars, coeff_map, along_apply] using h.symm

theorem along_shift (a : ι → W p (Scalar σ K)) (u : ι → W p K)
    (d : σ × Bool →₀ ℕ) (F : Scalar ι K) :
    along a d (shift p u F) = shift p u (along a d F) := by
  have hh : (series a).comp (shift p u) = (MvPolynomial.map (shift p u)).comp (series a) := by
    apply ext_coords (p := p) (by simp)
    intro i
    have hc : W.map (series a) (W.map C (u i)) =
        W.map C (W.map C (u i)) := by ext <;> simp
    simp only [map_comp_apply, shift_coordinate, map_add, hc, series_coordinate, lift_C,
      lift_lift (shift p u) C C (shift_C u), add_assoc]
  simp only [along_apply, ← coeff_map, ← RingHom.comp_apply, hh]

abbrev diff (p : ℕ) [Fact p.Prime] [CharP K p] (e : ι × Bool →₀ ℕ) :
    Module.End K (Scalar ι K) := along (coordinate p) e

@[simp] theorem constantCoeff_diff (d : ι × Bool →₀ ℕ) (F : Scalar ι K) :
    constantCoeff (diff p d F) = F.coeff d := by
  simp only [diff, constantCoeff_along, restrictAt_self, RingHom.id_apply]

variable [Fintype ι] (A : σ → ι → ℤ)

theorem signed_add (a b : ι → W p K) (j : σ) :
    signed A (fun i => a i + b i) j = signed A a j + signed A b j := by
  simp only [signed, mul_add, Finset.sum_add_distrib]

abbrev code (A : σ → ι → ℤ) (p : ℕ) [Fact p.Prime] [CharP K p] :
    σ → W p (Scalar ι K) := signed A (coordinate p)

theorem diff_restrict (e : ι × Bool →₀ ℕ) (F : Scalar σ K) :
    diff p e (restrictAt (code (K := K) A p) F) =
      restrictAt (code (K := K) A p) (along (code (K := K) A p) e F) := by
  have hh : (series (coordinate p)).comp (restrictAt (code (K := K) A p)) =
      (MvPolynomial.map (restrictAt (code (K := K) A p))).comp (series (code (K := K) A p)) := by
    apply ext_coords (p := p) (by simp)
    intro i
    simp only [map_comp_apply, restrictAt_coordinate, series_coordinate, map_add, lift_C,
      lift_lift (restrictAt (code (K := K) A p)) C C (restrictAt_C _)]
    simp only [code, map_signed, series_coordinate, signed_add]
  simp only [diff, along_apply, ← coeff_map, ← RingHom.comp_apply, hh]

@[simp] theorem constantCoeff_restrict (F : Scalar σ K) :
    constantCoeff (restrictAt (code A p) F) = constantCoeff F := by
  have hh : constantCoeff.comp (restrictAt (code (K := K) A p)) = constantCoeff := by
    apply ext_coords (p := p) (by simp)
    intro i
    simp only [map_comp_apply, restrictAt_coordinate, code, map_signed,
      map_coordinate_constant]
    simp [signed]
  exact DFunLike.congr_fun hh F

theorem constantCoeff_shift_restrict (x : ι → W p K) (F : Scalar σ K) :
    constantCoeff (shift p x (restrictAt (code A p) F)) =
      constantCoeff (shift p (signed A x) F) := by
  have hc (y : W p K) : W.map constantCoeff (W.map (C (σ := ι × Bool)) y) = y := by
    ext <;> simp
  have hd (y : W p K) : W.map constantCoeff (W.map (C (σ := σ × Bool)) y) = y := by
    ext <;> simp
  have hh : (constantCoeff.comp (shift p x)).comp (restrictAt (code A p)) =
      constantCoeff.comp (shift p (signed A x)) := by
    apply ext_coords (p := p) (by simp)
    intro i
    simp only [map_comp_apply, restrictAt_coordinate, shift_coordinate, map_add, hd,
      map_coordinate_constant, add_zero]
    simp only [code, map_signed, shift_coordinate, map_add, hc, map_coordinate_constant,
      add_zero]
  exact DFunLike.congr_fun hh F

end Singmaster.Polarization.Witt

