module

public import Wide.Polarization.Witt.Exchange

/-!
# Universal Witt increments and their coefficient operators
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} {p : ℕ}

@[simp] theorem pick_lo (x : W p K) : pick x false = x.lo := rfl
@[simp] theorem pick_hi (x : W p K) : pick x true = x.hi := rfl

variable [CommRing K]

@[simp] theorem coordinate_lo (i : ι) :
    (coordinate p i : W p (Scalar ι K)).lo = X (i,false) := rfl
@[simp] theorem coordinate_hi (i : ι) :
    (coordinate p i : W p (Scalar ι K)).hi = X (i,true) := rfl

variable [Fact p.Prime] [CharP K p]
  {R S : Type} [CommRing R] [CommRing S] [CharP R p] [CharP S p]

theorem map_comp_apply (f : K →+* R) (g : R →+* S) (a : W p K) :
    W.map (g.comp f) a = W.map g (W.map f a) := rfl

theorem ext_coords {f g : Scalar ι K →+* R}
    (hc : ∀ x : K, f (C x) = g (C x))
    (hx : ∀ i : ι, W.map f (coordinate p i) = W.map g (coordinate p i)) :
    f = g := by
  apply MvPolynomial.ringHom_ext hc
  rintro ⟨i, b⟩
  cases b
  · exact congrArg W.lo (hx i)
  · exact congrArg W.hi (hx i)

@[simp] theorem map_coordinate_constant (i : ι) :
    W.map constantCoeff (coordinate p i : W p (Scalar ι K)) = 0 := by
  ext <;> simp

theorem map_signed [Fintype ι] (f : K →+* R) (A : σ → ι → ℤ)
    (a : ι → W p K) (b : σ) :
    W.map f (signed A a b) = signed A (fun i => W.map f (a i)) b := by
  simp only [signed, map_sum, map_mul, map_intCast]

/-- Substitution of a polynomial family of Witt vectors. -/
def restrictAt (a : ι → W p (Scalar σ K)) : Scalar ι K →+* Scalar σ K :=
  eval₂Hom C (fun j => pick (a j.1) j.2)

omit [Fact p.Prime] [CharP K p] in
@[simp] theorem restrictAt_C (a : ι → W p (Scalar σ K)) (r : K) :
    restrictAt a (C r) = C r := eval₂Hom_C _ _ _

@[simp] theorem restrictAt_coordinate (a : ι → W p (Scalar σ K)) (i : ι) :
    W.map (restrictAt a) (coordinate p i) = a i := by
  ext <;> simp [restrictAt]

@[simp] theorem restrictAt_self :
    restrictAt (coordinate p : ι → W p (Scalar ι K)) = RingHom.id _ := by
  apply ext_coords (p := p) (by simp)
  intro i
  rw [restrictAt_coordinate]
  rfl

@[simp] theorem shift_C (a : ι → W p K) (r : K) :
    shift p a (C r) = C r := eval₂Hom_C _ _ _

@[simp] theorem shift_coordinate (a : ι → W p K) (i : ι) :
    W.map (shift p a) (coordinate p i) = W.map C (a i) + coordinate p i := by
  ext <;> simp only [W.map_lo, W.map_hi, coordinate_lo, coordinate_hi, shift, eval₂Hom_X',
    pick_lo, pick_hi]

/-- Translate by a polynomial Witt vector, with the increments as outer variables. -/
def series (a : ι → W p (Scalar σ K)) : Scalar ι K →+* Scalar σ (Scalar ι K) :=
  eval₂Hom (C.comp C) (fun j =>
    pick (W.map C (coordinate p j.1) + W.map (MvPolynomial.map C) (a j.1)) j.2)

@[simp] theorem series_C (a : ι → W p (Scalar σ K)) (r : K) :
    series a (C r) = C (C r) := eval₂Hom_C _ _ _

@[simp] theorem series_coordinate (a : ι → W p (Scalar σ K)) (i : ι) :
    W.map (series a) (coordinate p i) =
      W.map C (coordinate p i) + W.map (MvPolynomial.map C) (a i) := by
  ext <;> simp only [W.map_lo, W.map_hi, coordinate_lo, coordinate_hi, series,
    eval₂Hom_X', pick_lo, pick_hi]

/-- Take one coefficient of the translated polynomial in the increment variables. -/
def along (a : ι → W p (Scalar σ K)) (e : σ × Bool →₀ ℕ) :
    Module.End K (Scalar ι K) where
  toFun F := (series a F).coeff e
  map_add' F G := by simp
  map_smul' r F := by
    simp only [smul_eq_C_mul, map_mul, series_C, coeff_C_mul,
      RingHom.id_apply]

theorem along_apply (a : ι → W p (Scalar σ K)) (e : σ × Bool →₀ ℕ) (F : Scalar ι K) :
    along a e F = (series a F).coeff e := rfl

@[simp] theorem lift_C (f : K →+* R) (a : W p K) :
    W.map (MvPolynomial.map (σ := ι) f) (W.map C a) = W.map C (W.map f a) := by
  ext <;> simp

theorem lift_lift (f : R →+* S) (g : K →+* R) (k : K →+* S)
    (h : ∀ r : K, f (g r) = k r) (a : W p (Scalar ι K)) :
    W.map (MvPolynomial.map f) (W.map (MvPolynomial.map g) a) =
      W.map (MvPolynomial.map k) a := by
  have : f.comp g = k := RingHom.ext h
  ext <;> simp only [W.map_lo, W.map_hi, map_map, this]

@[simp] theorem origin_lift (a : W p (Scalar σ K)) :
    W.map (MvPolynomial.map (constantCoeff (σ := ι × Bool))) (W.map (MvPolynomial.map C) a) =
      a := by
  rw [lift_lift _ _ (RingHom.id K) (by intro; simp)]
  ext <;> simp [map_id]

@[simp] theorem constantCoeff_along (a : ι → W p (Scalar σ K)) (e : σ × Bool →₀ ℕ)
    (F : Scalar ι K) :
    constantCoeff (along a e F) = (restrictAt a F).coeff e := by
  have hh : (MvPolynomial.map constantCoeff).comp (series a) = restrictAt a := by
    apply ext_coords (p := p) (by simp)
    intro i
    simp only [map_comp_apply, series_coordinate, map_add, lift_C, map_coordinate_constant,
      map_zero, zero_add, origin_lift, restrictAt_coordinate]
  rw [along_apply, ← coeff_map]
  exact congrArg (fun G => G.coeff e) (DFunLike.congr_fun hh F)

end Singmaster.Polarization.Witt

