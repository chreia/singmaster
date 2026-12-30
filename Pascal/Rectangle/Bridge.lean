module

public import Pascal.Rectangle.Upper
public import Pascal.Rectangle.Ideal
public import Pascal.Products.System

/-!
# Integral coefficients and the two field descriptions

The integral rectangle is obtained by taking one coefficient after
multiplying the four rows. In any field it is equal both to the
convolution of the original columns and to the corresponding array
of shifted polynomials.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products

variable {K Λ L U : Type*} [Field K] {J : ℕ}

def raw (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (J : ℕ) : Cols ℤ Λ L J :=
  fun i a => (Products.shift (z i.1) (F a)).coeff i.2.val

def integral (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (T : U → Poly ℤ) (J : ℕ) :
    Cuts.Features ℤ Λ (Jet J) L L L U :=
  fun l j a b c d =>
    (Products.shift (z l) ((F a * F b) * (F c * T d))).coeff j.val

def castPoint (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ) (l : Λ) (i : Fin 4) : K :=
  (z l i : K)

def castRow (K : Type*) [Field K] (F : L → Poly ℤ) (a : L) : Poly K :=
  MvPolynomial.map (Int.castRingHom K) (F a)

theorem shift_eq (z : Fin 4 → K) : Products.shift z = Cuts.shift z := by
  unfold Products.shift Cuts.shift
  congr 1
  funext i
  exact add_comm _ _

theorem raw_cast (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (J : ℕ) :
    castMatrix K (raw z F J) = ordinary (castPoint K z) (castRow K F) J := by
  funext i a
  unfold castMatrix raw ordinary castRow
  rw [← shift_eq]
  exact map_coeff_shift (Int.castRingHom K) (w := castPoint K z i.1)
    (z := z i.1) (fun _ => rfl) _ _

theorem degree_cast (K : Type*) [Field K] (F : L → Poly ℤ) (a : L) (i : Fin 4) :
    (castRow K F a).degreeOf i ≤ (F a).degreeOf i := by
  apply degreeOf_le_iff.mpr
  intro u hu
  exact le_degreeOf_of_mem_support i (support_map_subset (Int.castRingHom K) _ hu)

def actual (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (T : U → Poly ℤ)
    (J : ℕ) : Cuts.Features K Λ (Jet J) L L L U :=
  fun l j a b c d => (integral z F T J l j a b c d : K)

theorem actual_features (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ)
    (F : L → Poly ℤ) (T : U → Poly ℤ) (J : ℕ) :
    actual K z F T J = Cuts.features (castPoint K z) (fun j : Jet J => j.val)
      (castRow K F) (castRow K F) (castRow K F) (castRow K T) := by
  funext l j a b c d
  unfold actual integral Cuts.features castRow
  change (Int.castRingHom K) _ = _
  rw [map_coeff_shift (Int.castRingHom K) (w := castPoint K z l)
    (z := z l) (fun _ => rfl), shift_eq]
  simp only [map_mul]

theorem actual_convolution (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ)
    (F : L → Poly ℤ) (T : U → Poly ℤ) (J : ℕ) :
    actual K z F T J =
      convolution (castMatrix K (raw z F J)) (castMatrix K (raw z F J))
        (castMatrix K (raw z F J)) (castMatrix K (raw z T J)) := by
  rw [actual_features, raw_cast, raw_cast, convolution_eq]

theorem actual_upper [Infinite K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ)
    (T : U → Poly ℤ) (J : ℕ) (d : Fin 4 → ℕ)
    (hF : ∀ a j, (F a).degreeOf j ≤ d j) (hT : ∀ a j, (T a).degreeOf j ≤ d j) :
    Nonempty (Decomposition (actual K z F T J) (Cuts.box fun j => 4*d j)) := by
  have hf a j := (degree_cast K F a j).trans (hF a j)
  have ht a j := (degree_cast K T a j).trans (hT a j)
  rw [actual_features]
  exact decompose_degree _ _ _ _ _ _ d hf hf hf ht

theorem actual_slices (K : Type*) [Field K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ)
    (T : U → Poly ℤ) (J : ℕ) (d : Fin 4 → ℕ)
    (hF : ∀ a j, (F a).degreeOf j ≤ d j) (hT : ∀ a j, (T a).degreeOf j ≤ d j) :
    Cuts.Slices (actual K z F T J) (∏ j, (2*d j+1)) (∏ j, (2*d j+1)) (Fintype.card (Jet J)) := by
  have hf a j := (degree_cast K F a j).trans (hF a j)
  have ht a j := (degree_cast K T a j).trans (hT a j)
  have hw : (Cuts.orders (Fin 4) J).card = Fintype.card (Jet J) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ => Cuts.mem_orders)
  rw [actual_features, ← hw]
  exact Cuts.slices_of_degree _ _ _ _ _ _ d _ hf hf hf ht fun j _ hu =>
    Cuts.mem_orders.mpr ((Finsupp.degree_mono hu).trans j.property)

end Singmaster.Rectangle

