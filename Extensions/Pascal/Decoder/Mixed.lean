module

public import Pascal.Decoder.Block

/-!
# Repeated Witt blocks with common ordinary variables

A polynomial in the four ordinary variables has Witt-polynomial
coefficients. Each such coefficient carries a separate filtration
for every block.
-/

@[expose] public section

namespace Singmaster

open Majority Contact MvPolynomial

namespace Majority.Filtration

variable {K σ ι : Type*} [CommRing K]

/-- Bound the degree of every coefficient separately. -/
def coefficients (F : Filtration K) (σ : Type*) : Filtration (MvPolynomial σ K) where
  bound d f := ∀ i, F.bound d (f.coeff i)
  one := by
    classical
    intro i
    rw [coeff_one]
    split
    · exact F.one
    · exact F.zero _
  mono h hd i := F.mono (h i) hd
  plus hf hg i := F.plus (hf i) (hg i)
  minus hf hg i := by rw [coeff_sub]; exact F.minus (hf i) (hg i)
  times hf hg i := by
    classical
    rw [coeff_mul]
    exact F.sum fun j _ => F.times (hf j.1) (hg j.2)

theorem coefficients_C (F : Filtration K) {d : ℕ} {k : K} (hk : F.bound d k) :
    (F.coefficients σ).bound d (C k) := by
  classical
  intro i
  rw [coeff_C]
  split
  · exact hk
  · exact F.zero _

theorem coefficients_X (F : Filtration K) (s : σ) :
    (F.coefficients σ).bound 0 (X s) := by
  classical
  intro i
  rw [coeff_X]
  split
  · exact F.one
  · exact F.zero _

/-- Only the designated block may have positive degree. -/
def single [DecidableEq ι] (G : ι → Filtration K) (j : ι) : Filtration K where
  bound d f := ∀ i, (G i).bound (if j = i then d else 0) f
  one i := by simpa using (G i).one
  mono h hd i := (G i).mono (h i) (by split <;> simp [hd])
  plus hf hg i := (G i).plus (hf i) (hg i)
  minus hf hg i := (G i).minus (hf i) (hg i)
  times hf hg i := (G i).mono ((G i).times (hf i) (hg i)) (by split <;> simp)

end Majority.Filtration

namespace Decoder

abbrev Pool (ι K : Type*) [CommRing K] := MvPolynomial (ι × Increment) K
abbrev Mix (ι K : Type*) [CommRing K] := MvPolynomial (Fin 4) (Pool ι K)

variable {K ι : Type*} [CommRing K]

/-- Inclusion of a single Witt block. -/
noncomputable def place (j : ι) : Jet K →+* Pool ι K :=
  (rename (Prod.mk j)).toRingHom

@[simp] theorem place_C (j : ι) (k : K) : place j (C k) = C k := rename_C _ _

@[simp] theorem place_X (j : ι) (s : Increment) :
    place j (X s : Jet K) = X (j, s) := rename_X _ _

noncomputable def wIn (j : ι) : Jet K →+* Mix ι K := C.comp (place j)

noncomputable def oIn (ι : Type*) : MvPolynomial (Fin 4) K →+* Mix ι K := map C

noncomputable def divisor (ι K : Type*) [CommRing K] (m : ℕ) : Mix ι K := Products.P m (X 0)

noncomputable def diagonalIdeal (K : Type*) [CommRing K] (p : ℕ) (j : ι) :
    Ideal (Mix ι K) :=
  Ideal.span (Set.range fun i : Fin 4 =>
    wIn j (X (baseSlot i) : Jet K) ^ p - X i)

variable [DecidableEq ι]

/-- Only increments in one designated block are counted. -/
def localWeight (p : ℕ) (j : ι) (v : ι × Increment) : ℕ :=
  if v.1 = j then incrementWeight p v.2 else 0

noncomputable def columnDegree (K : Type*) [CommRing K] (p : ℕ) (j : ι) : Filtration (Mix ι K) :=
  (weightFiltration K (localWeight p j)).coefficients (Fin 4)

noncomputable abbrev chart (K : Type*) [CommRing K] (p m n L : ℕ) (j : ι) : Chart (Mix ι K) where
  ord := weightFiltration (Pool ι K) (Products.weights4 m n L)
  wit := Filtration.single (columnDegree K p) j
  I := diagonalIdeal K p j
  p := p
  q := divisor ι K m

theorem chart_wIn (p m n L : ℕ) (j : ι) (s : Increment) :
    (chart K p m n L j).wit.bound (incrementWeight p s) (wIn j (X s)) := by
  intro i
  rw [wIn, RingHom.comp_apply, place_X]
  exact Filtration.coefficients_C _ (weighted_X K (localWeight p i) (j, s))

/-- The frame at a single block constrains its variables separately,
with the other blocks left out of its support. -/
noncomputable abbrev frame (K : Type*) [CommRing K] (p m n L : ℕ) (j : ι) :
    Frame K (Mix ι K) m n L where
  c := chart K p m n L j
  w := wIn j
  u := X
  div := rfl
  constO k := weighted_C _ _
  constW k := by
    intro i
    rw [wIn, RingHom.comp_apply, place_C, ite_self]
    exact Filtration.coefficients_C _ (weighted_C _ _)
  base i := by
    refine ⟨Ideal.subset_span ⟨i,rfl⟩, weighted_C _ _, ?_, weighted_X _ _ _, ?_⟩
    · simpa only [weight_base] using chart_wIn (K := K) p m n L j (baseSlot i)
    · intro l
      rw [ite_self]
      exact Filtration.coefficients_X _ _
  topO i := weighted_C _ _
  topW i := by
    have h := chart_wIn (K := K) p m n L j (topSlot i)
    rw [weight_top] at h
    exact h

end Decoder
end Singmaster
