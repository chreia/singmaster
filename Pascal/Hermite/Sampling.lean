module

public import Pascal.Hermite.Cardinal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Block

/-!
# Ordinary Hermite sampling over the integers and over a field
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Polynomial

abbrev Index (m ν : ℕ) := Fin m × Fin ν

variable {m ν : ℕ}

section Ring

variable {R : Type*} [CommRing R]

theorem translate_add (x y : R) (f : R[X]) :
    translate x (translate y f) = translate (x+y) f := by
  simp only [translate_apply, comp_assoc, add_comp, X_comp, C_comp, map_add, add_assoc]

@[simp] theorem translate_zero (f : R[X]) : translate 0 f = f := by
  simp [translate_apply]

@[simp] theorem translate_const (x a : R) : translate x (C a) = C a := by
  rw [translate_apply, C_comp]

theorem map_translate {S : Type*} [CommRing S] (φ : R →+* S) (x : R) (f : R[X]) :
    (translate x f).map φ = translate (φ x) (f.map φ) := by
  simp only [translate_apply, Polynomial.map_comp, Polynomial.map_add, map_C, map_X]

def sample (t : R) (j : Index m ν) (f : R[X]) : R :=
  (translate ((j.1.val : R)+t) f).coeff j.2.val

theorem sample_shift (x y : R) (j : Index m ν) (f : R[X]) :
    sample x j (translate y f) = sample (x+y) j f := by
  simp only [sample, translate_add, add_assoc]

theorem cast_sample (t : ℤ) (j : Index m ν) (f : ℤ[X]) :
    (↑(sample t j f) : R) = sample (t : R) j (f.map (Int.castRingHom R)) := by
  unfold sample
  change (Int.castRingHom R) _ = _
  rw [← coeff_map, map_translate, map_add, map_natCast]
  rfl

def col (R : Type*) [CommRing R] (i : Index m ν) : R[X] :=
  (cardinal m ν i.1.val i.2.val).map (Int.castRingHom R)

def num (m ν : ℕ) (t : ℤ) : Matrix (Index m ν) (Index m ν) ℤ :=
  Matrix.of fun j i => sample t j (cardinal m ν i.1.val i.2.val)

theorem cast_num (t : ℤ) (j i : Index m ν) :
    (num m ν t j i : R) = sample (t : R) j (col R i) := cast_sample _ _ _

theorem num_zero (m ν : ℕ) :
    num m ν 0 = (den m ν : ℤ) • (1 : Matrix (Index m ν) (Index m ν) ℤ) := by
  ext j i
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [num, Matrix.of_apply, sample, add_zero,
    cardinal_spec i.1.isLt j.1.isLt j.2.isLt]
  simp [Prod.ext_iff, Fin.ext_iff]

theorem sample_col (j i : Index m ν) :
    sample 0 j (col R i) = if j = i then (den m ν : R) else 0 := by
  simpa [num_zero, Matrix.one_apply] using (cast_num (R := R) 0 j i).symm

theorem num_congruent {t t' q : ℤ} (ht : t ≡ t' [ZMOD q]) (j i : Index m ν) :
    num m ν t j i ≡ num m ν t' j i [ZMOD q] := by
  rw [← Int.modEq_natAbs, ← ZMod.intCast_eq_intCast_iff] at ht ⊢
  rw [cast_num, cast_num, ht]

theorem degree_col (i : Index m ν) : (col R i).natDegree < m*ν :=
  natDegree_map_le.trans_lt (degree_cardinal i.1.isLt (Nat.zero_lt_of_lt i.2.isLt) i.2.val)

theorem sample_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (t : R) (j : Index m ν) :
    sample t j (∑ i ∈ s, f i) = ∑ i ∈ s, sample t j (f i) := by
  rw [sample, map_sum, finsetSum_coeff]
  rfl

theorem sample_mul_C (c t : R) (j : Index m ν) (f : R[X]) :
    sample t j (C c*f) = c * sample t j f := by
  rw [sample, map_mul, translate_const, coeff_C_mul]
  rfl

end Ring

section Field

variable {K : Type*} [Field K]

/-- On consecutive distinct nodes the samples determine every polynomial
of degree below their number. -/
theorem sample_injective (hinj : ∀ i < m, ∀ j < m, (i : K) = j → i = j)
    {f g : K[X]} (hf : f.natDegree < m*ν) (hg : g.natDegree < m*ν)
    (he : ∀ i : Index m ν, sample 0 i f = sample 0 i g) : f = g := by
  have hdiv : P m (X : K[X]) ^ ν ∣ f-g := by
    apply prod_dvd_of_linear_dvd hinj
    intro i hi
    have h₀ : X ^ ν ∣ translate (i : K) (f-g) := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [map_sub, coeff_sub]
      apply sub_eq_zero.mpr
      simpa only [sample, add_zero] using
        he (⟨i,Finset.mem_range.mp hi⟩,⟨k,hk⟩)
    have h' := map_dvd (translate (-(i : K))) h₀
    rw [map_pow, translate_add, neg_add_cancel, translate_zero,
      translate_apply, X_comp, map_neg, ← sub_eq_add_neg, C_eq_natCast] at h'
    exact h'
  by_contra hne
  have hlow := natDegree_le_of_dvd hdiv (sub_ne_zero.mpr hne)
  rw [natDegree_pow, natDegree_P, mul_comm] at hlow
  exact (hlow.trans (natDegree_sub_le f g)).not_gt (max_lt hf hg)

theorem reconstruct (hinj : ∀ i < m, ∀ j < m, (i : K) = j → i = j)
    {f : K[X]} (hf : f.natDegree < m*ν) :
    ∑ i : Index m ν, C (sample 0 i f) * col K i = C (den m ν : K) * f := by
  have hpos : 0 < m*ν := Nat.zero_lt_of_lt hf
  refine sample_injective (ν := ν) hinj ?_ ((natDegree_C_mul_le _ _).trans_lt hf) ?_
  · apply Nat.lt_of_le_pred hpos
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (degree_col i))
  · intro j
    rw [sample_sum, sample_mul_C]
    simp only [sample_mul_C, sample_col]
    simp [mul_comm]

theorem transport_sample (hinj : ∀ i < m, ∀ j < m, (i : K) = j → i = j)
    {f : K[X]} (hf : f.natDegree < m*ν) (t : ℤ) (j : Index m ν) :
    ∑ i : Index m ν, (num m ν t j i : K) * sample 0 i f =
      (den m ν : K) * sample (t : K) j f := by
  have he := congrArg (sample (t : K) j) (reconstruct hinj hf)
  rw [sample_sum, sample_mul_C] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [sample_mul_C, cast_num, mul_comm]

theorem degree_translate (x : K) (f : K[X]) :
    (translate x f).natDegree ≤ f.natDegree := by
  rw [translate_apply]
  exact natDegree_comp_le.trans_eq (by rw [natDegree_X_add_C, mul_one])

end Field

/-- Translating twice adds the shifts. The second numerator contributes
one extra common denominator. -/
theorem num_mul (m ν : ℕ) (s t : ℤ) :
    num m ν s * num m ν t = (den m ν : ℤ) • num m ν (s+t) := by
  ext j i
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, cast_num, Int.cast_add]
  have hi : ∀ i < m, ∀ j < m, (i : ℚ) = j → i = j := fun _ _ _ _ h => Nat.cast_injective h
  have hd := (degree_translate (t : ℚ) (col ℚ i)).trans_lt (degree_col i)
  have he := transport_sample hi hd s j
  rw [sample_shift] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro k _
  rw [Int.cast_mul, cast_num t, sample_shift, zero_add]

theorem num_neg_mul (m ν : ℕ) (t : ℤ) :
    num m ν (-t) * num m ν t =
      ((den m ν : ℤ)^2) • (1 : Matrix (Index m ν) (Index m ν) ℤ) := by
  rw [num_mul, neg_add_cancel, num_zero, smul_smul, sq]

theorem num_mul_neg (m ν : ℕ) (t : ℤ) :
    num m ν t * num m ν (-t) =
      ((den m ν : ℤ)^2) • (1 : Matrix (Index m ν) (Index m ν) ℤ) := by
  rw [num_mul, add_neg_cancel, num_zero, smul_smul, sq]

end Singmaster.Hermite
