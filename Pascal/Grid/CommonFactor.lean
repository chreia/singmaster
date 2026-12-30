module

public import Pascal.Grid.Translate
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Common irreducible factors of translated polynomials

Fix a mark and a target where the common factor vanishes. Label each shift
by its projection onto a normal to their joining line. Two shifted factors
with different labels are relatively prime. Counting the product of one
factor from each label bounds the number of labels by the first degree.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open Finset MvPolynomial
open Singmaster.Affine (Poly)

variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

omit [CharP K p] in
theorem degreeOf_le_of_dvd {f g : Poly K} (hg : g ≠ 0) (hd : f ∣ g) (i : Fin 2) :
    f.degreeOf i ≤ g.degreeOf i := by
  obtain ⟨q,rfl⟩ := hd
  rw [degreeOf_mul_eq (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  exact Nat.le_add_right _ _

omit [CharP K p] in
theorem factor_count {ι : Type*} {S : Finset ι} {f : Poly K}
    (hf : f ≠ 0) (q : ι → Poly K) (hirr : ∀ i ∈ S, Irreducible (q i))
    (hd : ∀ i ∈ S, q i ∣ f) (hpos : ∀ i ∈ S, 0 < (q i).degreeOf 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, q i ∣ q j → i = j) :
    S.card ≤ f.degreeOf 0 := by
  classical
  have hdiv : (∏ i ∈ S, q i) ∣ f := by
    apply Finset.prod_dvd_of_isRelPrime _ hd
    intro i hi j hj hne
    exact (hirr i hi).isRelPrime_iff_not_dvd.mpr (fun h => hne (hsep i hi j hj h))
  have hdeg := degreeOf_le_of_dvd hf hdiv 0
  rw [degreeOf_prod_eq _ _ (fun i hi => (hirr i hi).ne_zero)] at hdeg
  simpa only [sum_const, smul_eq_mul, Nat.mul_one] using
    (Finset.sum_le_sum (f := fun _ => 1) (g := fun i => (q i).degreeOf 0)
      (s := S) hpos).trans hdeg

/-- Projection onto the line normal can only take as many distinct values
as the first degree of the ambient polynomial. -/
theorem fieldValues_card_le_degree [DecidableEq K] {f q : Poly K}
    {M₁ M₂ : ℕ} {x y u v : K}
    (hf : f ≠ 0) (hq : Irreducible q) (hdeg : q.degreeOf 0 + q.degreeOf 1 < p)
    (hd : ∀ z ∈ shiftBox M₁ M₂, q ∣ translate z f)
    (hz : atPoint x y q = 0) (ht : atPoint u v q = 0) (hy : v ≠ y) :
    (fieldValues (v-y) (x-u) M₁ M₂).card ≤ f.degreeOf 0 := by
  let value (z : ℕ × ℕ) : K := (v-y) * z.1 + (x-u) * z.2
  let S := (shiftBox M₁ M₂).image value
  let rep (a : K) : ℕ × ℕ :=
    if ha : a ∈ S then (mem_image.mp ha).choose else (0,0)
  have spec (a : K) (ha : a ∈ S) : rep a ∈ shiftBox M₁ M₂ ∧ value (rep a) = a := by
    dsimp only [rep]
    rw [dite_eq_left ha]
    exact (mem_image.mp ha).choose_spec
  let F (a : K) := shift ((rep a).1 : K) ((rep a).2 : K) q
  apply factor_count (S := S) hf F
  · exact fun _ _ => irreducible_shift hq _ _
  · exact fun a ha => shift_dvd_of_dvd_translate (hd (rep a) (spec a ha).1)
  · exact fun _ _ => degree_shift_pos hq hz ht hy _ _
  · intro a ha b hb hab
    exact (spec a ha).2.symm.trans
      ((same_constant_of_dvd hq hdeg hz ht hab).trans (spec b hb).2)

/-- Finite form of the common-factor obstruction. The argument works over
the ground field or an arbitrary extension of it. -/
theorem nearLine_of_common_factor
    {B M₁ M₂ m n N u v i j : ℕ} {f q : Poly K}
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * M₁) (hf₂ : f.degreeOf 1 ≤ B * M₂)
    (hB : 0 < B) (hM : M₁ ≤ M₂) (hlarge : 250000 * B ≤ M₂) (hm : M₂ ≤ 2 * m)
    (hp : lineThreshold B M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hi : i < M₁) (hj : j < M₂) (hu : u ≤ M₁) (hv : v ≤ M₂)
    (hq : Irreducible q) (hd : ∀ z ∈ shiftBox M₁ M₂, q ∣ translate z f)
    (hz : atPoint (i : K) (j : K) q = 0)
    (ht : atPoint ((n + u : ℕ) : K) ((N + v : ℕ) : K) q = 0) :
    ∃ w, NearLine (2000 * B) m n N w := by
  classical
  have htop := (max_lt_iff.mp hp).2
  have hp₂ : N + M₂ < p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 500 * B by omega)).trans_lt
      ((Nat.le_add_left _ _).trans_lt htop)
  have hy : ((N + v : ℕ) : K) ≠ (j : K) := by
    intro he
    have eq := small_cast_injective (by omega) (by omega) hp₂ he
    omega
  have hd₀ : q ∣ f := by
    simpa only [translate_zero] using hd (0,0) (by simp)
  have hdeg : q.degreeOf 0 + q.degreeOf 1 < p := by
    apply lt_of_le_of_lt _ htop
    apply Nat.add_le_add
    · exact ((degreeOf_le_of_dvd hf hd₀ 0).trans hf₁).trans (Nat.mul_le_mul (by omega) (by omega))
    · exact ((degreeOf_le_of_dvd hf hd₀ 1).trans hf₂).trans (Nat.mul_le_mul (by omega) (by omega))
  have hcount := (fieldValues_card_le_degree hf hq hdeg hd hz ht hy).trans hf₁
  exact nearLine_of_incidence (Or.inl (sub_ne_zero.mpr hy)) hB hM hlarge hm hp
    hcount hn hN hi hj hu hv rfl (by ring)

end Singmaster.Grid
