module

public import Pascal.Products.Hermite

/-!
# Ordinary interpolation at independent shifts

The nodes in a single coordinate may be arbitrary distinct field elements.
The resulting selector at a chosen node is one to order J there and zero
to order J at each other node.
-/

@[expose] public section

namespace Singmaster.Products

open Polynomial Finset

variable {ι K : Type*} [Fintype ι] [Nonempty ι] [Field K] {a J : ℕ}

/-- Interpolate prescribed residue classes modulo the a-th powers of the linear factors. -/
theorem exists_hermite {z : ι → K} (hz : Function.Injective z) (ha : 0 < a)
    (r : ι → K[X]) :
    ∃ f : K[X], f.natDegree < Fintype.card ι * a ∧
      ∀ i, (X - C (z i))^a ∣ f - r i := by
  classical
  let m : ι → K[X] := fun i => (X - C (z i))^a
  let G : ι → K[X] := fun i => ∏ j ∈ Finset.univ.erase i, m j
  let H : K[X] := ∏ i, m i
  have hmonic (i : ι) : (m i).Monic := (monic_X_sub_C _).pow _
  have hm : H.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => hmonic i)
  have hd : H.natDegree = Fintype.card ι * a := by
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun i _ => hmonic i)]
    simp [m, natDegree_pow]
  have hne : H ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    exact (Nat.mul_pos Fintype.card_pos ha).ne hd
  have hcop (i : ι) : IsCoprime (G i) (m i) := by
    apply IsCoprime.prod_left
    intro j hj
    exact (isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (hz.ne (Finset.mem_erase.mp hj).1)).isUnit).pow
  have hinv (i : ι) : ∃ u : K[X], m i ∣ u * G i - 1 := by
    obtain ⟨u, v, huv⟩ := hcop i
    refine ⟨u, ?_⟩
    rw [← huv, sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  choose u hu using hinv
  let S := fun i => r i * (u i * G i)
  let T := ∑ i, S i
  have hT (i : ι) : m i ∣ T - r i := by
    unfold T
    rw [← Finset.sum_erase_add _ S (Finset.mem_univ i), add_sub_assoc]
    refine dvd_add (Finset.dvd_sum ?_) ?_
    · intro j hj
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj).1.symm, Finset.mem_univ i⟩)) _) _
    · have e : S i - r i = r i * (u i * G i - 1) := by rw [mul_sub, mul_one]
      rw [e]
      exact dvd_mul_of_dvd_right (hu i) _
  refine ⟨T %ₘ H, hd ▸ natDegree_modByMonic_lt T hm hne, ?_⟩
  intro i
  change m i ∣ T %ₘ H - r i
  rw [modByMonic_eq_sub_mul_div, sub_right_comm]
  exact dvd_sub (hT i) (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _)

/-- The ordinary Taylor polynomial at x, without truncation. -/
noncomputable def translate {R : Type*} [CommRing R] (x : R) : R[X] →+* R[X] :=
  Polynomial.compRingHom (X + C x)

theorem translate_apply {R : Type*} [CommRing R] (x : R) (f : R[X]) :
    translate x f = f.comp (X + C x) := rfl

theorem translate_X_sub_C {R : Type*} [CommRing R] (x : R) :
    translate x (X - C x) = X := by
  rw [translate_apply, sub_comp, X_comp, C_comp, add_sub_cancel_right]

theorem translate_comp_sub {R : Type*} [CommRing R] (x : R) (f : R[X]) :
    translate x (f.comp (X - C x)) = f := by
  rw [translate_apply, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X]

/-- Arbitrary univariate Taylor data through order J can be prescribed at all nodes. -/
theorem exists_taylor {z : ι → K} (hz : Function.Injective z) (J : ℕ) (r : ι → K[X]) :
    ∃ f : K[X], f.natDegree < Fintype.card ι * (J+1) ∧
      ∀ i k, k ≤ J → (translate (z i) f).coeff k = (r i).coeff k := by
  obtain ⟨f, hd, hf⟩ := exists_hermite hz (Nat.succ_pos J)
    (fun i => (r i).comp (X - C (z i)))
  refine ⟨f, hd, ?_⟩
  intro i k hk
  have he := map_dvd (translate (z i)) (hf i)
  rw [map_pow, translate_X_sub_C, map_sub, translate_comp_sub] at he
  have hzero := Polynomial.X_pow_dvd_iff.mp he k (Nat.lt_succ_of_le hk)
  rw [coeff_sub] at hzero
  exact sub_eq_zero.mp hzero

/-- A single prescribed Taylor coefficient in the cardinal basis. -/
theorem exists_taylor_selector [DecidableEq ι] {z : ι → K} (hz : Function.Injective z)
    (J : ℕ) (i : ι) (d : ℕ) :
    ∃ f : K[X], f.natDegree < Fintype.card ι * (J+1) ∧
      ∀ j k, k ≤ J →
        (translate (z j) f).coeff k = if j = i ∧ d = k then 1 else 0 := by
  obtain ⟨f, hd, hf⟩ := exists_taylor hz J (fun j => if j = i then X^d else 0)
  refine ⟨f, hd, ?_⟩
  intro j k hk
  rw [hf j k hk]
  by_cases he : j = i
  · simp [he, coeff_X_pow, eq_comm]
  · simp [he]

end Singmaster.Products
