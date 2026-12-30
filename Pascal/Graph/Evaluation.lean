module

public import Pascal.Graph.UniversalBounds

/-!
# Local evaluation at a small Witt difference

Only the base increment of the second pair is needed. When the positive
difference is zero and the base difference has p-th power zero, its Taylor
formula is exactly the finite sum over d less than p.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Slot MvPolynomial

variable {p m n e d : ℕ} {K R S : Type*} [CommRing K] [CommRing R] [CommRing S]

noncomputable def atRows (φ : K →+* R) (a b : W p R) : Poly K →+* R :=
  eval₂Hom φ (rows a b)

theorem eval_increment_zero (H : Poly R) (t : R) (ht : t^p = 0) :
    eval₂Hom (RingHom.id R) (point 0 t 0 0) H =
      ∑ i ∈ Finset.range p, H.coeff (Finsupp.single y i)*t^i := by
  induction H using MvPolynomial.induction_on' with
  | add f g hf hg =>
    simp [map_add, hf, hg, add_mul, Finset.sum_add_distrib]
  | monomial k a =>
    rw [monomial_eval]
    by_cases hw : k x = 0 ∧ k z = 0 ∧ k w = 0
    · have hk : k = Finsupp.single y (k y) := by
        ext s
        cases s <;> simp [hw.1, hw.2.1, hw.2.2]
      generalize hv : k y = v at *
      rw [hk]
      by_cases h : v < p
      · rw [Finset.sum_eq_single_of_mem v (Finset.mem_range.mpr h)]
        · simp [point, coeff_monomial]
        · intro i _ hi
          simp [coeff_monomial, (Finsupp.single_injective y).eq_iff, Ne.symm hi]
      · have ht' : t^v = 0 := by
          obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
          rw [hr, pow_add, ht, zero_mul]
        apply Eq.trans _ (Finset.sum_eq_zero ?_).symm
        · simp [point, ht']
        · intro i hi
          have hne : v ≠ i := fun e' => h (e' ▸ Finset.mem_range.mp hi)
          simp [coeff_monomial, (Finsupp.single_injective y).eq_iff, hne]
    · apply Eq.trans _ (Finset.sum_eq_zero ?_).symm
      · push Not at hw
        by_cases hx : k x = 0
        · by_cases hz : k z = 0
          · simp [point, zero_pow (hw hx hz)]
          · simp [point, zero_pow hz]
        · simp [point, zero_pow hx]
      · intro i _
        have hne : k ≠ Finsupp.single y i := by
          intro he
          apply hw
          simp [he]
        simp [coeff_monomial, hne]

theorem eval_expansion (p : ℕ) (φ : K →+* R) (u v : Point R) (H : Poly K) :
    eval₂Hom (RingHom.id R) v (expandAt p φ u H) = eval₂Hom φ (Contact.add p u v) H := by
  have he : (eval₂Hom (RingHom.id R) v).comp (expandAt p φ u) =
      eval₂Hom φ (Contact.add p u v) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, expandAt, eval₂Hom_C, RingHom.id_apply]
    · intro s
      cases s <;> simp only [RingHom.comp_apply, expandAt, eval₂Hom_X', eval₂Hom_C,
        RingHom.id_apply, Contact.add, point, Function.comp_apply, map_add, map_carry]
  exact DFunLike.congr_fun he H

theorem at_directional (φ : K →+* R) (G Y : W p R) (H : Poly K) (d : ℕ) :
    atRows φ G Y (directional p d H) =
      (expandAt p φ (rows G (G*Y)) H).coeff (Finsupp.single y d) := by
  rw [directional_eval, map_expand]
  have hφ : (atRows φ G Y).comp C = φ := by
    ext r
    rw [RingHom.comp_apply, atRows, eval₂Hom_C]
  have hu : atRows φ G Y ∘ rows (freeG p) (freeG p * freeY p) = rows G (G*Y) := by
    funext s
    cases s <;> simp only [Function.comp_apply, rows, freeG, freeY, point, W.mul_hi, W.mul_lo,
      atRows, map_mul, map_pow, map_add, eval₂Hom_X']
  rw [hφ,hu]

theorem at_small [Fact p.Prime] [CharP R p] (φ : K →+* R) (G Y D : W p R)
    (hd : Small D) (H : Poly K) :
    atRows φ G (G*Y+D) H =
      ∑ d ∈ Finset.range p, atRows φ G Y (directional p d H) * D.lo^d := by
  have hr : rows G (G*Y+D) =
      Contact.add p (rows G (G*Y)) (point 0 D.lo 0 0) := by
    rw [show point 0 D.lo 0 0 = rows (0 : W p R) D by rw [rows, hd.2]; rfl,
      ← rows_add, add_zero]
  rw [atRows, hr, ← eval_expansion, eval_increment_zero _ _ hd.1]
  exact Finset.sum_congr rfl (fun d _ => by rw [at_directional])

theorem scale_component (φ : K →+* R) (G Y : W p R) (r : R) (H : Poly K) (e : ℕ) :
    atRows φ G (W.teich p r * Y) (component p e H) =
      r^e * atRows φ G Y (component p e H) := by
  rw [component, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have he := (Finset.mem_filter.mp hi).2
  rw [wt₂_cost] at he
  rw [atRows, atRows, monomial_eval, monomial_eval, W.teich_mul, ← he, pow_add, pow_mul]
  simp only [rows, point, mul_pow]
  ring

theorem map_atRows [Fact p.Prime] [CharP R p] [CharP S p] (φ : K →+* R)
    (ψ : R →+* S) (G Y : W p R) (H : Poly K) :
    ψ (atRows φ G Y H) = atRows (ψ.comp φ) (W.map ψ G) (W.map ψ Y) H := by
  rw [atRows, map_eval₂Hom, atRows, ← map_rows]
  rfl

theorem translated_rows [Fact p.Prime] [CharP K p] [CharP R p] (φ : K →+* R)
    (G Y : W p R) (H : Poly K) (j k : ℕ) :
    atRows φ (G - (j : W p R)) (Y - (k : W p R))
      (translate p (rows (j : W p K) (k : W p K)) H) = atRows φ G Y H := by
  rw [atRows, eval_translate, map_rows, map_natCast, map_natCast, ← rows_add,
    add_sub_cancel, add_sub_cancel]
  rfl

end Singmaster.Graph

