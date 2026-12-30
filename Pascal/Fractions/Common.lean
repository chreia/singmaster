module

public import Pascal.Fractions.Packing
public import Pascal.Fractions.Quotient

/-!
# The product of common large primes

Group common primes according to the reduced fraction of the two
multiples they divide. The spacing bound controls the lengths of
their quotient intervals.
-/

@[expose] public section

namespace Singmaster.Fractions

open Finset

variable {K x y m M B p i j : ℕ}

theorem ratio_bounds (hm : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M)
    (hi : 0 < i) (hp : 0 < p)
    (h₁ : i*p ≤ x) (h₂ : x < i*p + m)
    (h₃ : j*p ≤ y) (h₄ : y < j*p + M) :
    let q := (j : ℚ) / i
    ((y : ℚ) - M)/x ≤ q ∧ q ≤ ((y : ℚ) + 6*M)/x := by
  intro q
  have hv := Nat.mul_pos hi hp
  have hn : 0 < (x : ℚ) := by exact_mod_cast hv.trans_le h₁
  have hc : 0 < (i : ℚ)*p := by exact_mod_cast hv
  have he : q * (i*p : ℚ) = j*p := by
    have hq : (i : ℚ) ≠ 0 := by positivity
    unfold q
    field_simp
  have hq : 0 ≤ q := by unfold q; positivity
  have h6 : q ≤ 6 := by
    apply le_of_mul_le_mul_right _ hc
    rw [he]
    exact_mod_cast (show j*p ≤ 6*(i*p) by omega)
  constructor
  · apply (div_le_iff₀ hn).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by exact_mod_cast h₁ :
      (i : ℚ)*p ≤ x) hq)
    rw [he, sub_le_iff_le_add]
    exact_mod_cast h₄.le
  · apply (le_div_iff₀ hn).mpr
    have hh : (x : ℚ) ≤ i*p+M := by exact_mod_cast (show x ≤ i*p+M by omega)
    refine (mul_le_mul_of_nonneg_left hh hq).trans ?_
    rw [mul_add, he]
    exact add_le_add (by exact_mod_cast h₃) (mul_le_mul_of_nonneg_right h6 (by positivity))

theorem ratio_den_dvd (j i : ℕ) : ((j : ℚ) / i).den ∣ i := by
  have h := Rat.den_dvd j i
  rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, Int.natCast_dvd_natCast] at h
  exact h

theorem common_primes (P : Finset ℕ) (hK : 2 ≤ K) (hm : 0 < m)
    (hx : 2*m ≤ x) (hy : y ≤ 3*x) (hu : m ≤ M) (hb : x ≤ B*m)
    (hscale : x ≤ K*M*m)
    (hw : ∀ p ∈ P, p.Prime ∧ K*M < p ∧
      ∃ i j : ℕ, 0 < i ∧ i*p ≤ x ∧ x < i*p + m ∧
      j*p ≤ y ∧ y < j*p + M ∧ K ≤ ((j : ℚ) / i).den) :
    (∏ p ∈ P, p)^K ≤ (4*B)^(16*m) := by
  have hxp : 0 < x := by omega
  have hkp : 0 < K := by omega
  have hmp := hm.trans_le hu
  have hr := fun p hp => (hw p hp).2.2
  choose! a b hh using hr
  let r : ℕ → ℚ := fun p => (b p : ℚ) / a p
  let F := P.image r
  have hf : ∀ p ∈ P, r p ∈ F := fun p hp => mem_image_of_mem _ hp
  let S := (x : ℚ) / (K*M)
  let L := ((y : ℚ) - M) / x
  let U := ((y : ℚ) + 6*M) / x
  have hrat : ∀ q ∈ F, L ≤ q ∧ q ≤ U ∧ (q.den : ℚ) ≤ S ∧ K ≤ q.den ∧ q.den ≤ m := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hi,h1,h2,h3,h4,hd⟩ := hh p hp
    obtain ⟨hl,hu'⟩ := ratio_bounds hx hy hu hi (hw p hp).1.pos h1 h2 h3 h4
    have hd' : (r p).den ≤ a p := Nat.le_of_dvd hi (ratio_den_dvd _ _)
    have hs : (r p).den * (K*M) ≤ x :=
      (Nat.mul_le_mul hd' (hw p hp).2.1.le).trans h1
    refine ⟨hl,hu',?_,hd,?_⟩
    · apply (le_div_iff₀ (by positivity : 0 < (K : ℚ) * M)).mpr
      exact_mod_cast hs
    · apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hkp hmp)
      rw [mul_comm m]
      exact hs.trans hscale
  have hwidth : (K : ℚ) * (S * (U - L)) ≤ 7 := by
    unfold S U L
    apply le_of_eq
    field_simp
    ring
  have hlen := pack_lengths F hkp hrat hwidth
  have hqr : ∀ q ∈ F, ∏ p ∈ P with r p = q, p ≤ (4*B)^(m/q.den+1) := by
    intro q hq
    refine quotient_product _ q.den_pos (hrat q hq).2.2.2.2 hx hb ?_
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hpr,hl,_⟩ := hw p hp
    obtain ⟨_,hv,hv',_⟩ := hh p hp
    have hd : q.den ∣ a p := he ▸ (show (r p).den ∣ a p from ratio_den_dvd _ _)
    obtain ⟨v,hv₀⟩ := hd
    have ha : a p*p = v*p*q.den := by rw [hv₀]; ac_rfl
    rw [ha] at hv hv'
    exact ⟨hpr, (Nat.mul_le_mul hK hu).trans_lt hl, v*p, hv, hv', dvd_mul_left _ _⟩
  have hall := Finset.prod_le_prod hqr
  rw [prod_fiberwise_of_maps_to hf, prod_pow_eq_pow_sum] at hall
  refine (Nat.pow_le_pow_left hall K).trans ?_
  rw [← pow_mul, mul_comm _ K]
  have hB : 0 < 4 * B := Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_right (hxp.trans_le hb))
  exact Nat.pow_le_pow_right hB hlen

end Singmaster.Fractions

#print axioms Singmaster.Fractions.common_primes
