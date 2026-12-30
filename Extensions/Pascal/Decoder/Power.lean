module

public import Pascal.Majority.Basic
public import Pascal.Pair.Bounds

/-!
# Powers of the scalar pair
-/

@[expose] public section

namespace Singmaster.Decoder

open Majority Pair Contact

variable {R : Type*} [CommRing R]

/-- Expand the high power around the low representative and retain only
terms containing at most r differences. -/
def amplify (t r : ℕ) (A B : R) : R := trunc (Finset.range t) r (fun _ => A) (fun _ => B)

theorem amplify_dvd (t r : ℕ) (A B : R) :
    (B - A) ^ (r + 1) ∣ B ^ t - amplify t r A B := by
  let U := Finset.range t
  let v (I : Finset ℕ) : R := term U I ((fun _ => B) - (fun _ => A)) (fun _ => A)
  have h : B ^ t = ∑ I ∈ U.powerset, v I := by
    simp only [v, term, ← Finset.prod_add, Pi.sub_apply, sub_add_cancel]
    simp [U]
  have he : amplify t r A B = ∑ I ∈ U.powerset with I.card ≤ r, v I := rfl
  rw [h, he, ← Finset.sum_filter_add_sum_filter_not U.powerset (fun I => I.card ≤ r) v,
    add_sub_cancel_left]
  apply Finset.dvd_sum
  intro I hI
  have hr : r + 1 ≤ I.card := Nat.lt_of_not_ge (Finset.mem_filter.mp hI).2
  simp only [v, term, Pi.sub_apply, Finset.prod_const]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ hr) _

theorem map_amplify {S : Type*} [CommRing S] (φ : R →+* S) {r : ℕ} (t : ℕ) {A B : R}
    (h : (φ B - φ A) ^ (r + 1) = 0) : φ (amplify t r A B) = φ B ^ t := by
  obtain ⟨L, hL⟩ := amplify_dvd t r A B
  have h' := congrArg φ hL
  rw [map_sub, map_pow, map_mul, map_pow, map_sub, h, zero_mul] at h'
  exact (sub_eq_zero.mp h').symm

/-- Both representatives have the same side cutoff. The larger row cutoff
is charged only for the r retained differences. -/
theorem controlled_amplify {K : Type*} [CommRing K] {p m n a b c : ℕ} {A B : Jet K}
    (hA : Controlled p m n a b A) (hB : Controlled p m n c b B) (t r : ℕ) :
    Controlled p m n (t * a + r * c) (t * b) (amplify t r A B) := by
  unfold amplify trunc
  apply Controlled.sum
  intro I hI
  obtain ⟨hi, hr⟩ := Finset.mem_filter.mp hI
  have hs := Finset.mem_powerset.mp hi
  have ht := Finset.card_le_card hs
  rw [Finset.card_range] at ht
  have hd : Controlled p m n (a + c) b (B - A) :=
    (hB.mono (Nat.le_add_left _ _) le_rfl).minus (hA.mono (Nat.le_add_right _ _) le_rfl)
  simp only [term, Pi.sub_apply, Finset.prod_const, Finset.card_sdiff_of_subset hs, Finset.card_range]
  refine ((hd.power _).times (hA.power _)).mono ?_ ?_
  · rw [Nat.mul_add, Nat.sub_mul]
    have h := Nat.mul_le_mul_right c hr
    have h' := Nat.mul_le_mul_right a ht
    omega
  · rw [Nat.sub_mul]
    have h := Nat.mul_le_mul_right b ht
    omega

end Singmaster.Decoder
