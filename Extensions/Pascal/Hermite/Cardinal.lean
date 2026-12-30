module

public import Pascal.Hermite.Series

/-!
# One integral polynomial for each Hermite column

In the coordinate X=j+m! Y the local inverse has integral coefficients.
Returning to the original variable costs just one further power of m!
per retained Taylor order.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Finset Polynomial

variable {m ν j h k : ℕ}

def lower (m ν : ℕ) (w : ℤ[X]) : ℤ[X] :=
  ∑ k ∈ range ν, C (w.coeff k * (m.factorial : ℤ)^(ν-k)) * X^k

theorem coeff_lower (m : ℕ) (w : ℤ[X]) (hk : k < ν) :
    (lower m ν w).coeff k = w.coeff k * (m.factorial : ℤ)^(ν-k) := by
  simp only [lower, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  simp [hk]

theorem lower_spec (m ν : ℕ) (w : ℤ[X]) :
    Agree ν (scale (m.factorial : ℤ) (lower m ν w)) (C (m.factorial : ℤ)^ν * w) := by
  apply Agree.of_coeff
  intro k hk
  rw [coeff_scale, coeff_lower m w hk, mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le,
    ← map_pow, coeff_C_mul, mul_comm]

def nodal (m j : ℕ) : ℤ[X] := C (normalize m j) * Q m j X

private theorem scaled_factor (hj : j < m) {i : ℕ} (hi : i ∈ (range m).erase j) :
    C (m.factorial : ℤ)*X + C (j : ℤ) - (i : ℤ[X]) =
      C ((j : ℤ)-i) * (1+C (slope m j i)*X) := by
  rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_comm ((j : ℤ)-i), slope_mul hj hi,
    map_sub, C_eq_natCast, C_eq_natCast]
  rw [C_eq_natCast]
  ring

theorem nodal_spec (hj : j < m) :
    scale (m.factorial : ℤ) (translate (j : ℤ) (nodal m j)) =
      C (m.factorial : ℤ) * direct m j := by
  have h : Q m j (C (m.factorial : ℤ)*X+C (j : ℤ)) =
      C (Q m j (j : ℤ)) * direct m j := by
    rw [Q, Q, direct, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => scaled_factor hj hi
  rw [nodal, map_mul, map_Q, translate_apply, C_comp, translate_apply, X_comp, map_mul,
    scale_C, map_Q, map_add, scale_X, scale_C, h, ← mul_assoc, ← map_mul, normalize_mul hj]

def localData (m j ν h : ℕ) : ℤ[X] :=
  (C (m.factorial : ℤ)*X)^h * inverse m j ν

def cardinal (m ν j h : ℕ) : ℤ[X] :=
  nodal m j ^ ν * (lower m ν (localData m j ν h)).comp (X - C (j : ℤ))

theorem cardinal_at (hj : j < m) (ν h : ℕ) :
    Agree ν (translate (j : ℤ) (cardinal m ν j h)) (C (den m ν : ℤ) * X^h) := by
  have hM : (m.factorial : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.factorial_pos m).ne'
  apply Agree.of_scale hM
  rw [cardinal, map_mul, map_pow, translate_comp_sub, map_mul, map_pow, nodal_spec hj,
    map_mul, scale_C, map_pow, scale_X]
  refine ((Agree.refl _ _).times (lower_spec m ν (localData m j ν h))).trans ?_
  have hi := inverse_spec m j ν
  let Z : ℤ[X] := C (den m ν : ℤ) * (C (m.factorial : ℤ)*X)^h
  have he : (C (m.factorial : ℤ) * direct m j)^ν *
      (C (m.factorial : ℤ)^ν * localData m j ν h) =
      Z * (direct m j^ν * inverse m j ν) := by
    unfold Z den localData
    rw [mul_pow, Nat.cast_pow, map_pow, two_mul, pow_add]
    ring
  rw [he]
  exact (Agree.refl _ Z).times hi |>.trans (by rw [mul_one]; exact Agree.refl _ _)

theorem cardinal_off {i : ℕ} (hi : i < m) (hne : i ≠ j) (ν h : ℕ) :
    X^ν ∣ translate (i : ℤ) (cardinal m ν j h) := by
  have hdiv : X - C (i : ℤ) ∣ nodal m j := by
    rw [nodal, C_eq_natCast]
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun l : ℕ => X - (l : ℤ[X]))
        (Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hi⟩)) _
  have h' := map_dvd (translate (i : ℤ)) hdiv
  rw [translate_X_sub_C] at h'
  rw [cardinal, map_mul, map_pow]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h' _) _

theorem cardinal_spec {i : ℕ} (hj : j < m) (hi : i < m) (hk : k < ν) (h : ℕ) :
    (translate (i : ℤ) (cardinal m ν j h)).coeff k =
      if i = j ∧ k = h then (den m ν : ℤ) else 0 := by
  by_cases he : i = j
  · subst i
    rw [(cardinal_at hj ν h).coeff_eq hk, coeff_C_mul, coeff_X_pow]
    simp
  rw [X_pow_dvd_iff.mp (cardinal_off hi he ν h) k hk, ite_eq_right (fun hh => he hh.1)]

theorem degree_lower (m ν : ℕ) (w : ℤ[X]) : (lower m ν w).natDegree ≤ ν-1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [C_mul_X_pow_eq_monomial]
  exact (natDegree_monomial_le _).trans (Nat.le_sub_one_of_lt (Finset.mem_range.mp hk))

theorem degree_cardinal (hj : j < m) (hν : 0 < ν) (h : ℕ) :
    (cardinal m ν j h).natDegree < m*ν := by
  have h₁ : (nodal m j).natDegree ≤ m-1 := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_Q ℤ hj]
  have h₂ := degree_lower m ν (localData m j ν h)
  rw [cardinal]
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow, natDegree_comp, natDegree_X_sub_C, mul_one]
  have hk := Nat.mul_le_mul_left ν h₁
  have he : ν*(m-1)+ν = m*ν := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega), mul_comm]
  omega

end Singmaster.Hermite
