module

public import Pascal.Products.Height
public import Pascal.Products.Interpolation
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Tactic.Ring

/-!
# Integral normalization of consecutive Hermite data

The complementary product at a node divides the factorial. The same
factorial clears every single inverse difference that enters the local
geometric series. These two normalizations give one denominator for
all nodes, derivative orders and translation parameters.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Products Finset Polynomial

variable {m ν j i : ℕ}

def den (m ν : ℕ) := m.factorial ^ (2*ν)

theorem den_pos (m ν : ℕ) : 0 < den m ν :=
  Nat.pow_pos (Nat.factorial_pos _)

theorem den_coprime {ℓ : ℕ} (hℓ : ℓ.Prime) (hm : m < ℓ) : ℓ.Coprime (den m ν) :=
  (hℓ.coprime_iff_not_dvd.mpr (fun h => hm.not_ge (hℓ.dvd_factorial.mp h))).pow_right _

private theorem natAbs_Q_root (j k : ℕ) :
    (Q (j+1+k) j (j : ℤ)).natAbs = j.factorial * k.factorial := by
  induction k with
  | zero =>
    have he : (range (j+1)).erase j = range j := by
      ext i
      simp [Finset.mem_erase]
      omega
    rw [Nat.add_zero, Q, he, ← P, P_natCast, Nat.descFactorial_self]
    simp
  | succ k ih =>
    have he : Q (j+1+(k+1)) j (j : ℤ) =
        Q (j+1+k) j (j : ℤ) * ((j : ℤ) - (↑(j+1+k) : ℤ)) := by
      rw [Q, Q, ← Nat.add_assoc, Finset.range_add_one, Finset.erase_insert_of_ne (by omega),
        Finset.prod_insert, mul_comm]
      simp
    rw [he, Int.natAbs_mul, ih, Nat.factorial_succ,
      show ((j : ℤ) - (↑(j+1+k) : ℤ)).natAbs = k+1 by omega]
    ring

theorem root_dvd (hj : j < m) : Q m j (j : ℤ) ∣ (m.factorial : ℤ) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, natAbs_Q_root]
  exact (Nat.factorial_mul_factorial_dvd_factorial_add j k).trans
    (Nat.factorial_dvd_factorial (by omega))

theorem difference_dvd (hj : j < m) (hi : i ∈ (range m).erase j) :
    (j : ℤ) - i ∣ (m.factorial : ℤ) :=
  (Finset.dvd_prod_of_mem (fun k : ℕ => (j : ℤ) - k) hi).trans (root_dvd hj)

def normalize (m j : ℕ) : ℤ := (m.factorial : ℤ) / Q m j (j : ℤ)
def slope (m j i : ℕ) : ℤ := (m.factorial : ℤ) / ((j : ℤ) - i)

theorem normalize_mul (hj : j < m) :
    normalize m j * Q m j (j : ℤ) = m.factorial := Int.ediv_mul_cancel (root_dvd hj)

theorem slope_mul (hj : j < m) (hi : i ∈ (range m).erase j) :
    slope m j i * ((j : ℤ) - i) = m.factorial :=
  Int.ediv_mul_cancel (difference_dvd hj hi)

theorem normalize_le (m j : ℕ) : (normalize m j).natAbs ≤ m.factorial :=
  (Int.natAbs_ediv_le_natAbs _ _).trans_eq (Int.natAbs_natCast _)

theorem slope_le (m j i : ℕ) : (slope m j i).natAbs ≤ m.factorial :=
  (Int.natAbs_ediv_le_natAbs _ _).trans_eq (Int.natAbs_natCast _)

end Singmaster.Hermite
