module

public import Pascal.Decoder.Expansion
public import Pascal.Products.Basic
import Mathlib.Tactic.Ring

/-!
# Base variables and falling products in a chart
-/

@[expose] public section

namespace Singmaster

open Majority Products

variable {R : Type*} [CommRing R]

theorem Majority.Filtration.falling (F : Filtration R) {a : ℕ} {x : R}
    (h : F.bound a x) (m : ℕ) : F.bound (m * a) (P m x) := by
  induction m with
  | zero => simpa [P] using F.one
  | succ m ih =>
    rw [P, Finset.prod_range_succ, ← P, Nat.succ_mul]
    exact F.times ih (F.minus h (F.mono (F.nat m) (Nat.zero_le _)))

namespace Decoder

/-- A base variable x and the corresponding ordinary variable u. -/
structure Base (c : Chart R) (a : ℕ) (x u : R) : Prop where
  diag : x ^ c.p - u ∈ c.I
  ox : c.ord.bound 0 x
  wx : c.wit.bound 1 x
  ou : c.ord.bound a u
  wu : c.wit.bound 0 u

namespace Base

variable {c : Chart R} {a : ℕ} {x u : R} (h : Base c a x u)

include h

theorem gap : Expand c a 0 1 (x ^ c.p - u) :=
  Expand.gap h.diag
    (c.ord.minus (c.ord.mono (c.ord.power h.ox c.p) (by simp)) h.ou)
    (c.wit.minus (by simpa using c.wit.power h.wx c.p) (c.wit.mono h.wu (Nat.zero_le _)))

theorem frobenius : Expand c a 0 0 (x ^ c.p) := by
  simpa using (h.gap.mono le_rfl le_rfl (Nat.zero_le _)).plus (Expand.of_bounds h.ou h.wu)

/-- Divide a base exponent into a power of the Frobenius variable and a
remainder. The latter costs only Witt degree. -/
theorem power (e : ℕ) : Expand c (e / c.p * a) (e % c.p) 0 (x ^ e) := by
  have h₁ := (Expand.of_bounds h.ox h.wx).power (e % c.p)
  have h₂ := h.frobenius.power (e / c.p)
  simpa only [Nat.mul_zero, Nat.mul_one, Nat.zero_add, Nat.add_zero, ← pow_mul, ← pow_add,
    Nat.mod_add_div] using h₁.times h₂

theorem difference (m : ℕ) : Expand c (m * a) 0 1 (P m (x ^ c.p) - P m u) := by
  induction m with
  | zero =>
    simp only [P, Finset.range_zero, Finset.prod_empty, sub_self]
    exact .zero
  | succ m ih =>
    have hsub : Expand c a 0 0 (x ^ c.p - m) := by
      have hn := Expand.of_bounds (c.ord.mono (c.ord.minus (c.ord.zero 0) (c.ord.nat m))
        (Nat.zero_le a)) (c.wit.minus (c.wit.zero 0) (c.wit.nat m))
      simpa only [zero_sub, ← sub_eq_add_neg] using h.frobenius.plus hn
    have hu : Expand c (m * a) 0 0 (P m u) :=
      Expand.of_bounds (c.ord.falling h.ou m) (by simpa using c.wit.falling h.wu m)
    have hs (v : R) : P (m + 1) v = P m v * (v - m) := by rw [P, Finset.prod_range_succ]; rfl
    rw [hs, hs, Nat.succ_mul]
    rw [show P m (x ^ c.p) * (x ^ c.p - m) - P m u * (u - m) =
      (P m (x ^ c.p) - P m u) * (x ^ c.p - m) + P m u * (x ^ c.p - u) by ring]
    exact (ih.times hsub).plus (hu.times h.gap)

/-- The zeroth order term retains one full falling product. -/
theorem falling {m : ℕ} (hq : c.q = P m u) :
    Expand c (m * a) 0 1 (P m (x ^ c.p)) := by
  have hu : Expand c (m * a) 0 1 (P m u) := by
    refine .atom ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial, fun l hl => ?_⟩
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
    · exact ⟨P m u, by simp, c.ord.falling h.ou m, by simpa using c.wit.falling h.wu m⟩
    · exact ⟨1, by simp [hq], c.ord.mono c.ord.one (Nat.zero_le _), c.wit.mono c.wit.one
        (Nat.zero_le _)⟩
  simpa using (h.difference m).plus hu

end Base
end Decoder
end Singmaster
