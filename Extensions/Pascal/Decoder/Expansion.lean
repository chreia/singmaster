module

public import Pascal.Majority.Degree
public import Mathlib.RingTheory.Ideal.Operations

/-!
# Truncating the change from base powers to ordinary variables

An atom of order r belongs to the r-th power of the diagonal ideal.
If n copies of the distinguished factor are present initially, an atom
of order r can lose at most r of these copies. The ordinary and Witt
budgets are imposed on each permitted quotient, before summing.
-/

@[expose] public section

namespace Singmaster

variable {R : Type*} [CommRing R]

namespace Majority.Filtration

variable (F : Filtration R) {a : ℕ} {x : R}

theorem power (h : F.bound a x) (r : ℕ) : F.bound (r * a) (x ^ r) := by
  induction r with
  | zero => simpa using F.one
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul]
    exact F.times ih h

theorem nat (r : ℕ) : F.bound 0 (r : R) := by
  induction r with
  | zero => simpa using F.zero 0
  | succ r ih => simpa only [Nat.cast_succ] using F.plus ih F.one

end Majority.Filtration

namespace Decoder

open Majority

/-- The two filtrations, the diagonal ideal, its Witt cost per order and
the ordinary polynomial whose powers must survive truncation. -/
structure Chart (R : Type*) [CommRing R] where
  ord : Filtration R
  wit : Filtration R
  I : Ideal R
  p : ℕ
  q : R

variable {c : Chart R} {a b n d e m : ℕ} {f g : R}

/-- An order-r term together with bounds after removing the retained divisor. -/
def Atom (c : Chart R) (a b n : ℕ) (f : R) : Prop :=
  ∃ r : ℕ, f ∈ c.I ^ r ∧ ∀ l ≤ n - r,
    ∃ H : R, f = c.q ^ l * H ∧ c.ord.bound a H ∧ c.wit.bound (b + r * c.p) H

namespace Atom

theorem mono (h : Atom c a b n f) (ha : a ≤ d) (hb : b ≤ e) (hn : m ≤ n) :
    Atom c d e m f := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, fun l hl => ?_⟩
  obtain ⟨H, he, h₁, h₂⟩ := h l (by omega)
  exact ⟨H, he, c.ord.mono h₁ ha, c.wit.mono h₂ (by omega)⟩

theorem times (h : Atom c a b n f) (h' : Atom c d e m g) :
    Atom c (a + d) (b + e) (n + m) (f * g) := by
  obtain ⟨r, hr, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  refine ⟨r + s, by rw [pow_add]; exact Ideal.mul_mem_mul hr hs, fun l hl => ?_⟩
  let i := min l (n - r)
  obtain ⟨H, he, h₁, h₂⟩ := h i (min_le_right _ _)
  obtain ⟨K, he', h₁', h₂'⟩ := h' (l - i) (by dsimp [i]; omega)
  refine ⟨H * K, ?_, c.ord.times h₁ h₁', c.wit.mono (c.wit.times h₂ h₂') ?_⟩
  · have hq : c.q ^ l = c.q ^ i * c.q ^ (l - i) := by
      rw [← pow_add, Nat.add_sub_of_le (show i ≤ l from min_le_left _ _)]
    rw [he, he', hq, mul_mul_mul_comm]
  · rw [Nat.add_mul]
    omega

end Atom

/-- A polynomial obtained by summing atoms. -/
inductive Expand (c : Chart R) (a b n : ℕ) : R → Prop where
  | zero : Expand c a b n 0
  | atom {f : R} (h : Atom c a b n f) : Expand c a b n f
  | plus {f g : R} (hf : Expand c a b n f) (hg : Expand c a b n g) :
      Expand c a b n (f + g)

namespace Expand

theorem mono (h : Expand c a b n f) (ha : a ≤ d) (hb : b ≤ e) (hn : m ≤ n) :
    Expand c d e m f := by
  induction h with
  | zero => exact .zero
  | atom hf => exact .atom (hf.mono ha hb hn)
  | plus _ _ hf hg => exact hf.plus hg

theorem times (h : Expand c a b n f) (h' : Expand c d e m g) :
    Expand c (a + d) (b + e) (n + m) (f * g) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | plus _ _ hf hg => rw [add_mul]; exact hf.plus hg
  | atom hf =>
    induction h' with
    | zero => rw [mul_zero]; exact .zero
    | atom hg => exact .atom (hf.times hg)
    | plus _ _ hi hj => rw [mul_add]; exact hi.plus hj

theorem of_bounds (ho : c.ord.bound a f) (hw : c.wit.bound b f) :
    Expand c a b 0 f := by
  refine .atom ⟨0, by rw [pow_zero, Ideal.one_eq_top]; trivial, fun l hl => ?_⟩
  have : l = 0 := by omega
  exact ⟨f, by simp [this], ho, by simpa using hw⟩

theorem gap (h : f ∈ c.I) (ho : c.ord.bound a f) (hw : c.wit.bound c.p f) :
    Expand c a 0 1 f := by
  refine .atom ⟨1, by simpa using h, fun l hl => ?_⟩
  have : l = 0 := by omega
  exact ⟨f, by simp [this], ho, by simpa using hw⟩

theorem one : Expand c 0 0 0 1 := of_bounds c.ord.one c.wit.one

theorem power (h : Expand c a b n f) (r : ℕ) :
    Expand c (r * a) (r * b) (r * n) (f ^ r) := by
  induction r with
  | zero => simpa using (one (c := c))
  | succ r ih =>
    simp only [pow_succ, Nat.succ_mul]
    exact ih.times h

variable {ι : Type*} {S : Finset ι} {F : ι → R}

theorem sum (h : ∀ i ∈ S, Expand c a b n (F i)) : Expand c a b n (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).plus (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {A B : ι → ℕ} (h : ∀ i ∈ S, Expand c (A i) (B i) 0 (F i)) :
    Expand c (∑ i ∈ S, A i) (∑ i ∈ S, B i) 0 (∏ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (one (c := c))
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).times (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- On omitting all terms of order above J the surviving quotient gains
at most Jp in Witt degree, independently of the number of variables. -/
theorem truncate (h : Expand c a b n f) (J : ℕ) :
    ∃ H : R, f - c.q ^ (n - J) * H ∈ c.I ^ (J + 1) ∧
      c.ord.bound a H ∧ c.wit.bound (b + J * c.p) H := by
  induction h with
  | zero => exact ⟨0, by simp, c.ord.zero _, c.wit.zero _⟩
  | atom hf =>
    obtain ⟨r, hr, hf⟩ := hf
    by_cases h : r ≤ J
    · obtain ⟨H, hH, ho, hw⟩ := hf (n - J) (by omega)
      exact ⟨H, by rw [hH, sub_self]; exact Ideal.zero_mem _,
        ho, c.wit.mono hw (Nat.add_le_add_left (Nat.mul_le_mul_right c.p h) _)⟩
    · exact ⟨0, by simpa using Ideal.pow_le_pow_right (show J + 1 ≤ r by omega) hr,
        c.ord.zero _, c.wit.zero _⟩
  | plus _ _ hf hg =>
    obtain ⟨H, hH, ho, hw⟩ := hf
    obtain ⟨K, hK, ho', hw'⟩ := hg
    exact ⟨H + K, by rw [mul_add, add_sub_add_comm]; exact Ideal.add_mem _ hH hK,
      c.ord.plus ho ho', c.wit.plus hw hw'⟩

end Expand
end Decoder
end Singmaster
