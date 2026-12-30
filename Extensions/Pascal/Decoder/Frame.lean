module

public import Pascal.Decoder.Agreement
public import Pascal.Products.Weight

/-!
# Simultaneous expansion of the eight Witt slots

A single frame combines the ordinary variables with one block of Witt
variables. The expansion keeps the joint bound on the two long rows.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Graph Pair Slot MvPolynomial
open Products (scale4 weights4 P)

variable {K R : Type*} [CommRing K] [CommRing R]
variable {m n L A B : ℕ}

structure Frame (K R : Type*) [CommRing K] [CommRing R] (m n L : ℕ) where
  c : Chart R
  w : Jet K →+* R
  u : Fin 4 → R
  div : c.q = P m (u 0)
  constO : ∀ k, c.ord.bound 0 (w (C k))
  constW : ∀ k, c.wit.bound 0 (w (C k))
  base : ∀ j, Base c (weights4 m n L j) (w (X (baseSlot j))) (u j)
  topO : ∀ j, c.ord.bound 0 (w (X (topSlot j)))
  topW : ∀ j, c.wit.bound c.p (w (X (topSlot j)))

namespace Frame

variable (F : Frame K R m n L)

theorem monomial_eight (i : Increment →₀ ℕ) (k : K) :
    F.w (monomial i k) = F.w (C k) *
      (F.w (X (.inl x)) ^ i (.inl x) * F.w (X (.inl y)) ^ i (.inl y) *
       F.w (X (.inr x)) ^ i (.inr x) * F.w (X (.inr y)) ^ i (.inr y)) *
      (F.w (X (.inl z)) ^ i (.inl z) * F.w (X (.inl Slot.w)) ^ i (.inl Slot.w) *
       F.w (X (.inr z)) ^ i (.inr z) * F.w (X (.inr Slot.w)) ^ i (.inr Slot.w)) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _),
    Fintype.prod_sum_type, slot_univ]
  simp
  ac_rfl

theorem row_estimate {p i j : ℕ} (hp : 0 < p) (h : i * n + j * m ≤ A * p * m * n) (L : ℕ) :
    i / p * (n * L) + j / p * (m * L) ≤ A * scale4 m n L := by
  have h₁ := Nat.mul_le_mul_right n (Nat.div_mul_le_self i p)
  have h₂ := Nat.mul_le_mul_right m (Nat.div_mul_le_self j p)
  have hb : i / p * n + j / p * m ≤ A * m * n := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = i / p * p * n + j / p * p * m := by ring
      _ ≤ i * n + j * m := Nat.add_le_add h₁ h₂
      _ ≤ A * m * n * p := h.trans_eq (by ring)
  simpa only [Nat.add_mul, Nat.mul_assoc, scale4] using Nat.mul_le_mul_right L hb

theorem side_estimate {p i : ℕ} (hp : 0 < p) (h : i ≤ B * p) (m n : ℕ) :
    i / p * (m * n) ≤ B * (m * n) := by
  exact Nat.mul_le_mul_right _ (Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self i p).trans h) hp)

/-- Products of positive slots incur no ordinary cost. -/
theorem top_power (j : Fin 4) (r : ℕ) :
    Expand F.c 0 (r * F.c.p) 0 (F.w (X (topSlot j)) ^ r) := by
  simpa using (Expand.of_bounds (F.topO j) (F.topW j)).power r

theorem monomial_expand {f : Jet K} (hp : 0 < F.c.p) (h : Controlled F.c.p m n A B f)
    {i : Increment →₀ ℕ} (hi : i ∈ f.support) (k : K) :
    Expand F.c (A * scale4 m n L + 2 * B * (m * n)) ((4 + 4 * B) * F.c.p) 0
      (F.w (monomial i k)) := by
  have hs (s : Increment) (hx : s ≠ .inl x) (hy : s ≠ .inl y) :
      i s ≤ B * width F.c.p m n s :=
    (monomial_le_degreeOf s hi).trans (Size.side h s hx hy)
  obtain ⟨_, _, hu, hv, hz, hw, hz', hw'⟩ := width_cases F.c.p m n
  have h₁ : i (.inr x) ≤ B * F.c.p := by rw [← hu]; exact hs _ (by decide) (by decide)
  have h₂ : i (.inr y) ≤ B * F.c.p := by rw [← hv]; exact hs _ (by decide) (by decide)
  have htop (s : Increment) (hx : s ≠ .inl x) (hy : s ≠ .inl y)
      (he : width F.c.p m n s = 1) : i s * F.c.p ≤ B * F.c.p :=
    Nat.mul_le_mul_right _ (by simpa only [he, mul_one] using hs s hx hy)
  have ho := row_estimate hp (Size.row h i hi) L
  have hc := Expand.of_bounds (F.constO k) (F.constW k)
  have hb := ((((F.base 0).power (i (.inl x))).times ((F.base 1).power (i (.inl y)))).times
    ((F.base 2).power (i (.inr x)))).times ((F.base 3).power (i (.inr y)))
  have ht := (((F.top_power 0 (i (.inl z))).times (F.top_power 1 (i (.inl Slot.w)))).times
    (F.top_power 2 (i (.inr z)))).times (F.top_power 3 (i (.inr Slot.w)))
  rw [F.monomial_eight]
  refine ((hc.times hb).times ht).mono ?_ ?_ le_rfl
  · have hu' := side_estimate hp h₁ m n
    have hv' := side_estimate hp h₂ m n
    simp only [weights4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Nat.zero_add, Nat.add_zero, Nat.mul_assoc]
    omega
  · have ht₁ := htop _ (by decide) (by decide) hz
    have ht₂ := htop _ (by decide) (by decide) hw
    have ht₃ := htop _ (by decide) (by decide) hz'
    have ht₄ := htop _ (by decide) (by decide) hw'
    have hr (s : Increment) : i s % F.c.p < F.c.p := Nat.mod_lt _ hp
    rw [Nat.add_mul, Nat.mul_assoc 4 B]
    have hr₁ := hr (.inl x)
    have hr₂ := hr (.inl y)
    have hr₃ := hr (.inr x)
    have hr₄ := hr (.inr y)
    omega

theorem expand {f : Jet K} (hp : 0 < F.c.p) (h : Controlled F.c.p m n A B f) :
    Expand F.c (A * scale4 m n L + 2 * B * (m * n)) ((4 + 4 * B) * F.c.p) 0 (F.w f) := by
  rw [← support_sum_monomial_coeff f, map_sum]
  exact Expand.sum fun _ hi => F.monomial_expand hp h hi _

theorem first_product : Expand F.c (scale4 m n L) 0 1 (F.w (q₁ F.c.p m)) := by
  rw [q₁, Products.map_P, map_pow]
  have he : m * weights4 m n L 0 = scale4 m n L := Nat.mul_assoc _ _ _ |>.symm
  rw [← he]
  exact (F.base 0).falling F.div

end Frame
end Singmaster.Decoder
