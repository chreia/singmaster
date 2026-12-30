module

public import Pascal.Pair.Combine
public import Pascal.Graph.Shifts
public import Pascal.Grid.Transfer

/-!
# Lifting the affine identity and its translated elimination certificates
-/

@[expose] public section

noncomputable section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph Slot MvPolynomial

variable {K : Type*} [Field K] {p m n A B D : ℕ}

/-- Insert the p-th powers of the two row bases into the plane. -/
def rowMap (p : ℕ) : Plane K →+* Jet K :=
  (rename Sum.inl).toRingHom.comp (baseLift p)

@[simp] theorem rowMap_C (p : ℕ) (u : K) : rowMap p (C u) = C u := by
  simp [rowMap, baseLift]

@[simp] theorem rowMap_x (p : ℕ) : rowMap p (X 0 : Plane K) = X (.inl x) ^ p := by
  simp [rowMap]

@[simp] theorem rowMap_y (p : ℕ) : rowMap p (X 1 : Plane K) = X (.inl y) ^ p := by
  simp [rowMap]

@[simp] theorem rowMap_axis_first (p m D : ℕ) :
    rowMap p (Affine.axis K 0 m D) = q₁ p m ^ D := by
  simp [Affine.axis, Products.map_P, q₁]

@[simp] theorem rowMap_axis_second (p n D : ℕ) :
    rowMap p (Affine.axis K 1 n D) = q₂ p n ^ D := by
  simp [Affine.axis, Products.map_P, q₂]

theorem Controlled.insert {f : Poly K} (h : Control p m n B A f) :
    Controlled p m n A B (rename Sum.inl f) := by
  constructor
  · intro i hi
    rw [support_rename_of_injective Sum.inl_injective] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hr := h.rows j hj
    simp only [cost, point, mul_comm n (j x), mul_comm m (j y)] at hr
    simp only [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    omega
  · intro s hx hy
    apply degreeOf_le_iff.mpr
    intro i hi
    rw [support_rename_of_injective Sum.inl_injective] at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    cases s with
    | inr t => simp [Finsupp.mapDomain_of_notMem_range]
    | inl t =>
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      cases t with
      | x => exact (hx rfl).elim
      | y => exact (hy rfl).elim
      | z => rw [(width_cases p m n).2.2.2.2.1, mul_one]; exact (h.supports hj).1
      | w => rw [(width_cases p m n).2.2.2.2.2.1, mul_one]; exact (h.supports hj).2

theorem Controlled.rows {f : Plane K} (p : ℕ)
    (hx : f.degreeOf 0 ≤ A*m) (hy : f.degreeOf 1 ≤ A*n) :
    Controlled p m n (A+A) 0 (rowMap p f) := by
  rw [← support_sum_monomial_coeff f, map_sum]
  apply Controlled.sum
  intro i hi
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [map_mul, map_pow, rowMap_C, rowMap_x, rowMap_y]
  have h₁ := (monomial_le_degreeOf 0 hi).trans hx
  have h₂ := (monomial_le_degreeOf 1 hi).trans hy
  have hb₁ : Controlled p m n A 0 (((X (.inl x) : Jet K)^p)^i 0) := by
    refine (((Size.xBase p m n).power p).power (i 0)).mono ?_ (by simp)
    exact (Nat.mul_le_mul_right _ h₁).trans_eq (by ring)
  have hb₂ : Controlled p m n A 0 (((X (.inl y) : Jet K)^p)^i 1) := by
    refine (((Size.yBase p m n).power p).power (i 1)).mono ?_ (by simp)
    exact (Nat.mul_le_mul_right _ h₂).trans_eq (by ring)
  exact (hb₁.times hb₂).scalar _

private theorem shift_eq (u v : K) : Grid.shift u v = shiftPlane u v := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [shiftPlane]
  · intro i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [shiftPlane, add_comm]

variable [Fact p.Prime]

theorem translated_rows {f : Poly (ZMod p)} (c : Certificate p m n A f) (s : ℕ × ℕ) :
    rowMap p (Grid.translate s c.B) =
      ∑ i ∈ c.S, rename Sum.inl (translate p (backward p s) (c.R i)) *
        rename Sum.inl (translate p (backward p s) (invariantCoeff p i f)) := by
  have he := c.shifted_identity (backward p s)
  simp only [backward_x, backward_y] at he
  simp only [Grid.translate, shift_eq, rowMap, RingHom.comp_apply, he,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sum, map_mul]

end Singmaster.Pair
