module

public import Pascal.Transport.Cost

/-!
# Common integral denominators for transport

If the individual target denominator divides the helper denominator,
multiply both target numerators by the quotient. This makes the
numerator congruence literal while leaving the rank bounds unchanged.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Matrix

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  {d e q H E : ℕ}

omit [Fintype α] in
theorem scaled_inverse [DecidableEq α] (R : Matrix β α ℤ) (S : Matrix α β ℤ)
    (hi : S * R = ((d : ℤ)^2) • (1 : Matrix α α ℤ)) (hd : d ∣ e) :
    (((e/d : ℕ) : ℤ) • S) * (((e/d : ℕ) : ℤ) • R) =
      ((e : ℤ)^2) • (1 : Matrix α α ℤ) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, hi, smul_smul, smul_smul,
    ← sq, ← mul_pow, ← Nat.cast_mul, Nat.div_mul_cancel hd]

omit [Fintype β] in
theorem scaled_rows {R : Matrix β α ℤ} (h : RowBound R H) (c : ℕ) :
    RowBound ((c : ℤ) • R) (c * H) := by
  intro i
  simp only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast,
    ← Finset.mul_sum]
  exact Nat.mul_le_mul_left c (h i)

omit [Fintype β] in
theorem scaled_error {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup V] [Module K V] (F : Mask → U →ₗ[K] V)
    (A : α → Mask) (B : β → Mask) (R : Matrix β α ℤ) (c : ℤ) :
    error F A B (c • R) ≤ error F A B R := by
  apply Submodule.finrank_mono
  rintro _ ⟨v, rfl⟩
  have he : discrepancy F A B (c • R) v = (c : K) • discrepancy F A B R v := by
    ext i
    simp only [discrepancy_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
      Pi.smul_apply, Finset.smul_sum, mul_smul]
  rw [he]
  exact (discrepancy F A B R).range.smul_mem _ ⟨v, rfl⟩

theorem cancel_den {x y : ℤ} (h : (d : ℤ) * x ≡ (d : ℤ) * y [ZMOD (q : ℤ)])
    (hc : q.Coprime d) : x ≡ y [ZMOD (q : ℤ)] := by
  obtain ⟨z,hz⟩ := Int.mod_coprime hc.symm
  have h' := h.mul_left z
  rw [← mul_assoc, ← mul_assoc, mul_comm z] at h'
  simpa only [one_mul] using ((hz.mul_right x).symm.trans h').trans (hz.mul_right y)

/-- Literal congruence of matrices with integral entries. -/
def Matches (q : ℕ) (R S : Matrix β α ℤ) : Prop :=
  ∀ i j, R i j ≡ S i j [ZMOD (q : ℤ)]

omit [Fintype α] [Fintype β] in
theorem scaled_matches {R S : Matrix β α ℤ} (h : Agree q d e R S)
    (hd : d ∣ e) (hc : q.Coprime d) : Matches q (((e/d : ℕ) : ℤ) • R) S := by
  intro i j
  apply cancel_den _ hc
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
  exact h i j

omit [Fintype α] [Fintype β] in
theorem Matches.refl (q : ℕ) (R : Matrix β α ℤ) : Matches q R R :=
  fun _ _ => .rfl

omit [Fintype α] [Fintype γ] in
theorem Matches.mul {R R' : Matrix β α ℤ} {S S' : Matrix γ β ℤ}
    (hS : Matches q S S') (hR : Matches q R R') : Matches q (S * R) (S' * R') := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Int.ModEq.sum fun k _ => (hS i k).mul (hR k j)

variable [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- Extend the denominator of a layer by the integer quotient. -/
def pad (R : Layer α β d) (hd : d ∣ e) (he : 0 < e) : Layer α β e where
  num := ((e/d : ℕ) : ℤ) • R.num
  back := ((e/d : ℕ) : ℤ) • R.back
  positive := he
  left := scaled_inverse _ _ R.left hd
  right := scaled_inverse _ _ R.right hd

theorem pad_height {R : Layer α β d} (h : R.Height H) (hd : d ∣ e) (he : 0 < e) :
    (pad R hd he).Height (e/d * H) :=
  ⟨(Nat.div_mul_cancel hd).symm.le.trans (Nat.mul_le_mul_left _ h.1),
    scaled_rows h.2.1 _, scaled_rows h.2.2 _⟩

theorem pad_cost {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
    [Module.Finite K U] [AddCommGroup V] [Module K V] {F : Mask → U →ₗ[K] V}
    {A : α → Mask} {B : β → Mask} {R : Layer α β d} (h : Cost F A B R H E)
    (hd : d ∣ e) (he : 0 < e) :
    Cost F A B (pad R hd he) (e/d * H) E :=
  ⟨pad_height h.height hd he, (scaled_error _ _ _ _ _).trans h.forward,
    (scaled_error _ _ _ _ _).trans h.backward⟩

theorem pad_matches {R : Layer α β d} {S : Layer α β e} (h : Layer.Compatible q R S)
    (hd : d ∣ e) (hc : q.Coprime d) :
    Matches q (pad R hd S.positive).num S.num ∧ Matches q (pad R hd S.positive).back S.back :=
  ⟨scaled_matches h.1 hd hc, scaled_matches h.2 hd hc⟩

end Singmaster.Packet

