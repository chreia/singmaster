module

public import Pascal.Transport.Mask

/-!
# Reduction and congruence of integer masks
-/

@[expose] public section

namespace Singmaster.Transport.Mask

/-- Coordinatewise congruence in the integral group. -/
def Congruent (q : ℕ) (g h : Mask) : Prop :=
  g.x ≡ h.x [ZMOD (q : ℤ)] ∧ g.y ≡ h.y [ZMOD (q : ℤ)] ∧ g.z ≡ h.z [ZMOD (q : ℤ)]

variable {g h u v : Mask} {q : ℕ}

@[refl] theorem Congruent.refl (q : ℕ) (g : Mask) : Congruent q g g :=
  ⟨.rfl,.rfl,.rfl⟩

@[symm] theorem Congruent.symm (h₁ : Congruent q g h) : Congruent q h g :=
  ⟨h₁.1.symm,h₁.2.1.symm,h₁.2.2.symm⟩

@[trans] theorem Congruent.trans (h₁ : Congruent q g h) (h₂ : Congruent q h u) :
    Congruent q g u :=
  ⟨h₁.1.trans h₂.1,h₁.2.1.trans h₂.2.1,h₁.2.2.trans h₂.2.2⟩

theorem Congruent.mul (h₁ : Congruent q g h) (h₂ : Congruent q u v) :
    Congruent q (g*u) (h*v) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, (h₁.2.2.add h₂.2.2).add (h₁.1.mul h₂.2.1)⟩

theorem Congruent.inv (h₁ : Congruent q g h) : Congruent q g⁻¹ h⁻¹ :=
  ⟨h₁.1.neg, h₁.2.1.neg, (h₁.1.mul h₁.2.1).sub h₁.2.2⟩

theorem Congruent.axis {t t' : ℤ} (b : Bool) (ht : t ≡ t' [ZMOD (q : ℤ)]) :
    Congruent q (Mask.axis b t) (Mask.axis b t') := by
  cases b
  · exact ⟨ht,.rfl,.rfl⟩
  · exact ⟨.rfl,ht,.rfl⟩

theorem Congruent.central {t t' : ℤ} (ht : t ≡ t' [ZMOD (q : ℤ)]) :
    Congruent q (Mask.central t) (Mask.central t') :=
  ⟨.rfl,.rfl,ht⟩

theorem Congruent.divisible (h₁ : Congruent q g h) :
    (q : ℤ) ∣ (g⁻¹*h).x ∧ (q : ℤ) ∣ (g⁻¹*h).y ∧ (q : ℤ) ∣ (g⁻¹*h).z := by
  have h' := (Congruent.refl q g⁻¹).mul h₁.symm
  rw [inv_mul_cancel] at h'
  exact ⟨Int.modEq_zero_iff_dvd.mp h'.1, Int.modEq_zero_iff_dvd.mp h'.2.1,
    Int.modEq_zero_iff_dvd.mp h'.2.2⟩

/-- Canonical reduction preserves negative residues without a sign choice. -/
def reduce (q : ℕ) (g : Mask) : Mask :=
  ⟨g.x % q, g.y % q, g.z % q⟩

theorem reduce_congruent (q : ℕ) (g : Mask) : Congruent q (reduce q g) g :=
  ⟨Int.mod_modEq _ _, Int.mod_modEq _ _, Int.mod_modEq _ _⟩

theorem reduced_bound (hq : 0 < q) (t : ℤ) : (t % q).natAbs ≤ q := by
  have hlo := Int.emod_nonneg t (show (q : ℤ) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos t (show (0 : ℤ) < q by omega)
  omega

theorem reduce_bounded (hq : 0 < q) (g : Mask) : Bounded q (reduce q g) :=
  ⟨reduced_bound hq _, reduced_bound hq _,
    (reduced_bound hq _).trans (Nat.le_mul_of_pos_right _ hq)⟩

theorem reduce_start (q : ℕ) (g : Mask) (b : Bool) (j : ℤ) :
    Congruent q (reduce q g * axis b j) (g * axis b j) :=
  (reduce_congruent q g).mul (Congruent.refl _ _)

theorem reduce_end (q : ℕ) (g : Mask) (b : Bool) (j t : ℤ) :
    Congruent q (reduce q g * axis b (j+t%q)) (g * axis b (j+t)) :=
  (reduce_congruent q g).mul (Congruent.axis b ((Int.mod_modEq t _).add_left j))

theorem reduce_size (hq : 0 < q) (g : Mask) (b : Bool) {j : ℤ} {r : ℕ}
    (hj : j.natAbs ≤ r) (t : ℤ) :
    Bounded (2*q+r) (reduce q g * axis b (j+t%q)) := by
  have ht := (Int.natAbs_add_le j (t%q)).trans (Nat.add_le_add hj (reduced_bound hq t))
  exact ((reduce_bounded hq g).mul (bounded_axis b ht)).mono (by omega)

end Singmaster.Transport.Mask
