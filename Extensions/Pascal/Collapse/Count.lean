module

public import Pascal.Contact.Support

/-!
# Dimension count for a single determinant condition

The second summand of the available coefficient space indexes the high
powers directly. This avoids a normal-form division of the source space.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Fintype

abbrev Band (p : ℕ) := (Fin (400*p) × Fin (200*p)) ⊕ Tri (200*p)

def bandIndex {p : ℕ} : Band p → ℕ × ℕ
  | .inl (i,j) => (i,400*p+j.val-i.val)
  | .inr t => (400*p+first t,second t)

theorem band_range {p : ℕ} (b : Band p) :
    400*p ≤ (bandIndex b).1 + (bandIndex b).2 ∧
    (bandIndex b).1 + (bandIndex b).2 < 600*p := by
  rcases b with ⟨i,j⟩|t
  · simp only [bandIndex]
    omega
  · have := triangular t
    simp only [bandIndex]
    omega

theorem band_injective {p : ℕ} : Function.Injective (bandIndex (p := p)) := by
  rintro (⟨i,j⟩|a) (⟨k,l⟩|b) e <;> simp only [bandIndex,Prod.mk.injEq] at e
  · simp only [Sum.inl.injEq,Prod.mk.injEq]
    exact ⟨Fin.ext e.1,Fin.ext (by omega)⟩
  · omega
  · omega
  · exact congrArg Sum.inr (tri_ext (by omega) e.2)

abbrev Vectors (p h : ℕ) :=
  Marks h h × (Grid (200*p) 3000 ⊕ (Band p × Fin 3200 × Fin 3200))

theorem dimension {p h : ℕ} (hp : 0 < p) (hh : 0 < h) :
    card (Grid (601*p*h) 3200) <
      card (Grid (370*p*h) 3200) + card (Vectors p h) := by
  simp only [Vectors, Band, Marks, Grid, card_prod, card_sum, card_fin]
  apply Nat.lt_of_mul_lt_mul_left (a := 2)
  have h₀ := twice_card_tri (601*p*h)
  have h₁ := twice_card_tri (370*p*h)
  have h₂ := twice_card_tri (200*p)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  apply lt_of_lt_of_eq (Nat.lt_add_of_pos_right (show
    0 < p*(k+1)*(111157760000*p*(k+1)+3848000000*k+1482560000) by positivity))
  rw [Nat.mul_add 2, Nat.mul_left_comm 2 (k.succ*k.succ),
    Nat.mul_add 2 (card (Tri (200*p)) * _),
    ← Nat.mul_assoc 2 (card (Tri (601*p*k.succ))), h₀,
    ← Nat.mul_assoc 2 (card (Tri (370*p*k.succ))), h₁,
    ← Nat.mul_assoc 2 (card (Tri (200*p))), h₂,
    ← Nat.mul_assoc 2 (400*p*(200*p) + _), Nat.mul_add 2 (400*p*(200*p)), h₂,
    Nat.succ_eq_add_one]
  ring

end Singmaster.Collapse

