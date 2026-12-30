module

public import Pascal.Elimination.Determinant

/-!
# Quadratic degree cost for elimination in the positive slots
-/

@[expose] public section

namespace Singmaster.Contact.Elimination

open Slot MvPolynomial

variable {K : Type*} [CommRing K] [IsDomain K] {p m n A d : ℕ}
    {f : Poly K} [Fact p.Prime] [CharP K p]

/-- Simultaneously remove the positive slots and reduce the base
exponents to multiples of the characteristic. -/
theorem compressed_reduce (hp : (d+1)*(d+1) ≤ p) (hf : f ≠ 0) (h : Control p m n d A f) :
    ∃ v, v ≠ 0 ∧ Control p m n 0 (A*((d+1)*(d+1))) v ∧
      Combination p m n (A*((d+1)*(d+1))) (3*p) f v ∧ ∀ t, pderiv t v = 0 := by
  have hd : d < p := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)) hp
  obtain ⟨G,hG,hG₁,hG₂,_,_⟩ := positive_elimination hd hf h
  obtain ⟨g,hg,hg₁,hg₂⟩ := compress hd h hG hG₁ hG₂
  obtain ⟨hz,hw⟩ := hg₁.kill
  obtain ⟨u,hu,hu₁,hu₂,hx,keep⟩ :=
    finish_row (a := x) (b := z) (Or.inl ⟨rfl,rfl⟩) hg hz hg₁ hg₂
  obtain ⟨v,hv,hv₁,hv₂,hy,keep'⟩ :=
    finish_row (a := y) (b := w) (Or.inr ⟨rfl,rfl⟩) hu (keep w hw) hu₁ hu₂
  refine ⟨v,hv,hv₁,hv₂.mono le_rfl (by omega),?_⟩
  intro t
  cases t with
  | x => exact keep' x hx
  | y => exact hy
  | z => exact keep' z (keep z hz)
  | w => exact keep' w (keep w hw)

end Singmaster.Contact.Elimination
