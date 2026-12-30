import Mathlib

open NumberField IsDedekindDomain MvPolynomial

namespace Singmaster.Directions

theorem integral (S : Set (HeightOneSpectrum (𝓞 ℚ))) {q : ℚ} (h : IsIntegral ℤ q) :
    q ∈ S.integer ℚ := by
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (z : ℚ) = q := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hz]
  exact intCast_mem _ z

theorem three {α : Type} {s : Set α} (p : Fin 3 → α)
    (hi : Function.Injective p) (hs : ∀ i, p i ∈ s) :
    (3:ENat) ≤ s.encard := by
  have h : Set.range p ⊆ s := by
    rintro _ ⟨i,rfl⟩
    exact hs i
  simpa [hi.encard_range, ENat.card_eq_coe_natCard] using Set.encard_le_encard h

theorem three_total {n : ℕ} {v : ENat} (h : 3 ≤ v) : 2 < 2*n+v :=
  (show (2:ENat) < 3 by norm_num).trans_le (h.trans le_add_self)

theorem transfer {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    {x y : K} {u v : L} (f : L →ₐ[k] K) (h₁ : f u = x) (h₂ : f v = y)
    (H : MvPolynomial (Fin 2) k) (h : aeval ![u⁻¹,v/u] H = 0) :
    aeval ![x⁻¹,y/x] H = 0 := by
  have he : f ∘ ![u⁻¹,v/u] = ![x⁻¹,y/x] := by
    funext i
    fin_cases i <;> simp [h₁,h₂]
  rw [← he, Function.comp_def, ← comp_aeval_apply, h, map_zero]

end Singmaster.Directions
