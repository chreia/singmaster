module

public import Pascal.Decoder.Window

/-!
# Coefficient tests in the product of the good jets

Arbitrary test polynomials may be inserted after translation. No limit
is imposed on the orders in bad blocks.
-/

@[expose] public section

namespace Singmaster.Decoder

open Contact Majority Graph MvPolynomial

variable {K ι A B : Type} [Field K] [DecidableEq ι] [DecidableEq A] [DecidableEq B]
variable {p k d J m n e : ℕ} [Fact p.Prime] [CharP K p]
variable {r₁ r₂ : Products.Exp4 → Prop} [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid A B K} {a : Lift p m n g} {i : (A × B) × Products.Jet J}
variable {v : RowIndex r₁ r₂ → Pool ι K} {bad : Finset ι} {u : (ι × Increment) →₀ ℕ}

/-- Every good block obeys its own cap. -/
def Allowed (p J : ℕ) (bad : Finset ι) (u : (ι × Increment) →₀ ℕ) : Prop :=
  ∀ j ∉ bad, indexWeight (localWeight p j) u ≤ J * p

theorem Decodes.helper_coeff (h : Decodes k J m n e d a i v)
    {X Y : Type} {z : Products.Grid X Y K} (b : Lift p m n z)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k)
    (hu : Allowed p J bad u) (T : Pool ι K) :
    (T * poolShift (b.point j.1) bad (contract v (z.S₁ J r₁ r₂ j))).coeff u =
      (T * poolShift (b.point j.1) bad (contract v (z.S₂ m e J r₁ r₂ j))).coeff u :=
  cut_coeff (h.helper b j bad hk) T hu

theorem Decodes.target_coeff (h : Decodes k J m n e d a i v)
    (j : (A × B) × Products.Jet J) (hk : bad.card ≤ k)
    (hu : Allowed p J bad u) (T : Pool ι K) :
    (T * poolShift (a.point j.1) bad (contract v (g.S₁ J r₁ r₂ j))).coeff u =
      (if j = i then T.coeff u else 0) ∧
    (T * poolShift (a.point j.1) bad (contract v (g.S₂ m e J r₁ r₂ j))).coeff u =
      (if j = i then T.coeff u else 0) := by
  obtain ⟨h₁,h₂⟩ := h.target j bad hk
  have aux (f : Pool ι K)
      (he : wProbe (a.point j.1) J bad f = if j = i then 1 else 0) :
      (T * poolShift (a.point j.1) bad f).coeff u = (if j = i then T.coeff u else 0) := by
    have hv : cut K p J bad (poolShift (a.point j.1) bad f) =
        cut K p J bad (if j = i then 1 else 0) := by
      change wProbe (a.point j.1) J bad f = _
      rw [he]
      split <;> simp
    by_cases hj : j = i <;> simpa [hj] using cut_coeff hv T hu
  exact ⟨aux _ h₁, aux _ h₂⟩

end Singmaster.Decoder
