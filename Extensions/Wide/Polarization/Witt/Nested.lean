module

public import Wide.Polarization.Witt.Grade
public import Wide.Polarization.Witt.Commute

/-!
# The combined weight of a center and an increment
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K]

def Joint (w : ι → ℕ) (v : σ → ℕ) (n : ℕ) (F : MvPolynomial ι (MvPolynomial σ K)) : Prop :=
  ∀ d e, (F.coeff d).coeff e ≠ 0 → Finsupp.weight w d + Finsupp.weight v e = n

theorem joint_C (w : ι → ℕ) {v : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (h : F.IsWeightedHomogeneous v n) : Joint w v n (C F) := by
  intro d e he
  by_cases hd : d = 0
  · subst d
    rw [coeff_zero_C] at he
    rw [map_zero, zero_add]
    exact h he
  · rw [coeff_C_of_ne_zero hd] at he
    simp at he

theorem joint_X (w : ι → ℕ) (v : σ → ℕ) (j : ι) :
    Joint w v (w j) (X j : MvPolynomial ι (MvPolynomial σ K)) := by
  classical
  intro d e he
  rw [coeff_X] at he
  by_cases hd : Finsupp.single j 1 = d
  · subst d
    simp only [↓reduceIte, coeff_one] at he
    by_cases h : 0 = e
    · subst e
      simp [Finsupp.weight_single]
    · simp [h] at he
  · simp [hd] at he

def nested (K : Type) [CommRing K] (w : ι → ℕ) (v : σ → ℕ) :
    Grade (MvPolynomial ι (MvPolynomial σ K)) where
  atDeg := Joint w v
  zero n d e he := by simp at he
  one := by
    rw [← map_one C]
    exact joint_C _ (isWeightedHomogeneous_one _ _)
  neg {n} {F} h d e he := by
    apply h d e
    simpa using he
  add {n} {F G} hF hG d e he := by
    by_cases h : (F.coeff d).coeff e = 0
    · apply hG d e
      simpa [h] using he
    · exact hF d e h
  mul {m n} {F G} hF hG d e he := by
    classical
    rw [coeff_mul, coeff_sum] at he
    obtain ⟨⟨x,y⟩, hd, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hd' : x + y = d := Finset.mem_antidiagonal.mp hd
    obtain ⟨a,ha,b,hb,he'⟩ := Finset.mem_add.mp
      (support_mul (F.coeff x) (G.coeff y) (mem_support_iff.mpr hi))
    rw [← hd', ← he', map_add, map_add, add_add_add_comm]
    rw [hF _ _ (mem_support_iff.mp ha), hG _ _ (mem_support_iff.mp hb)]

end Singmaster.Polarization.Witt

