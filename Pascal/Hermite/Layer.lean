module

public import Pascal.Hermite.Main
public import Pascal.Transport.Movement

/-!
# Elementary layers in the mask transport
-/

@[expose] public section

noncomputable section

namespace Singmaster.Hermite

open Singmaster.Transport

variable {m ν ℓ B : ℕ} {t t' : ℤ}

def layer (m ν : ℕ) : Line m ν (den m ν) := fun t =>
  ⟨num m ν t, num m ν (-t), den_pos m ν, num_neg_mul m ν t, num_mul_neg m ν t⟩

theorem layer_height (m ν : ℕ) (ht : t.natAbs ≤ B) :
    (layer m ν t).Height ((2+m+B)^(12*m*ν)) :=
  ⟨den_le m ν B, row_le ht, row_le (t := -t) (by rwa [Int.natAbs_neg])⟩

theorem compatible (m ν : ℕ) (ht : t ≡ t' [ZMOD (ℓ : ℤ)]) :
    Layer.Compatible ℓ (layer m ν t) (layer m ν t') := by
  constructor
  · intro i j
    exact Int.ModEq.mul_left _ (num_congruent ht i j)
  · intro i j
    exact Int.ModEq.mul_left _ (num_congruent ht.neg i j)

theorem neutral (ℓ m ν : ℕ) : Neutral ℓ (layer m ν) := by
  intro t ht
  have h : (0 : ℤ) ≡ t [ZMOD (ℓ : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa)
  constructor
  · intro i j
    have he := num_congruent h i j
    rw [num_zero, Matrix.smul_apply, smul_eq_mul] at he
    rw [Layer.identity_num, Nat.cast_one, one_mul]
    exact he
  · intro i j
    have he := num_congruent h.neg i j
    rw [neg_zero, num_zero, Matrix.smul_apply, smul_eq_mul] at he
    rw [Layer.identity_back, Nat.cast_one, one_mul]
    exact he

end Singmaster.Hermite
