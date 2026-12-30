module

public import Wide.Polarization.Witt.ByCoeff
public import Wide.Polarization.Witt.Nested

/-!
# Degree and multiplication rules for the two layers
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ τ K : Type} [CommRing K] {k n : ℕ}

theorem const_weight (k : ℕ) (d : ι →₀ ℕ) :
    Finsupp.weight (fun _ => k) d = Finsupp.weight (1 : ι → ℕ) d * k := by
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add d e hd he => rw [map_add, map_add, hd, he, add_mul]
  | single j n => simp [Finsupp.weight_single]

theorem mono_weighted {k : ℕ} {G : MvPolynomial ι K} {d : ℕ}
    (h : G.IsHomogeneous d) :
    G.IsWeightedHomogeneous (fun _ => k) (d*k) := by
  intro e he
  rw [const_weight, h he]

theorem Joint.turn {w : ι → ℕ} {v : σ → ℕ} {F : Layer ι σ K} (h : Joint w v n F) :
    Joint v w n (flipVars F) := by
  intro d e he
  rw [coeff_flipVars] at he
  rw [add_comm]
  exact h e d he

theorem Joint.slice {w : τ → ℕ} {F : Layer τ σ K}
    (h : Joint w (fun _ => k) n F) (hk : 0 < k)
    {d : τ →₀ ℕ} (hd : F.coeff d ≠ 0) :
    ∃ r, (F.coeff d).IsHomogeneous r ∧ Finsupp.weight w d + r*k = n := by
  obtain ⟨e,he⟩ := exists_coeff_ne_zero hd
  have ht := h d e he
  rw [const_weight] at ht
  refine ⟨_,?_,ht⟩
  intro e' he'
  have ht' := h d e' he'
  rw [const_weight] at ht'
  exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel (ht'.trans ht.symm))

variable {p D q : ℕ} [Fact p.Prime] [Fintype σ] {A : σ → ι → ℤ}
  {L : MvPolynomial σ (ZMod p) →ₗ[ZMod p] MvPolynomial ι (ZMod p)}

theorem Joint.byCoeff_grade {w : τ → ℕ} {F : Layer τ σ (ZMod p)}
    (h : Joint w (fun _ => k) n F) (hk : 0 < k)
    (hL : Linear.Project A D q p L) :
    Joint w (fun _ => k) n (byCoeff L F) := by
  intro d e he
  rw [coeff_byCoeff] at he
  have hd : F.coeff d ≠ 0 := by
    intro hh
    simp [hh] at he
  obtain ⟨r,hr,hdeg⟩ := h.slice hk hd
  exact (congrArg (Finsupp.weight w d + ·)
    (mono_weighted (hL.homogeneous hr) he)).trans hdeg

theorem Joint.byOuter_grade {w : τ → ℕ} {F : Layer σ τ (ZMod p)}
    (h : Joint (fun _ => k) w n F) (hk : 0 < k)
    (hL : Linear.Project A D q p L) :
    Joint (fun _ => k) w n (byOuter L F) :=
  (h.turn.byCoeff_grade hk hL).turn

theorem Joint.byCoeff_mul {w : τ → ℕ} {F : Layer τ σ (ZMod p)}
    (h : Joint w (fun _ => k) n F) (hk : 0 < k)
    (hL : Linear.Project A D q p L) (hn : n < D*k) (i : ι) :
    byCoeff L (C (Linear.form (ZMod p) A i) * F) =
      C (X i) * byCoeff L F := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_byCoeff, coeff_C_mul, coeff_C_mul, coeff_byCoeff]
  by_cases hd : F.coeff d = 0
  · simp [hd]
  obtain ⟨r,hr,hdeg⟩ := h.slice hk hd
  refine hL.mul i hr ?_
  by_contra! hh
  have hle := Nat.mul_le_mul_right k hh
  omega

theorem Joint.byOuter_mul {w : τ → ℕ} {F : Layer σ τ (ZMod p)}
    (h : Joint (fun _ => k) w n F) (hk : 0 < k)
    (hL : Linear.Project A D q p L) (hn : n < D*k) (i : ι) :
    byOuter L (MvPolynomial.map C (Linear.form (ZMod p) A i) * F) =
      X i * byOuter L F := by
  rw [byOuter_apply, byOuter_apply, map_mul, flipVars_map_C, h.turn.byCoeff_mul hk hL hn,
    map_mul, flipVars_C, map_X]

theorem project_pow_zero (hL : Linear.Project A D q p L)
    (b : σ) (F : MvPolynomial σ (ZMod p)) : L (X b^q * F) = 0 := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG => rw [mul_add, map_add, hF, hG, add_zero]
  | monomial d c =>
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have h := hL.cap (Finsupp.single b q + d) ⟨b, by simp⟩
    rw [show monomial (Finsupp.single b q + d) c =
      c • monomial (Finsupp.single b q + d) (1 : ZMod p) by simp [smul_monomial],
      map_smul, h, smul_zero]

theorem byCoeff_cap (hL : Linear.Project A D q p L) (b : σ)
    (F : Layer τ σ (ZMod p)) : byCoeff L (C (X b^q) * F) = 0 := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_byCoeff, coeff_C_mul, project_pow_zero hL]
  simp

theorem byOuter_cap (hL : Linear.Project A D q p L) (b : σ)
    (F : Layer σ τ (ZMod p)) : byOuter L (X b^q * F) = 0 := by
  rw [byOuter_apply, map_mul, map_pow, flipVars_X, ← map_pow, byCoeff_cap hL, map_zero]

end Singmaster.Polarization.Witt

