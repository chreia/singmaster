module

public import Wide.FixedWide.Family

/-!
# Matrix bounds at a coded family

Only the first center enters the high divisor. The other three ordinary
coordinates enter via independent height bounds.
-/

@[expose] public section

namespace Singmaster.FixedWide.Family

open Products MvPolynomial Majority

variable {x t M k a q m n N b J S K d H e L u C D p r : ℕ}
    {θ : Fin 4 → ℕ}

section Height

variable {r₁ r₂ : Exp4 → Prop} (F : Family x t M k a)
    (i : (Fin x × Fin 1) × Jet J) (hH : 0 < H)
    (hz : CoordinateBound θ S H ((F.ordinary ℕ).point i.1))

theorem grid_point_int :
    (F.ordinary ℤ).point i.1 = (fun j => ((F.ordinary ℕ).point i.1 j : ℤ)) :=
  F.ordinary_int _

include hH hz in
theorem columns_le (p : Subtype r₁) (hp : WeightedRow θ d p.1) :
    ((F.ordinary ℤ).columns J 1 r₁ i p).natAbs ^ S ≤ H^d := by
  rw [Grid.columns, F.ordinary_int i.1, one_mul]
  exact hz.coeff_le hH hp i.2.1

include hH hz in
theorem S₁_le (hS : 0 < S) (p : Subtype (WeightedRow θ d) ⊕ Subtype r₂) :
    ((F.ordinary ℤ).S₁ J (WeightedRow θ d) r₂ i p).natAbs ^ S ≤ H^d := by
  cases p with
  | inl p => exact columns_le F i hH hz p p.2
  | inr p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero, zero_pow hS.ne']
    exact Nat.zero_le _

include hH hz in
theorem S₂_le (hS : 0 < S) (p : Subtype r₁ ⊕ Subtype (WeightedRow θ d)) :
    ((F.ordinary ℤ).S₂ M K J r₁ (WeightedRow θ d) i p).natAbs ^ S ≤
      H^(θ 0 * M * K + d) := by
  cases p with
  | inl p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero, zero_pow hS.ne']
    exact Nat.zero_le _
  | inr p =>
    change ((F.ordinary ℤ).columns J (P M (X 0)^K) (WeightedRow θ d) i p).natAbs ^ S ≤ _
    rw [Grid.columns, F.ordinary_int i.1]
    exact hz.block_le hH p.2 (F.first i.1.1).le_x K i.2.1

end Height

variable (F : Family x t M k a)

theorem high_dvd {r₁ r₂ : Exp4 → Prop}
    (i : (Fin x × Fin 1) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    (t : ℤ)^(K-J) ∣ (F.ordinary ℤ).S₂ M K J r₁ r₂ i s := by
  cases s with
  | inl => exact dvd_zero _
  | inr p =>
    exact pow_dvd_taylor_P 0 (monomial p.1 1) ((F.ordinary ℤ).point i.1)
      (by change (t : ℤ) ∣ P M ((F.first i.1.1).x : ℤ)
          rw [(F.first i.1.1).P_eq]
          exact dvd_mul_right _ _) i.2.2

variable [NeZero x]

theorem second_nonzero (N e L K u J C D : ℕ) :
    ∃ i : (Fin x × Fin 1) × Jet J, ∃ p, (F.ordinary ℤ).secondEntry M N e L K u C D i p ≠ 0 := by
  refine ⟨((0,0), zeroJet J), Sum.inr ⟨0, second_zero _ _ _ _ _ _⟩, ?_⟩
  change (shift ((F.ordinary ℤ).point (0,0))
    (P M (X 0)^(exponent L K u J D) * monomial 0 1)).coeff 0 ≠ 0
  rw [← constantCoeff_eq, constantCoeff_shift, monomial_zero', map_one, mul_one,
    map_pow, map_P, eval_X]
  exact pow_ne_zero _ ((F.first 0).P_ne_zero ℤ)

theorem rankOver (hx : Function.Injective (fun i => (F.first i).x))
    (hM : x ≤ M) (hN : 0 < N) (he : 0 < e) (budget : Budget L K u J C D) :
    (F.ordinary ℤ).RankOver ℚ M (exponent L K u J D) J
      (firstRows M N e L u D) (secondRows M N e L u C) := by
  apply Grid.rankOver _ (g' := F.ordinary ℚ) (F.cast_ordinary ℚ)
  exact (F.ordinary ℚ).repeated_ranks (Nat.cast_injective.comp hx)
    (Function.injective_of_subsingleton _) (fun i => (F.first i).P_ne_zero ℚ)
    (weights4_fits (by rwa [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega) he) budget

theorem target_estimates
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (ht : 0 < t)
    (b : Budget L K u J C D) (ha : 6*D ≤ r)
    (hz : ∀ i, CoordinateBound (weights4 M N e) (scale4 M N e * r) (t^(r+1))
      ((F.ordinary ℕ).point i))
    (hs : ∀ i, CoordinateBound (weights4 (Fintype.card (Fin x)) (Fintype.card (Fin 1)) 1)
      (scale4 (Fintype.card (Fin x)) (Fintype.card (Fin 1)) 1 * r) t ((F.ordinary ℕ).point i)) :
    (F.ordinary ℤ).TargetEstimates M N e L K u J C D r t := by
  have hS := scale4_pos hM hN he
  have hapos : 0 < r := by have := b.divisor; omega
  have hi (i : ((Fin x) × (Fin 1)) × Jet J) (p : Probe M N e L u C D) :
      ((F.ordinary ℤ).firstEntry M N e L u C D i p).natAbs ^ 3 ≤ t^((3*D-1)*(L*u)) :=
    first_height b.divisor ha hS ht
      (S₁_le F i (Nat.pow_pos ht) (hz i.1) (Nat.mul_pos hS hapos) p)
  refine ⟨?_, hi, ?_, fun i p => high_dvd F i p,
    fun i p => height_saving b ht (hi i p)⟩
  · intro i p
    have hfit := weights4_fits (le_refl (Fintype.card (Fin x))) (le_refl (Fintype.card (Fin 1)))
      (by decide : 0 < 1)
    have hp := columns_le F i ht (hs i.1) p (p.2.weight hfit)
    have hsmall := scale4_pos (Fintype.card_pos (α := (Fin x))) (Fintype.card_pos (α := (Fin 1)))
      (by decide : 0 < 1)
    apply (Nat.pow_le_pow_iff_left hsmall.ne').mp
    rw [← pow_mul, ← pow_mul, mul_comm r]
    exact hp
  · intro i p
    have hp := S₂_le (K := exponent L K u J D) F i (Nat.pow_pos ht) (hz i.1)
      (Nat.mul_pos hS hapos) p
    rw [weights4_first] at hp
    exact second_height hapos hS ht hp

omit [NeZero x] in
theorem helper_estimates
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (hH : 0 < H)
    (hA : Fintype.card (Fin x) ≤ M) (hB : Fintype.card (Fin 1) ≤ N)
    (hz : ∀ i, CoordinateBound (weights4 M N e) (scale4 M N e) H ((F.ordinary ℕ).point i)) :
    (F.ordinary ℤ).HelperEstimates M N e L K u J C D H := by
  have hS := scale4_pos hM hN he
  refine ⟨?_, ?_, ?_⟩
  · intro i p
    exact clear_scale hS hH (columns_le F i hH (hz i.1) p
      (p.2.weight (weights4_fits hA hB he))) le_rfl
  · intro i p
    exact clear_scale hS hH (S₁_le F i hH (hz i.1) hS p) (firstCut_upper _ _ _ _)
  · intro i p
    have hp := S₂_le (K := exponent L K u J D) F i hH (hz i.1) hS p
    rw [weights4_first] at hp
    apply clear_scale hS hH hp
    have h := Nat.mul_le_mul_left (scale4 M N e)
      (Budget.exponent_upper (N := L) (k := K) (t := u) (J := J) (D := D))
    linarith only [h]

end Singmaster.FixedWide.Family
