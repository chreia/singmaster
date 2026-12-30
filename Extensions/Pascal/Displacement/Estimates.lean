module

public import Pascal.Displacement.Rows
public import Pascal.Products.System

/-!
# Matrix estimates for a grid with two varying labels

Only the first list needs the marked divisor. The remaining coordinates
are controlled by their individual heights, including when a quotient
varies with both labels.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products MvPolynomial Majority

variable {a b e t M w J S K d H L u C D s : ℕ} {θ : Fin 4 → ℕ}
    {r₁ r₂ : Exp4 → Prop} (F : Rows e)

section Height

variable (i : (Fin (e+1) × Fin (e+1)) × Jet J) (hH : 0 < H)
    (hz : CoordinateBound θ S H (F.point i.1))

include hH hz

private theorem columns_le (p : Subtype r₁) (hp : WeightedRow θ d p.1) :
    ((ordinary ℤ F).columns J 1 r₁ i p).natAbs ^ S ≤ H^d := by
  rw [Grid.columns,ordinary_point,one_mul]
  exact hz.coeff_le hH hp i.2.1

private theorem first_le (hS : 0 < S) (p : Subtype (WeightedRow θ d) ⊕ Subtype r₂) :
    ((ordinary ℤ F).S₁ J (WeightedRow θ d) r₂ i p).natAbs ^ S ≤ H^d := by
  cases p with
  | inl p => exact columns_le F i hH hz p p.2
  | inr p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero,zero_pow hS.ne']
    exact Nat.zero_le _

private theorem second_le (hS : 0 < S) (hx : M ≤ F.x i.1.1)
    (p : Subtype r₁ ⊕ Subtype (WeightedRow θ d)) :
    ((ordinary ℤ F).S₂ M K J r₁ (WeightedRow θ d) i p).natAbs ^ S ≤
      H^(θ 0 * M * K + d) := by
  cases p with
  | inl p =>
    change (0 : ℤ).natAbs ^ S ≤ _
    rw [Int.natAbs_zero,zero_pow hS.ne']
    exact Nat.zero_le _
  | inr p =>
    change ((ordinary ℤ F).columns J (P M (X 0)^K) (WeightedRow θ d) i p).natAbs ^ S ≤ _
    rw [Grid.columns,ordinary_point]
    exact hz.block_le hH p.2 hx K i.2.1

end Height

private theorem high_dvd (hd : ∀ i, (t:ℤ) ∣ P M ((ordinary ℤ F).x i))
    (i : (Fin (e+1) × Fin (e+1)) × Jet J) (p : Subtype r₁ ⊕ Subtype r₂) :
    (t : ℤ)^(K-J) ∣ (ordinary ℤ F).S₂ M K J r₁ r₂ i p := by
  cases p with
  | inl => exact dvd_zero _
  | inr p =>
    exact pow_dvd_taylor_P 0 (monomial p.1 1) ((ordinary ℤ F).point i.1)
      (hd i.1.1) i.2.2

theorem Valid.second_nonzero {F : Rows e} (hf : Valid a b e F) (w L K u J C D : ℕ) :
    ∃ i : (Fin (e+1) × Fin (e+1)) × Jet J, ∃ p,
      (ordinary ℤ F).secondEntry (a+b+3*e) (a+b+3*e) w L K u C D i p ≠ 0 := by
  refine ⟨((0,0),zeroJet J),Sum.inr ⟨0,second_zero _ _ _ _ _ _⟩,?_⟩
  change (shift ((ordinary ℤ F).point (0,0))
    (P (a+b+3*e) (X 0)^(exponent L K u J D) * monomial 0 1)).coeff 0 ≠ 0
  rw [← constantCoeff_eq,constantCoeff_shift,monomial_zero',map_one,mul_one,
    map_pow,map_P,eval_X]
  exact pow_ne_zero _ (hf.P_ne_zero ℤ 0)

theorem Valid.rankOver {F : Rows e} (hf : Valid a b e F)
    (hm : e+1 ≤ a+b+3*e) (hw : 0 < w) (budget : Budget L K u J C D) :
    (ordinary ℤ F).RankOver ℚ (a+b+3*e) (exponent L K u J D) J
      (firstRows (a+b+3*e) (a+b+3*e) w L u D) (secondRows (a+b+3*e) (a+b+3*e) w L u C) := by
  have hcard : Fintype.card (Fin (e+1)) ≤ a+b+3*e := by rwa [Fintype.card_fin]
  apply Grid.rankOver _ (g' := ordinary ℚ F) (ordinary_cast ℚ F)
  exact (ordinary ℚ F).repeated_ranks (Nat.cast_injective.comp hf.x_injective)
    (Nat.cast_injective.comp hf.y_injective) (hf.P_ne_zero ℚ)
    (weights4_fits hcard hcard hw) budget

theorem target_estimates (hM : 0 < M) (hw : 0 < w) (ht : 0 < t)
    (budget : Budget L K u J C D) (ha : 6*D ≤ s)
    (hx : ∀ i, M ≤ F.x i) (hd : ∀ i, (t:ℤ) ∣ P M ((ordinary ℤ F).x i))
    (hz : ∀ i, CoordinateBound (weights4 M M w) (scale4 M M w * s) (t^(s+1)) (F.point i))
    (hs : ∀ i, CoordinateBound (weights4 (e+1) (e+1) 1)
      (scale4 (e+1) (e+1) 1 * s) t (F.point i)) :
    (ordinary ℤ F).TargetEstimates M M w L K u J C D s t := by
  have hS := scale4_pos hM hM hw
  have hs₀ : 0 < s := by have := budget.divisor; omega
  have hi (i : (Fin (e+1) × Fin (e+1)) × Jet J) (p : Probe M M w L u C D) :
      ((ordinary ℤ F).firstEntry M M w L u C D i p).natAbs ^ 3 ≤ t^((3*D-1)*(L*u)) :=
    first_height budget.divisor ha hS ht
      (first_le F i (Nat.pow_pos ht) (hz i.1) (Nat.mul_pos hS hs₀) p)
  refine ⟨?_,hi,?_,fun i p => high_dvd F hd i p,fun i p => height_saving budget ht (hi i p)⟩
  · intro i p
    have hc : Fintype.card (Fin (e+1)) ≤ e+1 := (Fintype.card_fin _).le
    have hp := columns_le F i ht (hs i.1) p (p.2.weight (weights4_fits hc hc (by decide : 0 < 1)))
    have hsmall := scale4_pos (Nat.succ_pos e) (Nat.succ_pos e) (by decide : 0 < 1)
    apply (Nat.pow_le_pow_iff_left hsmall.ne').mp
    rw [← pow_mul,← pow_mul,mul_comm s]
    exact hp
  · intro i p
    have hp := second_le (K:=exponent L K u J D) F i (Nat.pow_pos ht) (hz i.1)
      (Nat.mul_pos hS hs₀) (hx i.1.1) p
    rw [weights4_first] at hp
    exact second_height hs₀ hS ht hp

theorem helper_estimates (hM : 0 < M) (hw : 0 < w) (hH : 0 < H)
    (hm : e+1 ≤ M) (hx : ∀ i, M ≤ F.x i)
    (hz : ∀ i, CoordinateBound (weights4 M M w) (scale4 M M w) H (F.point i)) :
    (ordinary ℤ F).HelperEstimates M M w L K u J C D H := by
  have hS := scale4_pos hM hM hw
  have hc : Fintype.card (Fin (e+1)) ≤ M := by rwa [Fintype.card_fin]
  refine ⟨?_,?_,?_⟩
  · intro i p
    exact clear_scale hS hH (columns_le F i hH (hz i.1) p
      (p.2.weight (weights4_fits hc hc hw))) le_rfl
  · intro i p
    exact clear_scale hS hH (first_le F i hH (hz i.1) hS p) (firstCut_upper _ _ _ _)
  · intro i p
    have hp := second_le (K:=exponent L K u J D) F i hH (hz i.1) hS (hx i.1.1) p
    rw [weights4_first] at hp
    apply clear_scale hS hH hp
    have h := Nat.mul_le_mul_left (scale4 M M w)
      (Budget.exponent_upper (N:=L) (k:=K) (t:=u) (J:=J) (D:=D))
    linarith only [h]

end Singmaster.Displacement
