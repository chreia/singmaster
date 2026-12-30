module

public import Pascal.Displacement.Estimates
public import Pascal.Displacement.Power

/-!
# Ordinary target and helper data for a displacement

The numerical hypotheses are independent of the choice of a channel
schedule. Both positions use the same ordinary side length.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products Majority

variable {a b x y e r w s v L K u J C D q : ℕ}

theorem ordinary_target (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hw : 0 < w) (hsr : 7*s ≤ r) (hwr : 6*w ≤ r) (budget : Budget L K u J C D)
    (hs : 6*D ≤ s) :
    OrdinaryTarget (ordinary ℤ (target a b x y e)) (a+b+3*e) (a+b+3*e)
      w L K u J C D s (W a b y) := by
  have hv := target_valid h f.le f.ample
  have hm : e+1 ≤ a+b+3*e := by have := f.positive; omega
  exact ⟨target_coordinate h f hsr,hv.rankOver hm hw budget,
    target_estimates _ (by omega) hw (W_pos _ _ _) budget hs hv.le_x
      (target_dvd _ _ _ _ _) (target_full h f hsr hwr) (target_short h f hsr),
    hv.second_nonzero _ _ _ _ _ _ _⟩

theorem helper_powers (x y : ℕ) (hw : 0 < w) (hM : 2 ≤ a+b+3*e)
    (hq : 16 ≤ q) (hm : a+b+3*e ≤ q) (i : Fin (e+1) × Fin (e+1)) :
    let M := a+b+3*e
    let H := helperBase M q w
    let G := auxiliary a b x y e q
    (G.x i.1+1)^M ≤ H ∧ (G.y i.2+1)^M ≤ H ∧ (G.u i+1)^w ≤ H ∧ (G.v i+1)^w ≤ H := by
  let M := a+b+3*e
  obtain ⟨hx,hy,hu,hv⟩ := auxiliary_bounds x y hM hq hm i
  have h₁ : (M+q^2+1)^M ≤ helperBase M q w :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right _ hw)
  have h₂ : ((M+q^2+1)^M)^w = helperBase M q w := (pow_mul _ _ _).symm
  exact ⟨(Nat.pow_le_pow_left hx _).trans h₁,(Nat.pow_le_pow_left hy _).trans h₁,
    (Nat.pow_le_pow_left hu _).trans_eq h₂,(Nat.pow_le_pow_left hv _).trans_eq h₂⟩

theorem helper_full (x y : ℕ) (hw : 0 < w) (hM : 2 ≤ a+b+3*e)
    (hq : 16 ≤ q) (hm : a+b+3*e ≤ q) (i : Fin (e+1) × Fin (e+1)) :
    CoordinateBound (weights4 (a+b+3*e) (a+b+3*e) w) (scale4 (a+b+3*e) (a+b+3*e) w)
      (helperBase (a+b+3*e) q w) ((auxiliary a b x y e q).point i) := by
  obtain ⟨hx,hy,hu,hv⟩ := helper_powers x y hw hM hq hm i
  rw [← Nat.mul_one (scale4 _ _ _)]
  apply coordinateBound_four <;> rw [Nat.mul_one]
  · exact hx
  · exact hy
  · exact hu
  · exact hv

theorem helper_small (x y : ℕ) (hw : 0 < w) (hM : 2 ≤ a+b+3*e)
    (hq : 16 ≤ q) (hm : a+b+3*e ≤ q) (i : Fin (e+1) × Fin (e+1)) (j : Fin 4) :
    ((ordinary ℤ (auxiliary a b x y e q)).point i j).natAbs+1 ≤ helperBase (a+b+3*e) q w := by
  obtain ⟨hx,hy,hu,hv⟩ := helper_powers x y hw hM hq hm i
  have h₀ : a+b+3*e ≠ 0 := by omega
  rw [ordinary_point,Int.natAbs_natCast]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact (Nat.le_self_pow h₀ _).trans hx
  · exact (Nat.le_self_pow h₀ _).trans hy
  · exact (Nat.le_self_pow hw.ne' _).trans hu
  · exact (Nat.le_self_pow hw.ne' _).trans hv

theorem ordinary_helper (h : Directions.Shift a b x y) (f : Frame a b x e r)
    (hw : 0 < w) (hq : 16 ≤ q) (hm : a+b+3*e ≤ q) (hc : q.Coprime (W a b y))
    (budget : Budget L K u J C D) (hf : helperBase (a+b+3*e) q w ^ v ≤ W a b y) :
    OrdinaryHelper (ordinary ℤ (target a b x y e)) (ordinary ℤ (auxiliary a b x y e q))
      (a+b+3*e) (a+b+3*e) w L K u J C D v (W a b y) q := by
  have hp := f.positive
  have hM : 2 ≤ a+b+3*e := by omega
  have he : e < q := by omega
  have hv := auxiliary_valid a b x y he
  refine ⟨fun i j => (Nat.pow_le_pow_left (helper_small x y hw hM hq hm i j) _).trans hf,
    auxiliary_congruent h f.le f.ample he hc,hv.rankOver (by omega) hw budget,?_,?_⟩
  · rw [max_self]
    exact helper_estimates _ (by omega) hw (helperBase_pos _ _ _) (by omega)
      hv.le_x (helper_full x y hw hM hq hm)
  · rwa [max_self]

end Singmaster.Displacement
