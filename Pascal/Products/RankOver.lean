module

public import Pascal.Products.MatrixBounds

/-!
# Ranks after casting the integral matrices

The target and helper rank statements hold for the actual integer
entries cast into any characteristic-zero field.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {A B K : Type*} {t M N L k u J C D e : ℕ} {r₁ r₂ : Exp4 → Prop}

def castMatrix {I P : Type*} (K : Type*) [CommRing K] (F : I → P → ℤ) (i : I) (p : P) : K :=
  (F i p : K)

namespace Grid

variable (g : Grid A B ℤ) [Fintype A] [Fintype B]

/-- All ranks refer to the same integer entries used by the height estimates. -/
structure RankOver (K : Type*) [Field K] (M k J : ℕ) (r₁ r₂ : Exp4 → Prop) : Prop where
  interpolation : LinearIndependent K
    (castMatrix K (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J)))
  first : LinearIndependent K (castMatrix K (g.S₁ J r₁ r₂))
  second : LinearIndependent K (castMatrix K (g.S₂ M k J r₁ r₂))
  difference : LinearIndependent K
    (castMatrix K (fun i => g.S₁ J r₁ r₂ i - g.S₂ M k J r₁ r₂ i))

theorem rankOver [Field K] {g' : Grid A B K}
    (h : ∀ a j, (g.point a j : K) = g'.point a j)
    (hr : g'.Ranks M k J r₁ r₂) :
    g.RankOver K M k J r₁ r₂ := by
  let f := Int.castRingHom K
  have h' : ∀ a j, f (g.point a j) = g'.point a j := h
  have he (r : Exp4 → Prop) :
      castMatrix K (g.columns J 1 r) = g'.columns J 1 r := by
    funext i p
    have hcol := map_columns f h' 1 i p
    rw [map_one] at hcol
    exact hcol
  have h₁ : castMatrix K (g.S₁ J r₁ r₂) = g'.S₁ J r₁ r₂ :=
    funext fun i => funext fun p => map_S₁ f h' i p
  have h₂ : castMatrix K (g.S₂ M k J r₁ r₂) = g'.S₂ M k J r₁ r₂ :=
    funext fun i => funext fun p => map_S₂ f h' i p
  have h₃ : castMatrix K (fun i => g.S₁ J r₁ r₂ i - g.S₂ M k J r₁ r₂ i) =
      (fun i => g'.S₁ J r₁ r₂ i - g'.S₂ M k J r₁ r₂ i) := by
    funext i p
    change f (g.S₁ J r₁ r₂ i p - g.S₂ M k J r₁ r₂ i p) = _
    rw [map_sub, map_S₁ f h', map_S₂ f h']
    rfl
  exact ⟨by rw [he]; exact hr.interpolation, by rw [h₁]; exact hr.first,
    by rw [h₂]; exact hr.second, by rw [h₃]; exact hr.difference⟩

end Grid

theorem Center.rankOver (K : Type*) [Field K] [CharZero K] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (c : A → Center t M) (f : B → Center t N)
    (hx : Function.Injective (fun i => (c i).x))
    (hy : Function.Injective (fun i => (f i).x))
    (hA : Fintype.card A ≤ M) (hB : Fintype.card B ≤ N)
    (he : 0 < e) (budget : Budget L k u J C D) :
    (grid ℤ c f).RankOver K M (exponent L k u J D) J
      (firstRows M N e L u D) (secondRows M N e L u C) :=
  (grid ℤ c f).rankOver (g' := grid K c f) (map_grid c f (Int.castRingHom K))
    ((grid K c f).repeated_ranks (Nat.cast_injective.comp hx)
      (Nat.cast_injective.comp hy) (fun i => (c i).P_ne_zero K)
      (weights4_fits hA hB he) budget)

section Arithmetic

variable {n m n' m' b b' q : ℕ} (h : Left t n m) (h' : Left t n' m')
    (hb : b ≤ m) (hb' : b' ≤ m')

theorem target_rankOver (K : Type*) [Field K] [CharZero K]
    (he : 0 < e) (budget : Budget L k u J C D) :
    (targetGrid h h' hb hb' ℤ).RankOver K (m+b) (exponent L k u J D) J
      (firstRows (m+b) (m'+b') e L u D) (secondRows (m+b) (m'+b') e L u C) :=
  Center.rankOver K _ _ (targetRow_injective h hb) (targetRow_injective h' hb')
    (by rw [Fintype.card_fin]; have := h.1.1; omega)
    (by rw [Fintype.card_fin]; have := h'.1.1; omega) he budget

theorem helper_rankOver (K : Type*) [Field K] [CharZero K]
    (hq : b < q) (hq' : b' < q) (hcop : q.Coprime t)
    (he : 0 < e) (budget : Budget L k u J C D) :
    (helperGrid h h' hb hb' ℤ (by omega) hcop).RankOver K (m+b) (exponent L k u J D) J
      (firstRows (m+b) (m'+b') e L u D) (secondRows (m+b) (m'+b') e L u C) :=
  Center.rankOver K _ _ (lift_injective h hb hq hcop) (lift_injective h' hb' hq' hcop)
    (by rw [Fintype.card_fin]; have := h.1.1; omega)
    (by rw [Fintype.card_fin]; have := h'.1.1; omega) he budget

theorem helper_int_modEq (hq : 0 < q) (hcop : q.Coprime t)
    (i : Fin (b+1) × Fin (b'+1)) (j : Fin 4) :
    (helperGrid h h' hb hb' ℤ hq hcop).point i j ≡
      (targetGrid h h' hb hb' ℤ).point i j [ZMOD (q : ℤ)] := by
  unfold targetGrid helperGrid
  rw [Center.grid_intCast, Center.grid_intCast, Int.natCast_modEq_iff]
  exact helperGrid_modEq h h' hb hb' hq hcop i j

end Arithmetic

end Singmaster.Products
