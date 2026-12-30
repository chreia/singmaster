module

public import Pascal.Products.Families
public import Mathlib.Data.ZMod.Basic

/-!
# Transport of ordinary jets

Mapping the coordinates through a ring homomorphism maps every Taylor
column through the same homomorphism. In particular the integer target
and helper columns agree modulo the chosen prime power.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {σ A B R S : Type*}
  {M k J q : ℕ} {r₁ r₂ : Exp4 → Prop}

section Shift

variable [CommSemiring R] [CommSemiring S]

theorem map_shift (f : R →+* S) {z : σ → R} {w : σ → S} (h : ∀ j, f (z j) = w j)
    (F : MvPolynomial σ R) :
    MvPolynomial.map f (shift z F) = shift w (MvPolynomial.map f F) := by
  have he : (MvPolynomial.map f).comp (shift z) = (shift w).comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro j
      simp [h j]
  exact DFunLike.congr_fun he F

theorem map_coeff_shift (f : R →+* S) {z : σ → R} {w : σ → S} (h : ∀ j, f (z j) = w j)
    (F : MvPolynomial σ R) (s : σ →₀ ℕ) :
    f ((shift z F).coeff s) = (shift w (MvPolynomial.map f F)).coeff s := by
  rw [← coeff_map, map_shift f h]

end Shift

variable [CommRing R] [CommRing S]

namespace Grid

variable {g : Grid A B R} {g' : Grid A B S} (f : R →+* S)
    (h : ∀ a j, f (g.point a j) = g'.point a j)

include h in
theorem map_columns (H : MvPolynomial (Fin 4) R) {rows : Exp4 → Prop}
    (i : (A × B) × Jet J) (s : Subtype rows) :
    f (g.columns J H rows i s) = g'.columns J (MvPolynomial.map f H) rows i s := by
  rw [columns, map_coeff_shift f (h i.1), map_mul, map_monomial, map_one, columns]

include h in
theorem map_S₁ (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    f (g.S₁ J r₁ r₂ i s) = g'.S₁ J r₁ r₂ i s := by
  cases s with
  | inl s => simpa [S₁] using map_columns f h 1 i s
  | inr => exact map_zero f

include h in
theorem map_S₂ (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    f (g.S₂ M k J r₁ r₂ i s) = g'.S₂ M k J r₁ r₂ i s := by
  cases s with
  | inl => exact map_zero f
  | inr s =>
    simpa [S₂, map_P] using map_columns f h (P M (X 0)^k) i s

/-- Coordinatewise congruence gives the same congruence for every ordinary Taylor entry. -/
theorem columns_modEq {g g' : Grid A B ℤ}
    (h : ∀ a j, g.point a j ≡ g'.point a j [ZMOD (q : ℤ)])
    (H : MvPolynomial (Fin 4) ℤ) {rows : Exp4 → Prop}
    (i : (A × B) × Jet J) (s : Subtype rows) :
    g.columns J H rows i s ≡ g'.columns J H rows i s [ZMOD (q : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  rw [columns, columns]
  have he : (fun j => (g.point i.1 j : ZMod q)) = (fun j => (g'.point i.1 j : ZMod q)) :=
    funext fun j => (ZMod.intCast_eq_intCast_iff _ _ _).mpr (h i.1 j)
  let φ := Int.castRingHom (ZMod q)
  change φ _ = φ _
  rw [map_coeff_shift φ (w := fun j => (g.point i.1 j : ZMod q)) (fun _ => rfl),
    map_coeff_shift φ (w := fun j => (g'.point i.1 j : ZMod q)) (fun _ => rfl), he]

theorem S₁_modEq {g g' : Grid A B ℤ}
    (h : ∀ a j, g.point a j ≡ g'.point a j [ZMOD (q : ℤ)])
    (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    g.S₁ J r₁ r₂ i s ≡ g'.S₁ J r₁ r₂ i s [ZMOD (q : ℤ)] := by
  cases s with
  | inl s => exact columns_modEq h 1 i s
  | inr => exact Int.ModEq.refl _

theorem S₂_modEq {g g' : Grid A B ℤ}
    (h : ∀ a j, g.point a j ≡ g'.point a j [ZMOD (q : ℤ)])
    (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    g.S₂ M k J r₁ r₂ i s ≡ g'.S₂ M k J r₁ r₂ i s [ZMOD (q : ℤ)] := by
  cases s with
  | inl => exact Int.ModEq.refl _
  | inr s => exact columns_modEq h (P M (X 0)^k) i s

end Grid

namespace Center

theorem map_grid {t N : ℕ} (c : A → Center t M) (d : B → Center t N)
    (f : R →+* S) (a : A × B) (j : Fin 4) :
    f ((grid R c d).point a j) = (grid S c d).point a j := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;> exact map_natCast _ _

theorem grid_intCast {t N : ℕ} (c : A → Center t M) (d : B → Center t N)
    (a : A × B) (j : Fin 4) :
    (grid ℤ c d).point a j = ((grid ℕ c d).point a j : ℤ) := by
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl <;> rfl

end Center

theorem helperGrid_columns_modEq {n m n' m' t b b' : ℕ}
    (h : Left t n m) (h' : Left t n' m') (hb : b ≤ m) (hb' : b' ≤ m')
    (hq : 0 < q) (hcop : q.Coprime t) (H : MvPolynomial (Fin 4) ℤ)
    {rows : Exp4 → Prop} (i : (Fin (b+1) × Fin (b'+1)) × Jet J) (s : Subtype rows) :
    (helperGrid h h' hb hb' ℤ hq hcop).columns J H rows i s ≡
      (targetGrid h h' hb hb' ℤ).columns J H rows i s [ZMOD (q : ℤ)] := by
  apply Grid.columns_modEq
  intro a j
  unfold targetGrid helperGrid
  rw [Center.grid_intCast, Center.grid_intCast, Int.natCast_modEq_iff]
  exact helperGrid_modEq h h' hb hb' hq hcop a j

end Singmaster.Products
