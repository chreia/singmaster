module

public import Pascal.Products.Blocks
public import Pascal.Products.Nodes

/-!
# Ordinary columns at target and helper families

The common multiplier of the two factorials determines the divisibility
of the second block. The only separation condition for helper labels is
that both maximum shifts be smaller than the modulus.
-/

@[expose] public section

namespace Singmaster.Products

open MvPolynomial

variable {A B : Type*} {t M N k J : ℕ} {r₁ r₂ : Exp4 → Prop}

namespace Center

/-- The four coordinates of a pair of families of rows. -/
def grid (R : Type*) [NatCast R] (c : A → Center t M) (d : B → Center t N) :
    Grid A B R where
  x a := ((c a).x : R)
  y b := ((d b).x : R)
  u a := ((c a.1).v : R)
  v a := ((d a.2).v : R)

theorem grid_graph (R : Type*) [CommRing R] (c : A → Center t M) (d : B → Center t N)
    (a : A × B) :
    let z := (grid R c d).point a
    z 2 * P N (z 1) = z 3 * P M (z 0) :=
  (c a.1).cross_mul (d a.2)

/-- The ordinary common factor is nonzero at every center in characteristic zero. -/
theorem P_ne_zero (R : Type*) [CommRing R] [CharZero R] (c : Center t M) :
    P M (c.x : R) ≠ 0 := by
  rw [P_natCast]
  exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr c.le_x).ne'

theorem grid_ranks (K : Type*) [Field K] [CharZero K] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (c : A → Center t M) (d : B → Center t N)
    (hx : Function.Injective (fun a => (c a).x))
    (hy : Function.Injective (fun b => (d b).x))
    (h₁ : ∀ s, Row (Fintype.card A) (Fintype.card B) J s → r₁ s)
    (h₂ : ∀ s, Row (Fintype.card A) (Fintype.card B) J s → r₂ s) :
    (grid K c d).Ranks M k J r₁ r₂ :=
  (grid K c d).ranks (Nat.cast_injective.comp hx) (Nat.cast_injective.comp hy)
    (fun a => (c a).P_ne_zero K) h₁ h₂

/-- The common factor keeps at least k-J powers of t on every Taylor column. -/
theorem S₂_dvd (R : Type*) [CommRing R] (c : A → Center t M) (d : B → Center t N)
    (i : (A × B) × Jet J) (s : Subtype r₁ ⊕ Subtype r₂) :
    (t : R)^(k-J) ∣ (grid R c d).S₂ M k J r₁ r₂ i s := by
  cases s with
  | inl => exact dvd_zero _
  | inr p =>
    exact pow_dvd_taylor_P 0 (monomial p.1 1) ((grid R c d).point i.1)
      (by change (t : R) ∣ P M ((c i.1.1).x : R)
          rw [(c i.1.1).P_eq]
          exact dvd_mul_right _ _) i.2.2

end Center

section Pair

variable {n m n' m' b b' q : ℕ} (h : Left t n m) (h' : Left t n' m')
  (hb : b ≤ m) (hb' : b' ≤ m')

def targetGrid (R : Type*) [NatCast R] :
    Grid (Fin (b+1)) (Fin (b'+1)) R :=
  Center.grid R (targetRow h hb) (targetRow h' hb')

def helperGrid (R : Type*) [NatCast R] (hq : 0 < q) (hcop : q.Coprime t) :
    Grid (Fin (b+1)) (Fin (b'+1)) R :=
  Center.grid R
    (fun a => (targetRow h hb a).lift (by have := h.1.1; omega) hq hcop)
    (fun a => (targetRow h' hb' a).lift (by have := h'.1.1; omega) hq hcop)

theorem targetGrid_ranks (K : Type*) [Field K] [CharZero K]
    (h₁ : ∀ s, Row (b+1) (b'+1) J s → r₁ s)
    (h₂ : ∀ s, Row (b+1) (b'+1) J s → r₂ s) :
    (targetGrid h h' hb hb' K).Ranks (m+b) k J r₁ r₂ :=
  Center.grid_ranks K _ _ (targetRow_injective h hb) (targetRow_injective h' hb')
    (by simpa only [Fintype.card_fin] using h₁) (by simpa only [Fintype.card_fin] using h₂)

theorem helperGrid_ranks (K : Type*) [Field K] [CharZero K]
    (hq : b < q) (hq' : b' < q) (hcop : q.Coprime t)
    (h₁ : ∀ s, Row (b+1) (b'+1) J s → r₁ s)
    (h₂ : ∀ s, Row (b+1) (b'+1) J s → r₂ s) :
    (helperGrid h h' hb hb' K (by omega) hcop).Ranks (m+b) k J r₁ r₂ :=
  Center.grid_ranks K _ _ (lift_injective h hb hq hcop) (lift_injective h' hb' hq' hcop)
    (by simpa only [Fintype.card_fin] using h₁) (by simpa only [Fintype.card_fin] using h₂)

theorem helperGrid_modEq (hq : 0 < q) (hcop : q.Coprime t)
    (a : Fin (b+1) × Fin (b'+1)) (j : Fin 4) :
    (helperGrid h h' hb hb' ℕ hq hcop).point a j ≡
      (targetGrid h h' hb hb' ℕ).point a j [MOD q] := by
  obtain ⟨_, _, _, hx, hu⟩ :=
    (targetRow h hb a.1).lift_spec (by have := h.1.1; omega) hq hcop
  obtain ⟨_, _, _, hy, hv⟩ :=
    (targetRow h' hb' a.2).lift_spec (by have := h'.1.1; omega) hq hcop
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl | rfl
  · exact hx
  · exact hy
  · exact hu
  · exact hv

end Pair

end Singmaster.Products
