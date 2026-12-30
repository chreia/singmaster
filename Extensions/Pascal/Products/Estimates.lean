module

public import Pascal.Products.Saving

/-!
# Ordinary target estimates for the repeated construction

The short interpolation rows, the two probe blocks, the common divisor
and the height saving are checked at the same arithmetic centers.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {A B : Type*} {t M N L k u J C D a e : ℕ}

def firstRows (M N e L u D : ℕ) :=
  WeightedRow (weights4 M N e) (firstCut L u D (scale4 M N e))

def secondRows (M N e L u C : ℕ) :=
  WeightedRow (weights4 M N e) ((C+2)*(L*u)*scale4 M N e)

abbrev Probe (M N e L u C D : ℕ) :=
  Subtype (firstRows M N e L u D) ⊕ Subtype (secondRows M N e L u C)

theorem scale4_pos (hM : 0 < M) (hN : 0 < N) (he : 0 < e) :
    0 < scale4 M N e := Nat.mul_pos (Nat.mul_pos hM hN) he

theorem weights4_first (M N e : ℕ) :
    weights4 M N e 0 * M = scale4 M N e := by
  change N * e * M = M * N * e
  ac_rfl

namespace Grid

variable (g : Grid A B ℤ)

noncomputable def firstEntry (M N e L u C D : ℕ) (i : (A × B) × Jet J)
    (p : Probe M N e L u C D) : ℤ :=
  g.S₁ J (firstRows M N e L u D) (secondRows M N e L u C) i p

noncomputable def secondEntry (M N e L k u C D : ℕ) (i : (A × B) × Jet J)
    (p : Probe M N e L u C D) : ℤ :=
  g.S₂ M (exponent L k u J D) J (firstRows M N e L u D) (secondRows M N e L u C) i p

/-- The repeated target bounds, including the interpolation matrix. -/
structure TargetEstimates [Fintype A] [Fintype B] (M N e L k u J C D a t : ℕ) : Prop where
  small : ∀ (i : (A × B) × Jet J) p,
    (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J) i p).natAbs ^ a ≤
      t^(3*(J+1))
  first : ∀ (i : (A × B) × Jet J) p,
    (g.firstEntry M N e L u C D i p).natAbs ^ 3 ≤ t^((3*D-1)*(L*u))
  second : ∀ (i : (A × B) × Jet J) p,
    (g.secondEntry M N e L k u C D i p).natAbs ≤ t^(2*(D+C+2)*(L*u))
  divisor : ∀ (i : (A × B) × Jet J) p,
    (t : ℤ)^(exponent L k u J D-J) ∣ g.secondEntry M N e L k u C D i p
  saving : ∀ (i : (A × B) × Jet J) p,
    (g.firstEntry M N e L u C D i p).natAbs ^ 30 * t^(7*(L*u)) ≤
      (t^(exponent L k u J D-J))^30

end Grid

theorem Center.target_estimates [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (c : A → Center t M) (f : B → Center t N)
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (ht : 0 < t)
    (b : Budget L k u J C D) (ha : 6*D ≤ a)
    (hz : ∀ i, CoordinateBound (weights4 M N e) (scale4 M N e * a) (t^(a+1))
      ((grid ℕ c f).point i))
    (hs : ∀ i, CoordinateBound (weights4 (Fintype.card A) (Fintype.card B) 1)
      (scale4 (Fintype.card A) (Fintype.card B) 1 * a) t ((grid ℕ c f).point i)) :
    (grid ℤ c f).TargetEstimates M N e L k u J C D a t := by
  have hS := scale4_pos hM hN he
  have hapos : 0 < a := by have := b.divisor; omega
  have hi (i : (A × B) × Jet J) (p : Probe M N e L u C D) :
      ((grid ℤ c f).firstEntry M N e L u C D i p).natAbs ^ 3 ≤ t^((3*D-1)*(L*u)) :=
    first_height b.divisor ha hS ht
      (S₁_le c f i (Nat.pow_pos ht) (hz i.1) (Nat.mul_pos hS hapos) p)
  refine ⟨?_, hi, ?_, fun i p => S₂_dvd ℤ c f i p,
    fun i p => height_saving b ht (hi i p)⟩
  · intro i p
    have hfit := weights4_fits (le_refl (Fintype.card A)) (le_refl (Fintype.card B))
      (by decide : 0 < 1)
    have hp := columns_le c f i ht (hs i.1) p (p.2.weight hfit)
    have hsmall := scale4_pos (Fintype.card_pos (α := A)) (Fintype.card_pos (α := B))
      (by decide : 0 < 1)
    apply (Nat.pow_le_pow_iff_left hsmall.ne').mp
    rw [← pow_mul, ← pow_mul, mul_comm a]
    exact hp
  · intro i p
    have hp := S₂_le (k := exponent L k u J D) c f i (Nat.pow_pos ht) (hz i.1)
      (Nat.mul_pos hS hapos) p
    rw [weights4_first] at hp
    exact second_height hapos hS ht hp

theorem target_estimates {n m n' m' b b' r : ℕ}
    (h : Left t n m) (h' : Left t n' m')
    (w : Window n m b r) (w' : Window n' m' b' r)
    (he : 0 < e) (h₁ : 2*a+1 ≤ r) (h₂ : 2*e+1 ≤ r)
    (budget : Budget L k u J C D) (ha : 6*D ≤ a) :
    (targetGrid h h' w.le w'.le ℤ).TargetEstimates (m+b) (m'+b') e L k u J C D a t := by
  have ht : 0 < t := h.1.2.2 ▸ Nat.choose_pos h.1.2.1.le
  refine Center.target_estimates (targetRow h w.le) (targetRow h' w'.le)
    (by have := h.1.1; omega) (by have := h'.1.1; omega) he ht budget ha ?_ ?_
  · intro i
    obtain ⟨hx, hv⟩ := w.full_bounds h h₁ h₂ i.1
    obtain ⟨hy, hv'⟩ := w'.full_bounds h' h₁ h₂ i.2
    exact coordinateBound_four hx hy hv hv'
  · intro i
    obtain ⟨hx, hv⟩ := w.short_bounds h h₁ i.1
    obtain ⟨hy, hv'⟩ := w'.short_bounds h' h₁ i.2
    rw [Fintype.card_fin, Fintype.card_fin]
    apply coordinateBound_four hx hy
    · rw [Nat.one_mul]
      exact hv
    · rw [Nat.one_mul]
      exact hv'

end Singmaster.Products
