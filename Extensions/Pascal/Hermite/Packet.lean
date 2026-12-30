module

public import Pascal.Hermite.Pivots

/-!
# Rank cost of an elementary Hermite layer

Retaining k out of m nodes and restricting the initial aperture from
A to A' leaves kν times the smaller packet dimension in a common
kernel for all integer shifts. The inverse is the same construction
with the starting mask translated along the line.
-/

@[expose] public section

namespace Singmaster.Hermite

open Singmaster.Transport Singmaster.Packet Module

variable {m ν p k D A A' : ℕ} [Fact p.Prime]

noncomputable def lineLoss (p D A A' m k ν : ℕ) [Fact p.Prime] : ℕ :=
  m*ν * Fintype.card (Allowed p (D*p) A) - k*ν * Fintype.card (Allowed p (D*p) A')

private theorem pivots_loss {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {δ : (Index m ν → Allowed p (D*p) A → ZMod p) →ₗ[ZMod p] W}
    {π : (Index m ν → Allowed p (D*p) A → ZMod p) →ₗ[ZMod p]
      (Index k ν → Allowed p (D*p) A' → ZMod p)} (h : Pivots δ π) :
    finrank (ZMod p) δ.range ≤ lineLoss p D A A' m k ν := by
  have hh := h.rank
  rw [finrank_pi, finrank_pi_fintype] at hh
  simp only [finrank_pi, Finset.sum_const, Finset.card_univ, smul_eq_mul, Index,
    Fintype.card_prod, Fintype.card_fin] at hh
  unfold lineLoss
  omega

theorem rank_all (g : Mask) (b : Bool) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    finrank (ZMod p) (allShifts p D A m ν g b).range ≤ lineLoss p D A A' m k ν :=
  pivots_loss (all_pivots g b hk hp hd hA)

theorem rank_line (g : Mask) (b : Bool) (t : ℤ) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    error (maskSection p (D*p) A) (lineList m ν g b 0) (lineList m ν g b t)
      (num m ν t) ≤ lineLoss p D A A' m k ν :=
  pivots_loss (line_pivots g b t hk hp hd hA)

private theorem move_start (m ν : ℕ) (g : Mask) (b : Bool) (s t : ℤ) :
    lineList m ν (g * Mask.axis b t) b s = lineList m ν g b (s+t) := by
  funext i
  rw [lineList, lineList, mul_assoc, Mask.axis_comm, ← Mask.axis_add, add_assoc]

theorem rank_back (g : Mask) (b : Bool) (t : ℤ) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    error (maskSection p (D*p) A) (lineList m ν g b t) (lineList m ν g b 0)
      (num m ν (-t)) ≤ lineLoss p D A A' m k ν := by
  have h := rank_line (g * Mask.axis b t) b (-t) hk hp hd hA
  rwa [move_start, move_start, zero_add, neg_add_cancel] at h

theorem lineCost (B : ℕ) (hk : k ≤ m) (hp : m ≤ p)
    (hd : k*ν + D ≤ m*ν) (hA : A'+ν*p ≤ A) :
    LineCost (maskSection p (D*p) A) (layer m ν) B
      ((2+m+B)^(12*m*ν)) (lineLoss p D A A' m k ν) := by
  intro g b t ht
  exact ⟨layer_height _ _ ht, rank_line g b t hk hp hd hA, rank_back g b t hk hp hd hA⟩

end Singmaster.Hermite
