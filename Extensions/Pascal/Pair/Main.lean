module

public import Pascal.Pair.Bridge
public import Pascal.Graph.Center

/-!
# Uniform pairs for the shifted target windows

The first representative has row weight at most D+376. The second is
divisible by the first product to the power D+382. Both represent the
same graph jets and the first avoids the entire finite family of targets.
-/

@[expose] public section

namespace Singmaster.Pair

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph
  Singmaster.Products Slot MvPolynomial

variable {τ : Type*} {p M₁ M₂ m n N D : ℕ} [Fact p.Prime]

theorem contactBudget_ge : 2 ≤ contactBudget := by decide

omit [Fact p.Prime] in
private theorem transfer_sizes {A : ℕ} (hA : 2 ≤ A) (hM₁ : 1000 ≤ M₁)
    (hM : M₁ ≤ M₂) (hlarge : 2500*A ≤ M₂)
    (hp : Grid.transferThreshold A M₁ M₂ n N < p) :
    M₁ ≤ p ∧ M₂ ≤ p ∧ 3200*3200 ≤ p := by
  have h₀ : 4*M₁*M₂ < p := (max_lt_iff.mp (max_lt_iff.mp hp).1).1
  have h₁ : M₂ ≤ 4*M₁*M₂ := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : 4000*5000 ≤ 4*M₁*M₂ := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The first two base values specify the target window. Any values of the
other six coordinates are allowed, with the first quotient base nonzero. -/
theorem exists_pair {T : Finset τ} {u : τ → Increment → ZMod p}
    (hM₁ : 1000 ≤ M₁) (hM : M₁ ≤ M₂)
    (hlarge : 2500 * contactBudget ≤ M₂) (hm : M₂ ≤ 2*m)
    (hp : Grid.transferThreshold contactBudget M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hfar : ¬ ∃ w, NearLine (200 * contactBudget) m n N w)
    (hw : Grid.inWindow M₁ M₂ n N T (fun t => (u t (.inl x), u t (.inl y))))
    (hT : T.card < Fintype.card (ZMod p)) (hu : ∀ t ∈ T, u t (.inr x) ≠ 0)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ a b : Jet (ZMod p), Paired p M₁ M₂ D (totalBudget contactBudget D) a b ∧
      ∀ t ∈ T, eval (u t) a ≠ 0 := by
  obtain ⟨h₁p,h₂p,hp'⟩ := transfer_sizes contactBudget_ge hM₁ hM hlarge hp
  obtain ⟨f,hf,hb,hr⟩ := exists_shifted_replacement hM₁ (hM₁.trans hM) h₁p h₂p
  have h₁ : 0 < M₁ := (show 0 < 1000 by decide).trans_le hM₁
  have h₂ := h₁.trans_le hM
  obtain ⟨c⟩ := eliminate hp' h₁ h₂ hf hb
  obtain ⟨g⟩ := Grid.transfer_translates c.ne_zero c.degree_left c.degree_right
    contactBudget_pos hM hlarge hm hp hn hN hfar hw hT D
  exact of_transfer c g h₁ h₂ hD hr hT hu
    (Grid.good_axis contactBudget_pos (max_lt_iff.mp hp).1 hn hw 1)

variable {g : ℕ}

/-- The eight slots of two integral centers, reduced in characteristic p. -/
noncomputable def centerPoint (p : ℕ) [Fact p.Prime] (c : Center g M₁) (d : Center g M₂) :
    Increment → ZMod p :=
  Sum.elim (mark p c.x d.x) (mark p c.v d.v)

theorem eval_centerPoint (c : Center g M₁) (d : Center g M₂) :
    eval (centerPoint p c d) = centerMap p (RingHom.id (ZMod p)) c d 0 := by
  have hzero (s : Slot) : W.teich p ((0 : Point (ZMod p)) s) = 0 := rfl
  simp only [centerMap, hzero, add_zero]
  rfl

/-- The good first axis forces the first quotient to be nonzero as well. -/
private theorem quotient_ne_zero (c : Center g M₁) {r : ZMod p}
    (h : Grid.atPoint (c.x : ZMod p) r (Affine.axis (ZMod p) 0 M₁ 1) ≠ 0) :
    (c.v : ZMod p) ≠ 0 := by
  rw [Affine.axis, pow_one, map_P, Grid.atPoint_X, Grid.xy_zero, c.P_eq] at h
  exact right_ne_zero_of_mul h

theorem exists_centers {T : Finset τ} (c : τ → Center g M₁) (d : τ → Center g M₂)
    (hM₁ : 1000 ≤ M₁) (hM : M₁ ≤ M₂)
    (hlarge : 2500 * contactBudget ≤ M₂) (hm : M₂ ≤ 2*m)
    (hp : Grid.transferThreshold contactBudget M₁ M₂ n N < p)
    (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hfar : ¬ ∃ w, NearLine (200 * contactBudget) m n N w)
    (hw : Grid.inWindow M₁ M₂ n N T (fun t => (((c t).x : ZMod p), ((d t).x : ZMod p))))
    (hT : T.card < Fintype.card (ZMod p)) (hD : 6*contactBudget+6 ≤ D) :
    ∃ a b : Jet (ZMod p), Paired p M₁ M₂ D (totalBudget contactBudget D) a b ∧
      ∀ t ∈ T, centerMap p (RingHom.id (ZMod p)) (c t) (d t) 0 a ≠ 0 := by
  let u := fun t => centerPoint p (c t) (d t)
  have hw' : Grid.inWindow M₁ M₂ n N T (fun t => (u t (.inl x), u t (.inl y))) := by
    simpa only [u, centerPoint, Sum.elim_inl, mark, rows, point, W.nat_lo] using hw
  have hg := Grid.good_axis contactBudget_pos (max_lt_iff.mp hp).1 hn hw 1
  have hu : ∀ t ∈ T, u t (.inr x) ≠ 0 := by
    intro t ht
    simp only [u, centerPoint, Sum.elim_inr, mark, rows, point, W.nat_lo]
    exact quotient_ne_zero (c t) (r := (d t).x) (hg t ht)
  obtain ⟨a,b,hab,he⟩ := exists_pair (u := u) hM₁ hM hlarge hm hp hn hN hfar hw' hT hu hD
  exact ⟨a,b,hab,fun t ht => by rw [← eval_centerPoint]; exact he t ht⟩

variable {t k r s : ℕ}

/-- All target shifts of the two representations, with independent extra
lengths. The degree budgets do not depend on these extra lengths. -/
theorem exists_window (h : Left t n k) (H : Left t N m) (hr : r ≤ k) (hs : s ≤ m)
    (hk : 1000 ≤ k+r) (hM : k+r ≤ m+s) (hlarge : 2500 * contactBudget ≤ m+s)
    (hp : Grid.transferThreshold contactBudget (k+r) (m+s) n N < p)
    (hfar : ¬ ∃ w, NearLine (200 * contactBudget) m n N w)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ a b : Jet (ZMod p), Paired p (k+r) (m+s) D (totalBudget contactBudget D) a b ∧
      ∀ (i : Fin (r+1)) (j : Fin (s+1)),
        centerMap p (RingHom.id (ZMod p)) (targetRow h hr i) (targetRow H hs j) 0 a ≠ 0 := by
  have hn : k+r ≤ n := by have := h.2; omega
  have hN : m+s ≤ N := by have := H.2; omega
  have hw := Grid.windowPoint_mem (ZMod p) k m n N r s
  have hT := Grid.window_card_lt (ZMod p) h.1.1 H.1.1 (max_lt_iff.mp hp).1
  obtain ⟨a,b,hab,he⟩ := exists_centers
    (fun z : Fin (r+1) × Fin (s+1) => targetRow h hr z.1)
    (fun z => targetRow H hs z.2)
    hk hM hlarge (by omega) hp hn hN hfar hw hT hD
  exact ⟨a,b,hab,fun i j => he (i,j) (Finset.mem_univ _)⟩

section Floor

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R] [FloorSemiring R]
    {δ : R}

/-- A uniform pair on the prescribed proportional windows. -/
theorem exists_floorTargets (h : Left t n k) (H : Left t N m) (hkm : k ≤ m)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hk : 1000 ≤ k) (hlarge : 2500 * contactBudget ≤ m)
    (hp : Grid.transferThreshold contactBudget (k+⌊δ * k⌋₊) (m+⌊δ * m⌋₊) n N < p)
    (hfar : ¬ ∃ w, NearLine (200 * contactBudget) m n N w)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ a b : Jet (ZMod p),
      Paired p (k+⌊δ * k⌋₊) (m+⌊δ * m⌋₊) D (totalBudget contactBudget D) a b ∧
      ∀ (i : Fin (⌊δ * k⌋₊+1)) (j : Fin (⌊δ * m⌋₊+1)),
        centerMap p (RingHom.id (ZMod p)) (floorTarget h hδ i) (floorTarget H hδ j) 0 a ≠ 0 := by
  have hab : ⌊δ * k⌋₊ ≤ ⌊δ * m⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkm) hδ₀)
  exact exists_window h H (extra_le hδ _) (extra_le hδ _) (hk.trans (Nat.le_add_right _ _))
    (Nat.add_le_add hkm hab) (hlarge.trans (Nat.le_add_right _ _)) hp hfar hD

end Floor

end Singmaster.Pair
