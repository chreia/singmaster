module

public import Pascal.Graph.Shifts

/-!
# Integral centers and their base increments

At weight less than p no positive increment contributes. Any four base
increments in an ideal J with J^p = 0 can be inserted, including independent
indeterminates in the truncated Taylor ring.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n g : ℕ} {K R : Type*} [CommRing K] [CommRing R]
variable [Fact p.Prime] [CharP K p] [CharP R p]

/-- Evaluation at four independent pairs. Their order is X₁,X₂,V₁,V₂. -/
noncomputable def evaluate (φ : K →+* R) (a b u v : W p R) : Jet K →+* R :=
  eval₂Hom φ (Sum.elim (rows a b) (rows u v))

theorem onGraph_evaluate (φ : K →+* R) {a b u v : W p R}
    (h : Small (u * P n b - v * P m a)) :
    OnGraph p m n (evaluate φ a b u v) := by
  let ψ := evaluate φ a b u v
  have ha : W.map ψ (xW p) = a := by
    ext <;> simp only [W.map_lo, W.map_hi, xW, ψ, evaluate, eval₂Hom_X', Sum.elim_inl,
      rows, point]
  have hb : W.map ψ (yW p) = b := by
    ext <;> simp only [W.map_lo, W.map_hi, yW, ψ, evaluate, eval₂Hom_X', Sum.elim_inl,
      rows, point]
  have hu : W.map ψ (uW p) = u := by
    ext <;> simp only [W.map_lo, W.map_hi, uW, ψ, evaluate, eval₂Hom_X', Sum.elim_inr,
      rows, point]
  have hv : W.map ψ (vW p) = v := by
    ext <;> simp only [W.map_lo, W.map_hi, vW, ψ, evaluate, eval₂Hom_X', Sum.elim_inr,
      rows, point]
  unfold OnGraph
  rw [ha,hb,hu,hv]
  exact h

noncomputable def centerMap (p : ℕ) [Fact p.Prime] [CharP R p] (φ : K →+* R)
    (c : Center g m) (d : Center g n) (t : Point R) : Jet K →+* R :=
  evaluate φ ((c.x : W p R) + W.teich p (t x)) ((d.x : W p R) + W.teich p (t y))
    ((c.v : W p R) + W.teich p (t z)) ((d.v : W p R) + W.teich p (t w))

theorem centerMap_onGraph (φ : K →+* R) (c : Center g m) (d : Center g n)
    (t : Point R) {J : Ideal R} (hJ : J^p = ⊥) (ht : ∀ i, t i ∈ J) :
    OnGraph p m n (centerMap p φ c d t) := by
  have he (a : ℕ) (s : Slot) :
      (a : W p R) + W.teich p (t s) - (a : W p R) ∈ jetIdeal J hJ := by
    rw [add_sub_cancel_left]
    exact ⟨ht s,rfl⟩
  exact onGraph_evaluate φ (graph_center hJ (c.cross_mul d)
    (he _ x) (he _ y) (he _ z) (he _ w))

omit [CharP K p] in
theorem map_center {S : Type*} [CommRing S] [CharP S p]
    (φ : K →+* R) (ψ : R →+* S) (c : Center g m) (d : Center g n) (t : Point R) :
    ψ.comp (centerMap p φ c d t) = centerMap p (ψ.comp φ) c d (ψ ∘ t) := by
  have move (j : ℕ) (i : Slot) :
      W.map ψ ((j : W p R) + W.teich p (t i)) =
        (j : W p S) + W.teich p (ψ (t i)) := by
    rw [map_add, map_natCast]
    congr 1
    ext <;> simp [W.teich]
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, centerMap, evaluate, eval₂Hom_C]
  · intro i
    cases i with
    | inl i =>
      simp only [RingHom.comp_apply, centerMap, evaluate, eval₂Hom_X', Sum.elim_inl]
      exact congrFun ((map_rows ψ _ _).trans (congrArg₂ rows (move _ _) (move _ _))) i
    | inr i =>
      simp only [RingHom.comp_apply, centerMap, evaluate, eval₂Hom_X', Sum.elim_inr]
      exact congrFun ((map_rows ψ _ _).trans (congrArg₂ rows (move _ _) (move _ _))) i

end Singmaster.Graph

