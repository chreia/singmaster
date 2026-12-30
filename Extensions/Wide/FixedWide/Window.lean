module

public import Wide.FixedWide.Pair

/-!
# Nonvanishing at a full window of a long axis and one short center
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Elimination Singmaster.Graph
  Singmaster.Products Slot MvPolynomial

variable {p m k n N D t b : ℕ} [Fact p.Prime]

theorem exists_tight (h : Left t n m) (H : Left t N k) (hb : b ≤ m)
    (hk : 2 ≤ k) (hm : 375*(contactBudget*k)+3200 ≤ m+b)
    (hp : Grid.transferThreshold contactBudget (m+b) k n N < p)
    (hp' : 3200*3200 ≤ p)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ a c : Jet (ZMod p), Pair.Second.Paired p (m+b) k D (Pair.totalBudget contactBudget D) a c ∧
      ∀ (i : Fin (b+1)) (j : Fin 1),
        centerMap p (RingHom.id (ZMod p)) (targetRow h hb i)
          (targetRow H (Nat.zero_le k) j) 0 a ≠ 0 := by
  let v (i : Fin (b+1) × Fin 1) :=
    Pair.centerPoint p (targetRow h hb i.1) (targetRow H (Nat.zero_le k) i.2)
  have hn : m+b ≤ n := by have := h.2; omega
  have hN : k ≤ N := H.1.2.1.le
  have hw : Grid.inWindow (m+b) k n N Finset.univ (fun i => (v i (.inl x), v i (.inl y))) := by
    intro i _
    refine ⟨i.1.val,i.2.val, by omega,by omega,?_⟩
    simp only [v, Pair.centerPoint, Sum.elim_inl, mark, rows, point, W.nat_lo, targetRow_x]
  have hT : (Finset.univ : Finset (Fin (b+1) × Fin 1)).card < Fintype.card (ZMod p) :=
    Grid.window_card_lt (a := b) (b := 0) _ h.1.1 H.1.1 (max_lt_iff.mp hp).1
  have hu : ∀ i ∈ Finset.univ, v i (.inr x) ≠ 0 := by
    intro i hi
    have hg := Grid.good_axis contactBudget_pos (max_lt_iff.mp hp).1 hn hw 1 i hi
    simp only [v, Pair.centerPoint, Sum.elim_inl, Sum.elim_inr, mark, rows, point,
      W.nat_lo] at hg ⊢
    rw [Affine.axis, pow_one, map_P, Grid.atPoint_X, Grid.xy_zero, Center.P_eq] at hg
    exact right_ne_zero_of_mul hg
  obtain ⟨a,c,hac,he⟩ := exists_pair (v := v) hk hm hn hN hp hp' hw hD hT hu
  refine ⟨a,c,hac,fun i j => ?_⟩
  rw [← Pair.eval_centerPoint]
  exact he (i,j) (Finset.mem_univ _)

theorem exists_window (h : Left t n m) (H : Left t N k) (hb : b ≤ m)
    (hk : 2 ≤ k) (hm : 375*(contactBudget*k)+3200 ≤ m+b)
    (hp : Grid.transferThreshold contactBudget (m+b) k n N < p)
    (hp' : 3200*3200 ≤ p)
    (hD : 6*contactBudget+6 ≤ D) :
    ∃ a c : Jet (ZMod p), Pair.Paired p (m+b) k D (Pair.totalBudget contactBudget D) a c ∧
      ∀ (i : Fin (b+1)) (j : Fin 1),
        centerMap p (RingHom.id (ZMod p)) (targetRow h hb i)
          (targetRow H (Nat.zero_le k) j) 0 a ≠ 0 := by
  obtain ⟨a,c,hac,he⟩ := exists_tight h H hb hk hm hp hp' hD
  exact ⟨a,c,⟨hac.1.1,hac.2⟩,he⟩

end Singmaster.FixedWide
