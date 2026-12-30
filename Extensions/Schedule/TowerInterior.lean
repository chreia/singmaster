module

public import Schedule.TowerPartition
public import Pascal.Numeric.Main

/-!
# The overlap estimate between two fixed powers
-/

@[expose] public section

namespace Singmaster.Overlap

open Finset

variable {t B K : ℕ}

/-- The middle range needs only the bit length of the analytic cutoff. -/
theorem interior_of_gap {u : ℕ} (hk : 2147483648 ≤ K)
    (hb : u*B ≤ K) (t : ℕ)
    (hgap : Numeric.Nearby.PairGap t B (2^u))
    (h₅ : ((leftPairs t).filter fun p => p.1 ≤ p.2^5).card ≤ K+2) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ K+(K+2)+K^10+2 := by
  let X := 2^u
  let A := (leftPairs t).filter fun p => p.2 < K
  let C := (leftPairs t).filter fun p => p.1 ≤ p.2^5
  let G := (leftPairs t).filter fun p => K ≤ p.2 ∧ p.2^5 < p.1 ∧ p.1 ≤ 2^K
  let Z := (leftPairs t).filter fun p => X ≤ p.2 ∧ p.1 ≤ p.2^B
  have cover : ((leftPairs t).filter fun p => p.1 ≤ p.2^B) ⊆ A ∪ C ∪ G ∪ Z := by
    rintro ⟨n,m⟩ hu
    obtain ⟨hl,hpow⟩ := mem_filter.mp hu
    change n ≤ m^B at hpow
    rcases lt_or_ge m X with h|h
    · refine mem_union_left _ ?_
      rcases lt_or_ge m K with hs|hs
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hl,hs⟩))
      rcases le_or_gt n (m^5) with h₁|h₁
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hl,h₁⟩))
      refine mem_union_right _ (mem_filter.mpr ⟨hl,hs,h₁,?_⟩)
      apply hpow.trans
      apply (Nat.pow_le_pow_left h.le B).trans
      unfold X
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) hb
    exact mem_union_right _ (mem_filter.mpr ⟨hl,h,hpow⟩)
  have hc : C.card ≤ K+2 :=
    h₅
  have hg : G.card ≤ K^10 := by
    exact count hk (t := t)
      (fun _ hx => mem_leftPairs.mp (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2.1)
      (fun _ hx => (mem_filter.mp hx).2.2.1)
      (fun _ hx => (mem_filter.mp hx).2.2.2)
  have hz : Z.card ≤ 2 := by
    apply Numeric.Nearby.count_two hgap
    exact fun {n m} hm => ⟨mem_leftPairs.mp (mem_filter.mp hm).1, (mem_filter.mp hm).2⟩
  have h₁ := (card_union_le A C).trans (Nat.add_le_add (small_card_le t K) hc)
  have h₂ := (card_union_le (A ∪ C) G).trans (Nat.add_le_add h₁ hg)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add h₂ hz))

theorem interior (hp : 0 < B) (hk : 2147483648 ≤ K)
    (hb : 2^(5000000*B)*B ≤ K) (h₅ : 2^(2^(5000000*5)) ≤ K) (t : ℕ) :
    ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ K+(K+2)+K^10+2 :=
  interior_of_gap hk hb t (Numeric.interior_pair_gap Numeric.power_gap_left hp)
    ((Numeric.finite_interior (by decide : 0 < 5) t).trans (Nat.add_le_add_right h₅ _))

end Singmaster.Overlap
