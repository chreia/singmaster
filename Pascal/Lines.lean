module

public import Pascal.Inputs
public import Pascal.Gap
public import Pascal.Powers

@[expose] public section

namespace Singmaster

open Finset

private theorem Left.divides_product {t n k : ℕ} (h : Left t n k) :
    t ∣ n.descFactorial k := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, h.1.2.2]
  exact dvd_mul_left t _

theorem sparseLines_of_allocation (ha : AllocationLines) : SparseLines := by
  obtain ⟨C, hC, hand⟩ := ha
  refine ⟨C, hC, ?_⟩
  intro t n N k m hn hN hCk hkm hk hm
  have hk₅ := (Nat.pow_le_pow_right hn.1.1 hC).trans_lt hk
  have hm₅ := (Nat.pow_le_pow_right hN.1.1 hC).trans_lt hm
  have hgap := row_gap hn hN hkm le_rfl (by omega) hm₅
  exact hand hCk hkm (by omega) hk hm hn.divides_product hN.divides_product
    (allocation_power_bound hn hN (by omega) hkm hk₅ hm₅)

/-- The rows left over after counting small lower indices and the interior. -/
def sparsePairs (t C : ℕ) : Finset (ℕ × ℕ) :=
  (leftPairs t).filter fun p => C ≤ p.2 ∧ p.2 ^ C < p.1

@[simp] theorem mem_sparsePairs {t C n k : ℕ} :
    (n, k) ∈ sparsePairs t C ↔ Left t n k ∧ C ≤ k ∧ k ^ C < n := by
  simp only [sparsePairs, mem_filter, mem_leftPairs]

private theorem row_lower {t N M r l : ℕ} (h : Left t N M) (hr : Left t r l)
    (hl : l ≤ M) (hM : 4 ≤ M) (hN : M ^ 5 < N) : M ^ 5 < r := by
  rcases hl.eq_or_lt with h' | h'
  · subst l
    exact hN.trans_eq (h.unique_row hr)
  · exact hN.trans ((Nat.le_add_right _ _).trans_lt (row_gap hr h h' le_rfl hM hN))

private theorem exclude_one_line {t C M N n k r l : ℕ} {v : ℕ × ℕ}
    (hn : Left t n k) (hr : Left t r l) (hkl : k < l)
    (hl : l ≤ M) (hC : 5 ≤ C) (hM : C ≤ M) (hr₅ : M ^ 5 < r)
    (hnv : NearLine C M n N v) (hrv : NearLine C M r N v) : False := by
  have hg := row_gap hn hr hkl hl (by omega) hr₅
  obtain ⟨ha, _, _, _, htop, _⟩ := hnv
  have hbot := hrv.2.2.2.2.2
  have hscale : C * M ≤ M ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right M hM
  have hle : 2 * M ^ 2 ≤ v.1 * (2 * M ^ 2) :=
    Nat.le_mul_of_pos_left _ ha
  have hlt := Nat.mul_lt_mul_of_pos_left hg ha
  rw [Nat.left_distrib] at hlt
  omega

/-- Points with the same label agree. Here the chosen reference has the
largest lower index among all the sparse points being counted. -/
theorem label_unique {t C M N n k r l : ℕ} {v : ℕ × ℕ}
    (h : Left t N M) (hn : Left t n k) (hr : Left t r l)
    (hk : k ≤ M) (hl : l ≤ M) (hC : 5 ≤ C) (hM : C ≤ M) (hN : M ^ 5 < N)
    (hnv : NearLine C M n N v) (hrv : NearLine C M r N v) :
    (n, k) = (r, l) := by
  have hM₄ : 4 ≤ M := by omega
  rcases lt_trichotomy k l with hkl | hkl | hkl
  · exact (exclude_one_line hn hr hkl hl hC hM (row_lower h hr hl hM₄ hN) hnv hrv).elim
  · subst l
    exact Prod.ext (hn.unique_row hr) rfl
  · exact (exclude_one_line hr hn hkl hk hC hM (row_lower h hn hk hM₄ hN) hrv hnv).elim

/-- Simultaneous counting. All the points are compared with one reference and
no two of the resulting intervals with the same label can contain distinct rows. -/
theorem sparse_card_le (t C : ℕ) (hC : 5 ≤ C)
    (hlines : ∀ {n N k m : ℕ}, Left t n k → Left t N m →
      C ≤ k → k < m → k ^ C < n → m ^ C < N → ∃ v, NearLine C m n N v) :
    (sparsePairs t C).card ≤ (C + 1) ^ 2 := by
  classical
  rcases (sparsePairs t C).eq_empty_or_nonempty with he | hs
  · simp [he]
  obtain ⟨⟨N, M⟩, hNM, hmax⟩ := exists_max_image _ Prod.snd hs
  obtain ⟨hN, hM, hb⟩ := mem_sparsePairs.mp hNM
  have hN₅ := (Nat.pow_le_pow_right hN.1.1 hC).trans_lt hb
  have hex : ∀ p ∈ sparsePairs t C, ∃ v, NearLine C M p.1 N v := by
    rintro ⟨n, k⟩ h
    have hkm : k ≤ M := hmax _ h
    obtain ⟨hn, hk, hn'⟩ := mem_sparsePairs.mp h
    rcases hkm.eq_or_lt with heq | hlt
    · subst k
      have hr := hn.unique_row hN
      subst n
      exact ⟨(1, 1), by simp [NearLine, show 1 ≤ C by omega]⟩
    · exact hlines hn hN hk hlt hn' hb
  let label (p : ℕ × ℕ) :=
    if h : p ∈ sparsePairs t C then Classical.choose (hex p h) else (0, 0)
  have spec (p : ℕ × ℕ) (hp : p ∈ sparsePairs t C) : NearLine C M p.1 N (label p) := by
    dsimp only [label]
    rw [dite_eq_left hp]
    exact Classical.choose_spec (hex p hp)

  calc
    _ ≤ ((range (C + 1)) ×ˢ (range (C + 1))).card := by
      apply Finset.card_le_card_of_injOn label
      · intro p hp
        have hv := spec p hp
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hv.2.1),
          mem_range.mpr (Nat.lt_succ_of_le hv.2.2.2.1)⟩
      · rintro ⟨n, k⟩ hn ⟨r, l⟩ hr heq
        have hv := spec _ hn
        rw [heq] at hv
        exact label_unique hN (mem_sparsePairs.mp hn).1 (mem_sparsePairs.mp hr).1
          (hmax _ hn) (hmax _ hr) hC hM hN₅ hv (spec _ hr)
    _ = _ := by rw [card_product, card_range, Nat.pow_two]

end Singmaster

