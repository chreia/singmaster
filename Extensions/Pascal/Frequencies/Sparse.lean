module

public import Pascal.Frequencies.Counts
public import Columns.Tail

/-!
# Sparse uniqueness bounds the number of repetitions

At most one position per value can lie outside the polynomial row bound.
All other positions fit in a rectangle with at most log₂ X minus one
columns. The exceptional initial values can be included by extending
the row bound to the threshold for sparse uniqueness.
-/

@[expose] public section

namespace Singmaster.Frequencies

open Finset

variable {D B t X : ℕ}

/-- An explicit choice of the two witnesses in affine sparse uniqueness. -/
def SparseAt (D B : ℕ) : Prop :=
  ∀ ⦃t n N k m : ℕ⦄, B ≤ t → Left t n k → Left t N m →
    2 ≤ k → k < m → k^D < n → m^D < N → False

theorem full_sparse : Affine.FullSparse ↔ ∃ D B : ℕ, SparseAt D B := Iff.rfl

def budget (D B X : ℕ) := (Nat.log2 X - 1) * max B ((Nat.log2 X)^D)

private def dense (D t : ℕ) := (positions t).filter fun p => p.1 ≤ p.2^D

theorem SparseAt.at_most_one (h : SparseAt D B) (ht : B ≤ t) :
    ((positions t).filter fun p => p.2^D < p.1).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨n,k⟩ hx ⟨N,m⟩ hy
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  obtain ⟨hy,hN⟩ := mem_filter.mp hy
  obtain ⟨x,hk⟩ := mem_positions.mp hx
  obtain ⟨y,hm⟩ := mem_positions.mp hy
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · exact (h ht x y hk hkm hn hN).elim
  · exact Prod.ext (x.unique_row y) rfl
  · exact (h ht y x hm hmk hN hn).elim

private theorem SparseAt.dense_count (h : SparseAt D B) (ht : B ≤ t) :
    (positions t).card - 1 ≤ (dense D t).card := by
  have hh := card_filter_add_card_filter_not (s := positions t) (fun p => p.1 ≤ p.2^D)
  simp only [not_le] at hh
  have := h.at_most_one ht
  unfold dense
  omega

theorem SparseAt.dense_of_five (h : SparseAt D B) (ht : B ≤ t)
    (hc : 5 ≤ (countedPairs t).ncard) :
    ∃ n k, Left t n k ∧ 2 ≤ k ∧ n ≤ k^D := by
  have hu := h.dense_count ht
  have hx := (five_iff t).mp hc
  obtain ⟨⟨n,k⟩,hz⟩ := card_pos.mp (show 0 < (dense D t).card by omega)
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  exact ⟨n,k,(mem_positions.mp hz).1,(mem_positions.mp hz).2,hn⟩

private def box (R X : ℕ) := Icc 1 R ×ˢ Icc 2 (Nat.log2 X)

private theorem box_card (R X : ℕ) : (box R X).card = (Nat.log2 X-1)*R := by
  rw [box, card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  congr 1

private theorem box_mem {R n k : ℕ} (ht : t ≤ X) (hz : (n,k) ∈ positions t) (hn : n ≤ R) :
    (n,k) ∈ box R X := by
  obtain ⟨x,hk⟩ := mem_positions.mp hz
  have := x.2
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,hn⟩,mem_Icc.mpr ⟨hk,index_le x ht⟩⟩

/-- The additive threshold concerns only the initial values. -/
theorem SparseAt.five_bound (h : SparseAt D B) (X : ℕ) :
    atLeast 5 X ≤ B + (Nat.log2 X-1)*(Nat.log2 X)^D := by
  let R := (Nat.log2 X)^D
  let S := (box R X).image (fun p => p.1.choose p.2)
  have hs : S.card ≤ (Nat.log2 X-1)*R := card_image_le.trans_eq (box_card R X)
  have hb : (range B ∪ S).card ≤ B + (Nat.log2 X-1)*R :=
    (card_union_le _ _).trans (Nat.add_le_add (card_range B).le hs)
  apply le_trans _ hb
  apply card_le_card
  intro t ht
  obtain ⟨hX,hc⟩ := mem_filter.mp ht
  rcases lt_or_ge t B with ht | ht
  · exact mem_union_left _ (mem_range.mpr ht)
  have htX := Nat.le_of_lt_succ (mem_range.mp hX)
  obtain ⟨n,k,x,hk,hn⟩ := h.dense_of_five ht hc
  have hn' : n ≤ R := hn.trans (Nat.pow_le_pow_left (index_le x htX) _)
  exact mem_union_right _ (mem_image.mpr ⟨(n,k),
    box_mem htX (mem_positions.mpr ⟨x,hk⟩) hn',x.1.2.2⟩)

theorem SparseAt.excess_bound (h : SparseAt D B) (X : ℕ) : excess X ≤ budget D B X := by
  let R := max B ((Nat.log2 X)^D)
  let f := fun p : ℕ × ℕ => p.1.choose p.2
  have hb : ∀ t ∈ range (X+1),
      (positions t).card - 1 ≤ ((box R X).filter fun p => f p = t).card := by
    intro t ht
    have htX := Nat.le_of_lt_succ (mem_range.mp ht)
    rcases lt_or_ge t B with hB | hB
    · refine (Nat.sub_le _ _).trans (card_le_card ?_)
      rintro ⟨n,k⟩ hz
      have x := (mem_positions.mp hz).1
      exact mem_filter.mpr ⟨box_mem htX hz (x.row_le.trans (hB.le.trans (le_max_left _ _))),
        x.1.2.2⟩
    · refine (h.dense_count hB).trans (card_le_card ?_)
      rintro ⟨n,k⟩ hz
      obtain ⟨hz,hn⟩ := mem_filter.mp hz
      have x := (mem_positions.mp hz).1
      have hn' : n ≤ R :=
        (show n ≤ k^D from hn).trans ((Nat.pow_le_pow_left (index_le x htX) _).trans
          (le_max_right _ _))
      exact mem_filter.mpr ⟨box_mem htX hz hn',x.1.2.2⟩
  unfold excess
  apply le_trans (sum_le_sum hb)
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq (box_card R X)

theorem SparseAt.at_least_four (h : SparseAt D B) (X : ℕ) :
    atLeast 4 X ≤ total X ∧ total X ≤ atLeast 4 X + (Nat.log2 X-1) + budget D B X := by
  have := three_bound X
  have := h.excess_bound X
  rw [total_identity]
  omega

theorem SparseAt.exactly_four (h : SparseAt D B) (X : ℕ) :
    exactly 4 X ≤ total X ∧ total X ≤ exactly 4 X + (Nat.log2 X-1) + 2*budget D B X := by
  have := three_bound X
  have := h.excess_bound X
  have := five_le_excess X
  rw [total_four]
  omega

theorem polylog (h : Affine.FullSparse) :
    ∃ D B : ℕ, ∀ X : ℕ, atLeast 5 X ≤ B + (Nat.log2 X-1)*(Nat.log2 X)^D ∧
      excess X ≤ budget D B X ∧
      atLeast 4 X ≤ total X ∧ total X ≤ atLeast 4 X + (Nat.log2 X-1) + budget D B X ∧
      exactly 4 X ≤ total X ∧ total X ≤ exactly 4 X + (Nat.log2 X-1) + 2*budget D B X := by
  obtain ⟨D,B,h⟩ := full_sparse.mp h
  exact ⟨D,B,fun X => ⟨h.five_bound X,h.excess_bound X,(h.at_least_four X).1,
    (h.at_least_four X).2,h.exactly_four X⟩⟩

end Singmaster.Frequencies
