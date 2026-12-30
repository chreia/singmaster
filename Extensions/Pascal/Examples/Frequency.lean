module

public import Pascal.Examples.Adjacent

/-!
# A finite lower bound for the frequency of six occurrences

Each common value exceeds the square of the previous one.
The rows grow by a factor at most seven from row fifteen on.
Consequently the first B + 1 positive parameters give distinct entries
strictly below 2^(15 * 7^B).
-/

@[expose] public section

namespace Singmaster
namespace FibFamily

private theorem central (k : ℕ) : 2^k ≤ (2*k).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih.trans (Nat.choose_le_succ (2*k) k)
    rw [Nat.mul_succ, Nat.choose_succ_succ' (2*k+1) k, Nat.choose_symm_half,
      Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add h h

private theorem column_half (i : ℕ) : 2 * column i ≤ row i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · decide
  have := (range hi).2.2
  omega

theorem value_bounds (i : ℕ) : 2 ^ column i ≤ value i ∧ value i < 2 ^ row i := by
  exact ⟨(central _).trans (Nat.choose_le_choose _ (column_half i)),
    Nat.choose_lt_two_pow _ _ (lt_of_le_of_lt (Nat.zero_le _) (column_lt_row i))⟩

theorem square_lt_next (i : ℕ) : value i ^ 2 < value (i+1) := by
  calc
    _ < (2 ^ row i)^2 := Nat.pow_lt_pow_left (value_bounds i).2 (by decide)
    _ = 2 ^ (2 * row i) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ column (i+1) := Nat.pow_le_pow_right (by decide) (column_next i)
    _ ≤ _ := (value_bounds _).1

theorem value_mono : StrictMono value := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans_lt (square_lt_next i)

theorem row_bounds (i : ℕ) : 2 * 6^i ≤ row i ∧ row (i+1) ≤ 15 * 7^i := by
  induction i with
  | zero => decide
  | succ i ih =>
    obtain ⟨hc,hn⟩ := next_eq i
    obtain ⟨hc',hn'⟩ := next_eq (i+1)
    have hl : 2 ≤ row i := by
      have := Nat.one_le_pow i 6 (by decide)
      omega
    have hgap := column_half i
    rw [Nat.pow_succ, Nat.pow_succ]
    omega

theorem value_lt (i : ℕ) : value (i+1) < 2^(15 * 7^i) :=
  lt_of_lt_of_le (value_bounds _).2 (Nat.pow_le_pow_right (by decide) (row_bounds i).2)

theorem value_ge (i : ℕ) : 2^(4 * 6^i) ≤ value (i+1) := by
  refine le_trans ?_ (value_bounds (i+1)).1
  have := (row_bounds i).1
  have := column_next i
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- The special repetition at (n,k) and (n-1,k+1), outside the boundary. -/
def Occurs (t : ℕ) : Prop :=
  ∃ n k : ℕ, 0 < k ∧ k < n ∧ n.choose k = t ∧ (n-1).choose (k+1) = t

theorem occurs_iff {t : ℕ} : Occurs t ↔ ∃ i, value (i+1) = t := by
  constructor
  · rintro ⟨n,k,hk,hn,he,he'⟩
    obtain ⟨i,rfl,rfl⟩ := (classify hn).mp (he.trans he'.symm)
    cases i with
    | zero => exact absurd hk (by decide)
    | succ i => exact ⟨i,he⟩
  · rintro ⟨i,rfl⟩
    have hk : 0 < column (i+1) := lt_of_lt_of_le (by decide) (range (Nat.succ_pos i)).2.1
    exact ⟨_,_,hk,column_lt_row _, rfl,
      (identity (Nat.succ_pos i)).symm⟩

theorem Occurs.six {t : ℕ} (h : Occurs t) : 6 ≤ (countedPairs t).ncard := by
  obtain ⟨i, rfl⟩ := occurs_iff.mp h
  exact (multiplicity (Nat.succ_pos i)).2

/-- The entries at parameters one through B are exactly the adjacent
repetitions up to and including the B-th value. -/
theorem count (B : ℕ) : {t : ℕ | t ≤ value B ∧ Occurs t}.ncard = B := by
  let f := fun i : ℕ => value (i+1)
  have hi : Function.Injective f := fun _ _ he => Nat.succ.inj (value_mono.injective he)
  have hs : {t : ℕ | t ≤ value B ∧ Occurs t} =
      (↑((Finset.range B).image f) : Set ℕ) := by
    ext t
    constructor
    · rintro ⟨ht,h⟩
      obtain ⟨i,rfl⟩ := occurs_iff.mp h
      exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (value_mono.le_iff_le.mp ht),rfl⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨value_mono.monotone (show i+1 ≤ B from Finset.mem_range.mp hi),
        occurs_iff.mpr ⟨i,rfl⟩⟩
  rw [hs, Set.ncard_coe_finset, Finset.card_image_of_injective _ hi, Finset.card_range]

theorem count_upper {B X : ℕ} (h : X ≤ 2^(4 * 6^B)) :
    {t : ℕ | t < X ∧ Occurs t}.ncard ≤ B := by
  have hfin : {t : ℕ | t ≤ value B ∧ Occurs t}.Finite :=
    (Finset.finite_toSet (Finset.range (value B+1))).subset
      (fun _ ht => Finset.mem_range.mpr (Nat.lt_succ_of_le ht.1))
  refine le_trans (Set.ncard_le_ncard ?_ hfin) (count B).le
  rintro t ⟨ht, hocc⟩
  refine ⟨?_,hocc⟩
  obtain ⟨i,rfl⟩ := occurs_iff.mp hocc
  have hib : i+1 < B+1 := value_mono.lt_iff_lt.mp (ht.trans_le (h.trans (value_ge B)))
  exact value_mono.monotone (Nat.le_of_lt_succ hib)

end FibFamily

/-- A quantitative lower bound for the number of distinct entries of
multiplicity at least six below a given threshold. -/
theorem many_six {B X : ℕ} (h : 2^(15 * 7^B) ≤ X) :
    B+1 ≤ {t : ℕ | t < X ∧ 6 ≤ (countedPairs t).ncard}.ncard := by
  let S := {t : ℕ | t < X ∧ 6 ≤ (countedPairs t).ncard}
  have hf : S.Finite := (Finset.finite_toSet (Finset.range X)).subset
    (fun _ ht => Finset.mem_range.mpr ht.1)
  refine le_trans (FibFamily.count (B+1)).ge (Set.ncard_le_ncard ?_ hf)
  rintro t ⟨ht,hocc⟩
  exact ⟨ht.trans_lt ((FibFamily.value_lt B).trans_le h), hocc.six⟩

end Singmaster

