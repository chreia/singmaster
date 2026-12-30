module

public import Pascal.Inputs

@[expose] public section

namespace Singmaster

/-- Along every sequence of short products satisfying `P`, one fixed pair of
coefficients works at arbitrarily large indices. -/
def SequentialLines (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ t n N k m : ℕ → ℕ,
    (∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ k i) →
    (∀ i, k i < m i) →
    (∀ D : ℕ, ∃ I : ℕ, ∀ i ≥ I, k i ^ D < n i) →
    (∀ D : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ D < N i) →
    (∀ i, P (t i) (n i) (N i) (k i) (m i)) →
    ∃ C v, ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) v

/-- The sequence form of the common divisor hypothesis. -/
def AllocationLinesSeq : Prop :=
  SequentialLines fun t n N k m =>
    N ≤ n ∧ t ∣ n.descFactorial k ∧ t ∣ N.descFactorial m ∧
      n ^ 4 * max (n ^ k) (N ^ m) ≤ t ^ 4

/-- The sequence form restricted to equal binomial coefficients. -/
def SparseLinesSeq : Prop :=
  SequentialLines fun t n N k m => Left t n k ∧ Left t N m

theorem NearLine.mono {C D M n N : ℕ} {v : ℕ × ℕ}
    (h : NearLine C M n N v) (hCD : C ≤ D) : NearLine D M n N v := by
  obtain ⟨ha, haC, hb, hbC, h₁, h₂⟩ := h
  have hmul := Nat.mul_le_mul_right M hCD
  exact ⟨ha, haC.trans hCD, hb, hbC.trans hCD,
    h₁.trans (Nat.add_le_add_left hmul _), h₂.trans (Nat.add_le_add_left hmul _)⟩

private def UniformLines (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℕ, 5 ≤ C ∧ ∀ t n N k m : ℕ, C ≤ k → k < m → k ^ C < n → m ^ C < N →
    P t n N k m → ∃ v, NearLine C m n N v

/-- Take a counterexample for each exponent `i + 5`. Eventually these defeat
every fixed bound on the line coefficients and error. -/
private theorem uniform_of_seq {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (h : SequentialLines P) : UniformLines P := by
  classical
  by_contra hf
  have bad (i : ℕ) : ∃ t n N k m : ℕ,
      i + 5 ≤ k ∧ k < m ∧ k ^ (i + 5) < n ∧ m ^ (i + 5) < N ∧
      P t n N k m ∧ ¬ ∃ v, NearLine (i + 5) m n N v := by
    have hbad : ¬ ∀ t n N k m : ℕ, i + 5 ≤ k → k < m → k ^ (i + 5) < n →
        m ^ (i + 5) < N → P t n N k m → ∃ v, NearLine (i + 5) m n N v :=
      fun hall => hf ⟨i + 5, by omega, hall⟩
    simpa only [not_forall, exists_prop] using hbad
  simp only [Classical.skolem] at bad
  obtain ⟨t, n, N, k, m, hb⟩ := bad
  have hkg : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ k i := by
    intro B
    exact ⟨B, fun i hi => hi.trans ((Nat.le_add_right i 5).trans (hb i).1)⟩
  have hkn : ∀ D : ℕ, ∃ I : ℕ, ∀ i ≥ I, k i ^ D < n i := by
    intro D
    refine ⟨D, fun i hi => ?_⟩
    have hk := (hb i).1
    exact (Nat.pow_le_pow_right (by omega : 0 < k i)
      (show D ≤ i + 5 by omega)).trans_lt (hb i).2.2.1
  have hmN : ∀ D : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ D < N i := by
    intro D
    refine ⟨D, fun i hi => ?_⟩
    exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (hb i).2.1)
      (show D ≤ i + 5 by omega)).trans_lt (hb i).2.2.2.1
  obtain ⟨C, v, hv⟩ := h t n N k m hkg (fun i => (hb i).2.1) hkn hmN
    (fun i => (hb i).2.2.2.2.1)
  obtain ⟨i, hi, hline⟩ := hv C
  exact (hb i).2.2.2.2.2 ⟨v, hline.mono (by omega)⟩

theorem AllocationLinesSeq.uniform (h : AllocationLinesSeq) : AllocationLines := by
  unfold AllocationLinesSeq at h
  obtain ⟨C, hC, hu⟩ := uniform_of_seq h
  refine ⟨C, hC, ?_⟩
  intro t n N k m hk hkm hN hkn hmN ht ht' hp
  exact hu t n N k m hk hkm hkn hmN ⟨hN, ht, ht', hp⟩

theorem SparseLinesSeq.uniform (h : SparseLinesSeq) : SparseLines := by
  unfold SparseLinesSeq at h
  obtain ⟨C, hC, hu⟩ := uniform_of_seq h
  refine ⟨C, hC, ?_⟩
  intro t n N k m ht ht' hk hkm hkn hmN
  exact hu t n N k m hk hkm hkn hmN ⟨ht, ht'⟩

/-- Conversely, a uniform bound leaves only finitely many coefficient pairs.
Taking the maximum of their alleged last indices proves recurrence. -/
private theorem seq_of_uniform {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    (h : UniformLines P) : SequentialLines P := by
  classical
  obtain ⟨C, _, hu⟩ := h
  intro t n N k m hkg hkm hkn hmN hP
  obtain ⟨A, hA⟩ := hkg C
  obtain ⟨B, hB⟩ := hkn C
  obtain ⟨D, hD⟩ := hmN C
  refine ⟨C, ?_⟩
  by_contra hf
  have hlast (v : ℕ × ℕ) :
      ∃ I : ℕ, ∀ i ≥ I, ¬ NearLine C (m i) (n i) (N i) v := by
    have hv : ¬ ∀ I : ℕ, ∃ i ≥ I, NearLine C (m i) (n i) (N i) v :=
      fun hrec => hf ⟨v, hrec⟩
    obtain ⟨I, hI⟩ := not_forall.mp hv
    exact ⟨I, fun i hi hline => hI ⟨i, hi, hline⟩⟩
  obtain ⟨last, hlast⟩ := Classical.skolem.mp hlast
  let s := Finset.range (C + 1) ×ˢ Finset.range (C + 1)
  let i := A + B + D + s.sup last
  obtain ⟨v, hv⟩ := hu (t i) (n i) (N i) (k i) (m i)
    (hA i (by unfold i; omega)) (hkm i) (hB i (by unfold i; omega))
    (hD i (by unfold i; omega)) (hP i)
  have hvs : v ∈ s := Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hv.2.1),
     Finset.mem_range.mpr (Nat.lt_succ_of_le hv.2.2.2.1)⟩
  have hle : last v ≤ s.sup last := Finset.le_sup hvs
  exact hlast v i (hle.trans (Nat.le_add_left _ _)) hv

theorem AllocationLines.sequential (h : AllocationLines) : AllocationLinesSeq := by
  obtain ⟨C, hC, hu⟩ := h
  unfold AllocationLinesSeq
  refine seq_of_uniform ⟨C, hC, ?_⟩
  intro t n N k m hk hkm hkn hmN hP
  obtain ⟨hN, ht, ht', hp⟩ := hP
  exact hu hk hkm hN hkn hmN ht ht' hp

theorem SparseLines.sequential (h : SparseLines) : SparseLinesSeq := by
  obtain ⟨C, hC, hu⟩ := h
  unfold SparseLinesSeq
  refine seq_of_uniform ⟨C, hC, ?_⟩
  intro t n N k m hk hkm hkn hmN hP
  exact hu hP.1 hP.2 hk hkm hkn hmN

theorem allocationLinesSeq_iff : AllocationLinesSeq ↔ AllocationLines :=
  ⟨AllocationLinesSeq.uniform, AllocationLines.sequential⟩

theorem sparseLinesSeq_iff : SparseLinesSeq ↔ SparseLines :=
  ⟨SparseLinesSeq.uniform, SparseLines.sequential⟩

end Singmaster
