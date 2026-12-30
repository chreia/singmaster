module

public import Pascal.Majority.Quotient
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Filtrations of ordinary and Witt polynomials

The same weighted support predicate applies to a global ordinary degree and to
a single channel. Zero weights allow the variables outside a channel to remain
unrestricted.
-/

@[expose] public section

namespace Singmaster.Majority

open MvPolynomial

variable {σ R : Type*} [CommRing R]

/-- Bound on the weight of every monomial, with nonnegative integral weights. -/
def Weighted (θ : σ → ℕ) (d : ℕ) (f : MvPolynomial σ R) : Prop :=
  ∀ i ∈ f.support, i.sum (fun s e => θ s * e) ≤ d

/-- The weighted support filtration, allowing a trivial coefficient ring. -/
def weightFiltration (R : Type*) [CommRing R] (θ : σ → ℕ) :
    Filtration (MvPolynomial σ R) where
  bound := Weighted θ
  one := by
    intro i hi
    have he : i = 0 := Finset.mem_singleton.mp
      (support_monomial_subset (s := 0) (a := (1 : R)) hi)
    simp [he]
  mono h hab i hi := le_trans (h i hi) hab
  plus hf hg i hi := by
    classical
    exact (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)
  minus hf hg i hi := by
    classical
    exact (Finset.mem_union.mp (support_sub σ _ _ hi)).elim (hf i) (hg i)
  times hf hg i hi := by
    classical
    obtain ⟨j, hj, l, hl, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hi)
    rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ => Nat.mul_add _ _ _)]
    exact Nat.add_le_add (hf j hj) (hg l hl)

variable {ι : Type*} [DecidableEq ι] {U : Finset ι}
variable {A B C : ι → MvPolynomial σ R} {θ : σ → ℕ} {a b : ℕ}

/-- The low weight is the cost of all low blocks plus the excess cost
of at most `k` high blocks. The high quotient uses the same upper cutoff
as the high expression. -/
theorem weighted_ordinary (k : ℕ)
    (hA : ∀ i ∈ U, Weighted θ a (A i))
    (hB : ∀ i ∈ U, Weighted θ b (B i))
    (hC : ∀ i ∈ U, Weighted θ b (C i)) :
    Weighted θ (U.card * a + k * (b - a)) (low U k A B) ∧
    Weighted θ (U.card * b) (high U k B) ∧
    Weighted θ (U.card * b) (quotient U k B C) :=
  ⟨(weightFiltration R θ).low_uniform k hA hB,
    (weightFiltration R θ).high_uniform k hB,
    (weightFiltration R θ).quotient_uniform k hB hC⟩

/-- For a weight supported in one block the bound stays unchanged. -/
theorem weighted_channel (j : ι) (k : ℕ)
    (hA : ∀ i ∈ U, Weighted θ (if i = j then b else 0) (A i))
    (hB : ∀ i ∈ U, Weighted θ (if i = j then b else 0) (B i))
    (hC : ∀ i ∈ U, Weighted θ (if i = j then b else 0) (C i)) :
    Weighted θ b (low U k A B) ∧ Weighted θ b (high U k B) ∧
    Weighted θ b (quotient U k B C) := by
  obtain ⟨h₁, h₂⟩ := (weightFiltration R θ).one_block j k hA hB
  exact ⟨h₁, h₂, (weightFiltration R θ).quotient_one_block j k hB hC⟩

end Singmaster.Majority
