module

public import Wide.Polarization.Linear.Laplacian
public import Wide.Polarization.Linear.Adjoint
public import Wide.Polarization.Signs.Positivity

/-!
# Positivity of the Laplacian in low degrees

At each exponent, the commutator contributes a positive weighted second
moment whenever the coefficient vector is nonzero. The remaining terms are
squared lengths for the monomial pairing.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Linear

open Finset MvPolynomial
open scoped Classical

variable {ι σ : Type} [Fintype ι] [Fintype σ] {q n : ℕ} (A : σ → ι → ℤ)

private def commutator (u : System ι σ q ℝ) (i : ι) : Vec σ q ℝ :=
  ∑ j, (dec q ℝ A i (inc q ℝ A j (u j)) - inc q ℝ A j (dec q ℝ A i (u j)))

private theorem commutator_apply (u : System ι σ q ℝ) (i : ι) (d : Box σ q) :
    commutator A u i d =
      ∑ b, ((q:ℝ) - 1 - 2*d.val b) * (A b i:ℝ) * (∑ j, (A b j:ℝ)*u j d) := by
  simp only [commutator, Finset.sum_apply, dec_inc_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem commutator_at (u : System ι σ q ℝ) (d : Box σ q) :
    ∑ i, u i d * commutator A u i d =
      ∑ b, ((q:ℝ) - 1 - 2*d.val b) * (∑ i, (A b i:ℝ)*u i d)^2 := by
  simp only [commutator_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sq, ← mul_assoc, mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [← mul_sum]
  ring

private theorem commutator_pair (u : System ι σ q ℝ) :
    ∑ i, pair (u i) (commutator A u i) =
      ∑ d : Box σ q, wt q d.val *
        (∑ b, ((q:ℝ) - 1 - 2*d.val b) * (∑ i, (A b i:ℝ)*u i d)^2) := by
  unfold pair
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← commutator_at, mul_sum]
  exact sum_congr rfl fun i _ => mul_assoc _ _ _

variable {A} [Nonempty σ]

omit [Fintype ι] [Nonempty σ] in
private theorem degree_of_nonzero (u : System ι σ q ℝ) (hu : piece q ℝ n u = u)
    (d : Box σ q) (hd : (fun i => u i d) ≠ 0) :
    (∑ b, d.val b) = n := by
  rw [← Finsupp.degree_eq_sum]
  by_contra h
  exact hd (funext fun i => by
    have e := congrFun (congrFun hu i) d
    simpa [h] using e.symm)

private theorem commutator_pos (h : Moments A) (hq : 2 ≤ q)
    (hn : 100*n ≤ Fintype.card σ * q)
    (u : System ι σ q ℝ) (hu : piece q ℝ n u = u) (hne : u ≠ 0) :
    0 < ∑ i, pair (u i) (commutator A u i) := by
  rw [commutator_pair]
  have pos (d : Box σ q) (hd : (fun i => u i d) ≠ 0) :=
    mul_pos (wt_pos d) (h.weighted_pos hq d.val d.property
      (by rw [degree_of_nonzero u hu d hd]; exact hn) _ hd)
  apply sum_pos'
  · intro d _
    by_cases hd : (fun i => u i d) = 0
    · simp [show ∀ i, u i d = 0 from fun i => congrFun hd i]
    · exact (pos d hd).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    obtain ⟨d,hd⟩ := Function.ne_iff.mp hi
    exact ⟨d,mem_univ d,pos d fun e => hd (congrFun e i)⟩

theorem Moments.real_injective (h : Moments A) (hq : 2 ≤ q)
    (hn : 100*n ≤ Fintype.card σ * q) : Function.Injective (stable q ℝ A n) := by
  apply stable_injective_of
  intro u hu hz
  by_contra hne
  have hp : 0 < ∑ i, pair (u i) (lap q ℝ A u i) := by
    simp only [lap_diagonal, pair_add, sum_add_distrib]
    apply add_pos_of_nonneg_of_pos _ (commutator_pos h hq hn u hu hne)
    apply sum_nonneg
    intro i _
    rw [pair_sum]
    exact sum_nonneg fun j _ => by rw [pair_inc]; exact pair_nonneg _
  simp [hz] at hp

end Singmaster.Polarization.Linear
