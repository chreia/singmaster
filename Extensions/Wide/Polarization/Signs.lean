module

public import Wide.Polarization.Signs.Rows
public import Wide.Polarization.Signs.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Real moments of balanced integer sign rows

On adjoining a column, reflect that column while keeping the other
columns fixed. The paired evaluations give the exact second and
fourth moment recursions.
-/

@[expose] public section

namespace Singmaster.Polarization

variable {σ ι : Type} [Fintype σ]

namespace Signs

private theorem paired (e : Equiv.Perm σ) (Y X : σ → ℝ) (t : ℝ)
    (hy : ∀ b, Y (e b) = -Y b) (hx : ∀ b, X (e b) = X b)
    (ht : ∀ b, Y b ^ 2 = t^2) :
    (∑ b, (Y b + X b)^2) = Fintype.card σ * t^2 + ∑ b, X b^2 ∧
    (∑ b, (Y b + X b)^4) =
      Fintype.card σ * t^4 + 6*t^2*(∑ b, X b^2) + ∑ b, X b^4 := by
  have h (k : ℕ) : 2 * (∑ b, (Y b + X b)^k) =
      ∑ b, ((Y b + X b)^k + (-Y b + X b)^k) := by
    have he := Equiv.sum_comp e (fun b => (Y b + X b)^k)
    simp only [hy,hx] at he
    rw [Finset.sum_add_distrib,he,two_mul]
  have h₂ (b : σ) : (Y b + X b)^2 + (-Y b + X b)^2 =
      2 * (t^2 + X b^2) := by
    rw [← ht b]
    ring
  have h₄ (b : σ) : (Y b + X b)^4 + (-Y b + X b)^4 =
      2 * (t^4 + 6*t^2 * X b^2 + X b^4) := by
    rw [show t^4 = (t^2)^2 by ring,← ht b]
    ring
  have h2 := h 2
  have h4 := h 4
  simp only [h₂,h₄,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at h2 h4
  exact ⟨by linarith only [h2],by linarith only [h4]⟩

variable {A : σ → ι → ℤ} (h : Signs A)
include h

private theorem restricted (v : ι → ℝ) (s : Finset ι) :
    (∑ b, (∑ i ∈ s, (A b i:ℝ) * v i)^2) =
      (Fintype.card σ:ℝ) * (∑ i ∈ s, v i^2) ∧
    (∑ b, (∑ i ∈ s, (A b i:ℝ) * v i)^4) ≤
      3 * (Fintype.card σ:ℝ) * (∑ i ∈ s, v i^2)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let Y : σ → ℝ := fun b => (A b i:ℝ) * v i
    let X : σ → ℝ := fun b => ∑ j ∈ s, (A b j:ℝ) * v j
    obtain ⟨e,he,hfix⟩ := h.flip i
    have hy (b) : Y (e b) = -Y b := by simp [Y,he]
    have hx (b) : X (e b) = X b := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfix b j (fun h => hi (h ▸ hj))]
    have ht (b) : Y b ^ 2 = v i^2 := by dsimp [Y]; rw [mul_pow,h.square_cast,one_mul]
    obtain ⟨h₂,h₄⟩ := paired e Y X (v i) hy hx ht
    simp only [Finset.sum_insert hi]
    change (∑ b, (Y b + X b)^2) = _ ∧ (∑ b, (Y b + X b)^4) ≤ _
    have h2 : (∑ b, X b^2) = Fintype.card σ * ∑ j ∈ s, v j^2 := ih.1
    have h4 : (∑ b, X b^4) ≤ 3 * (Fintype.card σ:ℝ) * (∑ j ∈ s, v j^2)^2 := ih.2
    rw [h₂,h₄,h2]
    have hv4 : 0 ≤ (Fintype.card σ:ℝ) * v i^4 := by positivity
    exact ⟨by ring,by linarith only [h4,hv4]⟩

theorem moments [Fintype ι] : Linear.Moments A where
  second v := (h.restricted v Finset.univ).1
  fourth v := (h.restricted v Finset.univ).2

end Signs

theorem exists_moments [Fintype ι] (h : 2^Fintype.card ι ∣ Fintype.card σ) :
    ∃ A : σ → ι → ℤ, Signs A ∧ Linear.Moments A := by
  obtain ⟨A,hA⟩ := exists_signs h
  exact ⟨A,hA,hA.moments⟩

end Singmaster.Polarization

