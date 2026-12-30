module

public import Pascal.Rectangle.Samples
public import Pascal.Cuts.Ordinary

/-!
# One diagonal for all ordinary coefficient tensors

The same finite list of evaluations works for every center and every
Taylor order. Only the coefficients at the middle vertex depend on
those labels.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Finset

variable {K θ Λ J L P R U ι : Type*} [Field K]

namespace Samples

variable {W : Finset (θ →₀ ℕ)} (B : Samples K (fun i : W => i.val))

def dual (z : θ → K) (e : θ →₀ ℕ) (i : W) : K :=
  B.basis.coord i (fun j => (Cuts.shift z (monomial j.val 1)).coeff e)

theorem extract (z : θ → K) (e : θ →₀ ℕ) (f : MvPolynomial θ K) (hf : f.support ⊆ W) :
    (Cuts.shift z f).coeff e = ∑ i, B.dual z e i * eval (B.point i) f := by
  rw [← Cuts.truncate_eq hf, Cuts.truncate, map_sum, coeff_sum]
  simp only [map_sum, map_mul, Cuts.shift_C, coeff_C_mul, eval_C, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u hu
  have hh := B.recover (fun j => (Cuts.shift z (monomial j.val 1)).coeff e) ⟨u,hu⟩
  rw [← show ∑ i, B.dual z e i * eval (B.point i) (monomial u 1) =
      (Cuts.shift z (monomial u 1)).coeff e from hh, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  ring

end Samples

/-- A pure four-corner decomposition with a single middle label. -/
structure Decomposition (O : Cuts.Features K Λ J L P R U) (ι : Type*) [Fintype ι] where
  left : ι → L → K
  lower : ι → P → K
  right : ι → R → K
  probe : ι → U → K
  middle : Λ → J → ι → K
  formula : ∀ l j a b c d, O l j a b c d =
    ∑ i, middle l j i * ((left i a * lower i b) * (right i c * probe i d))

namespace Decomposition

variable [Fintype ι] {O : Cuts.Features K Λ J L P R U} (E : Decomposition O ι)

/-- A coefficient at the tagged vertex is absorbed in its local factor. -/
theorem scaled (v : Λ → J → K) (l : Λ) (j : J) (a : L) (b : P) (c : R) (d : U) :
    v l j * O l j a b c d =
      ∑ i, (v l j * E.middle l j i) *
        ((E.left i a * E.lower i b) * (E.right i c * E.probe i d)) := by
  rw [E.formula, Finset.mul_sum]
  simp only [mul_assoc]

end Decomposition

theorem decompose_support [Infinite K] (z : Λ → θ → K) (e : J → θ →₀ ℕ)
    (F : L → MvPolynomial θ K) (G : P → MvPolynomial θ K)
    (H : R → MvPolynomial θ K) (T : U → MvPolynomial θ K)
    (W : Finset (θ →₀ ℕ)) (hs : ∀ a b c d, ((F a * G b) * (H c * T d)).support ⊆ W) :
    Nonempty (Decomposition (Cuts.features z e F G H T) W) := by
  obtain ⟨B⟩ := samples_exist K (e := fun i : W => i.val) Subtype.val_injective
  refine ⟨⟨fun i a => eval (B.point i) (F a), fun i b => eval (B.point i) (G b),
    fun i c => eval (B.point i) (H c), fun i d => eval (B.point i) (T d),
    fun l j => B.dual (z l) (e j), ?_⟩⟩
  intro l j a b c d
  simpa only [Cuts.features,map_mul] using B.extract (z l) (e j) _ (hs a b c d)

variable [Fintype θ] [DecidableEq θ]

theorem decompose_degree [Infinite K] (z : Λ → θ → K) (e : J → θ →₀ ℕ)
    (F : L → MvPolynomial θ K) (G : P → MvPolynomial θ K)
    (H : R → MvPolynomial θ K) (T : U → MvPolynomial θ K)
    (d : θ → ℕ)
    (hF : ∀ a j, (F a).degreeOf j ≤ d j) (hG : ∀ b j, (G b).degreeOf j ≤ d j)
    (hH : ∀ c j, (H c).degreeOf j ≤ d j) (hT : ∀ r j, (T r).degreeOf j ≤ d j) :
    Nonempty (Decomposition (Cuts.features z e F G H T) (Cuts.box fun j => 4*d j)) := by
  apply decompose_support
  intro a b c r
  have ha (j : θ) : (F a * G b).degreeOf j ≤ 2*d j := by
    rw [two_mul]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hF a j) (hG b j))
  have hb (j : θ) : (H c * T r).degreeOf j ≤ 2*d j := by
    rw [two_mul]
    exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hH c j) (hT r j))
  simpa only [← Nat.mul_assoc, show (2:ℕ)*2 = 4 by rfl] using Cuts.support_two ha hb

end Singmaster.Rectangle

