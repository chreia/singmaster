module

public import Pascal.Rectangle.Endpoints

/-!
# Local coefficients with transport at the middle vertex

Upper decompositions use one extra diagonal coordinate for the transport
input. Lower restrictions preserve arbitrary center-dependent block
coefficients. If a transport has a left inverse the middle map also
extracts a separate input diagonal.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products

variable {K Λ H L P R U X Y ι : Type*} [Field K] {J : ℕ}
  {O : Cuts.Features K Λ (Jet J) L P R U}

namespace Decomposition

variable [Fintype ι] [Fintype X] [DecidableEq X] (E : Decomposition O ι)

/-- The ordinary factors and the transport input wire. -/
theorem wire (T : Λ → Jet J → Y → X → K) (l : Λ) (j : Jet J) (y : Y) (x : X)
    (a : L) (b : P) (c : R) (d : U) :
    T l j y x * O l j a b c d =
      ∑ w : ι × X, (T l j y w.2 * E.middle l j w.1) *
        (((if w.2 = x then E.left w.1 a else 0) * E.lower w.1 b) *
          (E.right w.1 c * E.probe w.1 d)) := by
  rw [E.scaled (fun l j => T l j y x), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul, mul_ite]

end Decomposition

namespace Readable

variable [Fintype Λ] [DecidableEq Λ] [DecidableEq H]
  [Fintype L] [Fintype P] [Fintype R] [Fintype U] (B : Readable O H)

theorem diagonal (m a b c d : Λ × H) :
    (∑ l, ∑ j, B.middle m l j *
      contract O (B.left a) (B.lower b) (B.right c) (B.probe d) l j) =
      if m = a ∧ m = b ∧ m = c ∧ m = d then 1 else 0 := by
  simpa only [one_mul] using B.formula (fun _ => 1) m a b c d

/-- Flattened restriction formula with the entire tag as one coordinate.
The weight v may be any single entry of a family of blocks. -/
theorem blocks (v : Λ → K) (m a b c d : Λ × H) :
    (∑ t : Λ × Jet J, ∑ p, ∑ q, ∑ r, ∑ s,
      (B.middle m t.1 t.2 * ((B.left a p * B.lower b q) * (B.right c r * B.probe d s))) *
        (v t.1 * O t.1 t.2 p q r s)) =
      if m = a ∧ m = b ∧ m = c ∧ m = d then v m.1 else 0 := by
  rw [← B.formula v m a b c d, Fintype.sum_prod_type]
  simp only [contract, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- Removing a center-dependent transport at the same vertex as its
tag leaves an independent wire, even after common scaling. -/
theorem wire [Fintype Y] [DecidableEq X] (T : Λ → Y → X → K) (V : Λ → X → Y → K)
    (h : ∀ l x' x, ∑ y, V l x' y * T l y x = if x' = x then 1 else 0)
    (x' x : X) (m a b c d : Λ × H) :
    (∑ l, ∑ j, ∑ y, (V l x' y * B.middle m l j) *
      (T l y x * contract O (B.left a) (B.lower b) (B.right c) (B.probe d) l j)) =
      if x' = x ∧ m = a ∧ m = b ∧ m = c ∧ m = d then 1 else 0 := by
  have step (l : Λ) (j : Jet J) (z : K) :
      (∑ y, (V l x' y * B.middle m l j) * (T l y x * z)) =
        (if x' = x then 1 else 0) * (B.middle m l j * z) := by
    simp only [mul_mul_mul_comm (V l x' _)]
    rw [← Finset.sum_mul, h]
  simp only [step, ← Finset.mul_sum, B.diagonal]
  by_cases hx : x' = x <;> simp [hx]

end Readable

end Singmaster.Rectangle
