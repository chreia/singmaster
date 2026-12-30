module

public import Pascal.Decoder.Operation

/-!
# Coordinates of the decoded corner

Flattening the packet and the ordinary coordinate gives a single matrix.
Its entries depend only on the output masks. The remaining coordinate
of the right side is left untouched.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Transport (Mask)
open Cuts (rectangle)

variable {K ι E U : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p A N : ℕ}

namespace Operator

variable (D : Operator ι K E U p A N)

/-- The fourth corner as a matrix on product indices. -/
def entries [DecidableEq E] (ν : Channel ι → Mask) :
    Matrix (Output ι p A × U) (Input ι p N × E) K :=
  Matrix.of fun j i =>
    D ν (Pi.single i.1 (Pi.single i.2 1)) j.1 j.2

variable [Fact p.Prime]

theorem apply_entries [DecidableEq E] [Fintype E] (ν : Channel ι → Mask)
    (x : Input ι p N → E → K) (j : Output ι p A × U) :
    D ν x j.1 j.2 = ∑ i, D.entries ν j i * x i.1 i.2 := by
  have hx : x = ∑ i : Input ι p N × E, x i.1 i.2 • Pi.single i.1 (Pi.single i.2 1) := by
    funext u v
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp [Pi.single_apply, ite_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem apply_mulVec [DecidableEq E] [Fintype E] (ν : Channel ι → Mask)
    (x : Input ι p N × E → K) :
    Function.uncurry (D ν (Function.curry x)) = (D.entries ν).mulVec x := by
  funext j
  exact D.apply_entries ν (Function.curry x) j

end Operator

variable {I O Λ J L : Type} [Fact p.Prime]

theorem operate_entries [DecidableEq E] [Fintype E]
    (D : Operator ι K E U p A N) (out : O → Mask)
    (Z : Cuts.Left (Channel ι → I) L (Output ι p A) L →
      Cuts.Middle Λ J (Channel ι → O) → Cuts.Right L (Input ι p N) E → K)
    (x : Cuts.Left (Channel ι → I) L (Output ι p A) L)
    (q : Cuts.Middle Λ J (Channel ι → O)) (r : Cuts.Right L (Output ι p A) U) :
    operate D out Z x q r =
      ∑ i, D.entries (out ∘ q.2.2) r.2 i * Z x q (r.1,i) :=
  D.apply_entries (out ∘ q.2.2) (fun v s => Z x q (r.1,v,s)) r.2

end Singmaster.Decoder
