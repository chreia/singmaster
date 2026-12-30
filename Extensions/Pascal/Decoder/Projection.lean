module

public import Pascal.Decoder.Rectangle

/-!
# Recovering ordinary probe columns from the tagged output

Postcomposing the decoder with the target probe matrix restores each
ordinary probe column. The postcomposition is fixed across the target
and every helper, irrespective of their masks and transport matrices.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Transport (Mask)
open Rectangle (Poly actual ideal raw)
open Products (castMatrix Jet)
open Cuts (rectangle)

variable {K ι E U U' Λ L : Type} [Field K] [Fintype ι] [DecidableEq ι]
variable {p A N J k : ℕ}

theorem ideal_project [Fintype Λ] [DecidableEq Λ]
    (K : Type) [Field K] (z : Λ → Fin 4 → ℤ) (F : L → Poly ℤ) (W : U → Poly ℤ)
    (l : Λ) (j : Jet J) (a b c : L) (q : U) :
    (∑ i, castMatrix K (raw z W J) i q * ideal K z F J l j a b c i) =
      actual K z F W J l j a b c q := by
  rw [ideal_column, actual_column, Rectangle.raw_cast]
  simp only [Cuts.column, map_mul, MvPolynomial.coeff_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  have hj := j.property
  rw [← Finset.mem_antidiagonal.mp ht, map_add] at hj
  let u : Jet J := ⟨t.2, by omega⟩
  rw [Finset.sum_eq_single (l,u)]
  · simp only [u, and_self, ite_true, mul_one, Rectangle.ordinary]
    exact mul_comm _ _
  · intro v _ hv
    rw [ite_eq_right, mul_zero, mul_zero]
    exact fun h => hv (Prod.ext h.1.symm (Subtype.ext h.2.symm))
  · exact fun h => False.elim (h (Finset.mem_univ _))

namespace Operator

variable (D : Operator ι K E U p A N) [Fintype U] (W : U → U' → K)

/-- Postcompose on the ordinary output alone. -/
def project : Operator ι K E U' p A N :=
  fun ν => {
    toFun x i s := ∑ j, W j s * D ν x i j
    map_add' x y := by
      funext i s
      simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' r x := by
      funext i s
      simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  }

variable {D W}
variable {I O R S M : Type} {out : O → Mask}
variable {T : Cuts.Bank K Λ (Channel ι) I O (Packet.Small p A) (Packet.Ambient p N) R S}
variable {F : Cuts.Features K Λ M L L L E} {G : Cuts.Features K Λ M L L L U}
variable {G' : Cuts.Features K Λ M L L L U'}

theorem Helper.project (h : D.Helper out T k F) (W : U → U' → K) :
    (D.project W).Helper out T k F := by
  funext x q r
  apply Finset.sum_congr rfl
  exact fun j _ => congrArg (W j r.2.2 * ·)
    (congrFun (congrFun (congrFun h x) q) (r.1,r.2.1,j))

theorem Target.project (h : D.Target out T k F G) (W : U → U' → K)
    (hG : ∀ l u a b c s, ∑ j, W j s * G l u a b c j = G' l u a b c s) :
    (D.project W).Target out T k F G' := by
  funext x q r
  simp only [Pi.sub_apply, operate, Operator.project, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show rectangle G' (idealPacket T) x q r =
        ∑ j, W j r.2.2 * rectangle G (idealPacket T) x q (r.1,r.2.1,j) by
      simp only [rectangle, ← mul_assoc, ← Finset.sum_mul, hG]]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub]
  exact congrArg (W j r.2.2 * ·)
    (congrFun (congrFun (congrFun h x) q) (r.1,r.2.1,j))

theorem Target.primary [Fintype Λ] [DecidableEq Λ]
    {D : Operator ι K E (Λ × Jet J) p A N}
    {z : Λ → Fin 4 → ℤ} {F : L → Poly ℤ} {W : E → Poly ℤ}
    (h : D.Target out T k (actual K z F W J) (ideal K z F J)) :
    (D.project (castMatrix K (raw z W J))).Target out T k (actual K z F W J) (actual K z F W J) :=
  h.project _ (ideal_project K z F W)

end Operator

end Singmaster.Decoder
