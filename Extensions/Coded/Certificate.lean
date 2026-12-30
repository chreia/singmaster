module

public import Coded.Comparison

/-!
# The comparison certificate
-/

@[expose] public section
open ArithmeticProofFramework
namespace Singmaster.Growing
open Arithmetic

theorem verified : Certificate := by
  obtain ⟨C⟩ := Arithmetic.certificate
  intro D g τ hD _ _
  let W := Site.W (Prices.horizontal g) τ
  let K := Stage.charge W (Prices.xi D)
  have hw : 1 ≤ W := le_add_of_nonneg_left (FlatRealization.vleftNonneg _)
  have hk : 0 ≤ K := Stage.charge_nonneg (zero_lt_one.trans_le hw) (Prices.xi_mem hD).1
  refine ⟨W,K,hw,hk,?_⟩
  intro σ j t m m' centers he d
  have : Finite (σ.Probes t m m') := centers.shape.finite
  let _ : Fintype (σ.Probes t m m') := Fintype.ofFinite _
  exact d.contradiction C rfl (by rw [he]) hk

end Singmaster.Growing
