module

public import Pascal.Prices.Geometry
public import Pascal.Products.DimensionBounds

/-!
# Logarithmic loss from retaining moments
-/

@[expose] public section

noncomputable section
namespace Singmaster.Prices

open Real Products

def momentLoss : ℝ := 4*log 16

theorem momentLoss_nonneg : 0 ≤ momentLoss :=
  mul_nonneg (by norm_num) (log_nonneg (by norm_num))

end Singmaster.Prices
