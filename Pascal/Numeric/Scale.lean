module

public import Pascal.Numeric.API
public import Pascal.Taylor.Margins

/-!
# Numerical margins for prime intervals
-/

@[expose] public section
noncomputable section

namespace Singmaster.Numeric
open Real

variable {T : ℕ} {P : ℝ}

theorem base_large (ht : 1000000 ≤ T) : (1000000:ℝ) ≤ T := by exact_mod_cast ht

theorem power_control (ht : 1000000 ≤ T) (hp : 1 < P)
    (hl : (T:ℝ)^20 ≤ log P) :
    (10*(T:ℝ))^(10*T) < P ^ (1/(100*(T:ℝ)^3)) :=
  Taylor.power_control ht hp hl

theorem log_control (ht : 1000000 ≤ T) (hp : 1 < P)
    (hl : (T:ℝ)^20 ≤ log P) :
    ((T:ℝ)*log P)^100 < P ^ (sigma T / 10) :=
  Taylor.log_control ht hp hl

theorem sigma_small (ht : 1000000 ≤ T) : sigma T ≤ 1/(100*(T:ℝ)^3) :=
  Taylor.sigma_small ht

theorem scale (ht : 1000000 ≤ T) (hp : 1 < P)
    (hl : (T:ℝ)^20 ≤ log P) : Scale T P :=
  ⟨ht,hp,hl,power_control ht hp hl,log_control ht hp hl,sigma_small ht⟩

end Singmaster.Numeric
