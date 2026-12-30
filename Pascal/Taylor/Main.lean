module

public import Pascal.Taylor.Reduction
public import Pascal.Vinogradov.Main

/-!
# Cancellation for reciprocal powers on a polynomial scale

One shift of variable, a finite Taylor expansion and the Vinogradov
moment estimate give a saving of P^(1/T^10) when log P is at least T^20.
-/

@[expose] public section

namespace Singmaster.Taylor

theorem cancel {T : ℕ} {P : ℝ} (hT : 1000000 ≤ T) (hP : 1 < P)
    (hL : (T:ℝ)^20 ≤ Real.log P) : IntCancel T P :=
  of_mean_value ⟨hT,hP,hL⟩ fun _ hH _ =>
    Vinogradov.mean_value (k := 4*T) (by omega) hH

end Singmaster.Taylor
