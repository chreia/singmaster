module

public import Pascal.Products.Targets
public import Pascal.Products.Hermite

/-!
# Distinct nodes at every center

All shifts are distinct after each congruent lift, provided the modulus
is larger than the largest shift. The same statement after casting
holds over any characteristic zero field.
-/

@[expose] public section

namespace Singmaster.Products

variable {n m t b q p : ℕ}

theorem targetRow_x_pos (h : Left t n m) (hb : b ≤ m) (a : Fin (b+1)) :
    0 < (targetRow h hb a).x := by
  have := h.1.1
  have := h.2
  rw [targetRow_x]
  omega

/-- Congruent lifts of the shifts remain distinct, independently of the choice of lift. -/
theorem shifted_injective {x : Fin (b+1) → ℕ} (hb : b < q)
    (hx : ∀ i, x i ≡ n + i.val [MOD q]) : Function.Injective x := by
  intro i j he
  have h : n + i.val ≡ n + j.val [MOD q] := by
    refine (hx i).symm.trans ?_
    rw [he]
    exact hx j
  have h' := Nat.ModEq.add_left_cancel' n h
  have hi : i.val < q := by omega
  have hj : j.val < q := by omega
  exact Fin.ext (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using h')

theorem lift_injective (h : Left t n m) (hb : b ≤ m) (hq : b < q) (hcop : q.Coprime t) :
    Function.Injective (fun a =>
      ((targetRow h hb a).lift (by have := h.1.1; omega) (by omega) hcop).x) := by
  refine shifted_injective (n := n) hq (fun i => ?_)
  exact ((targetRow h hb i).lift_spec _ _ hcop).2.2.2.1

theorem primeLift_injective (h : Left t n m) (hb : b ≤ m) (hp : p.Prime)
    (ht : ¬ p ∣ t) (s : ℕ) (hq : b < p^s) :
    Function.Injective (fun a =>
      ((targetRow h hb a).primeLift (by have := h.1.1; omega) hp ht s).x) :=
  lift_injective h hb hq (hp.coprime_pow_of_not_dvd ht).symm

theorem target_nodes (K : Type*) [Field K] [CharZero K] (h : Left t n m) (hb : b ≤ m) :
    Function.Injective (fun a => ((targetRow h hb a).x : K)) :=
  Nat.cast_injective.comp (targetRow_injective h hb)

theorem helper_nodes (K : Type*) [Field K] [CharZero K] (h : Left t n m) (hb : b ≤ m)
    (hq : b < q) (hcop : q.Coprime t) :
    Function.Injective (fun a =>
      (((targetRow h hb a).lift (by have := h.1.1; omega) (by omega) hcop).x : K)) :=
  Nat.cast_injective.comp (lift_injective h hb hq hcop)

end Singmaster.Products
