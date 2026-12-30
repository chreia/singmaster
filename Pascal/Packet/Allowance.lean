module

public import Pascal.Packet.Prices
public import Pascal.Packet.Integral
public import Pascal.Transport.Estimate

/-!
# From additive transport rates to packet repairs

The costs of the initial path and the individual paths are normalized
by the same full section dimension. Restriction to small packets then
costs at most one fixed dimension ratio in each estimate.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Module Fintype Real

variable {K X U V : Type*} [Field K] [Fintype X] [DecidableEq X]
  {d e a b : ℕ} {t : ℚ}

theorem pad_estimate [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] {F : Mask → U →ₗ[K] V} {A B : X → Mask}
    {R : Layer X X d} (h : Estimate F A B R a t)
    (hd : d ∣ e) (he : 0 < e) (hh : e ≤ 2^b) :
    Estimate F A B (pad R hd he) (a+b) t := by
  obtain ⟨E,hc,hr⟩ := h
  apply Estimate.of_cost (pad_cost hc hd he) _ hr
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.div_le_self e d).trans hh)

variable {p A N L W q : ℕ} [Fact p.Prime]

/-- Absolute rank allowance for a fractional transport error. -/
noncomputable def allowance (p N A n : ℕ) [Fact p.Prime] (t : ℚ) : ℕ :=
  ⌊t * n * card (Allowed p N A)⌋₊

theorem allowance_le {n : ℕ} (ht : 0 ≤ t) :
    (allowance p N A n t : ℚ) ≤ t * n * card (Allowed p N A) :=
  Nat.floor_le (by positivity)

theorem allowance_real {n : ℕ} (ht : 0 ≤ t) :
    (allowance p N A n t : ℝ) ≤ (t : ℝ) * n * card (Allowed p N A) := by
  exact_mod_cast (allowance_le (p := p) (N := N) (A := A) (n := n) ht)

/-- Compare a full-section rank fraction with the smaller horizontal dimension. -/
theorem allowance_normalized {n : ℕ} {x : ℝ}
    (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A) (ht : 0 ≤ t)
    (he : (t : ℝ) * dimConst L W ≤ x) :
    (allowance p N A n t : ℝ) ≤ ↑(n * card (Small p A)) * x := by
  have hc : (card (Allowed p N A) : ℝ) ≤ dimConst L W * (card (Small p A) : ℝ) :=
    by exact_mod_cast allowed_ratio hq hN hA
  calc
    _ ≤ (t : ℝ) * n * card (Allowed p N A) := allowance_real ht
    _ ≤ (t : ℝ) * n * (dimConst L W * (card (Small p A) : ℝ)) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ↑(n * card (Small p A)) * ((t : ℝ) * dimConst L W) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

variable [CharP K p] {Λ σ M B : Type*}

local notation "F" => (fun m => fullSection N A (reduceMask p K m))

theorem allowance_cost {R : Layer X X d} {u v : X → Mask}
    (h : Estimate F u v R a t) :
    Cost F u v R (2^a) (allowance p N A (card X) t) := by
  have hc := h.floor
  rw [Module.finrank_pi] at hc
  exact hc

/-- The common discrepancy is shared by all centers, even though
their final matrices and the channel scalings can differ. -/
theorem estimate_repair (input : X → M) (output : X → B) (source : M → Mask)
    (target : Λ → σ → B → Mask) (c : Λ → σ → K) (mid : σ → X → Mask)
    (P : σ → Layer X X d) (S : Λ → σ → Layer X X e) {s : ℚ}
    (hp : ∀ i, Estimate F (source ∘ input) (mid i) (P i) a t)
    (hs : ∀ l i, Estimate F (mid i) (target l i ∘ output) (S l i) b s) :
    Nonempty ((packetBank p N A K input output source target
      (fun l i => ((P i).follow (S l i)).num) c).Repair
      (allowance p N A (card X) t) (allowance p N A (card X) s)) :=
  cost_repair input output source target c mid P S
    (fun i => allowance_cost (hp i)) (fun l i => allowance_cost (hs l i))

end Singmaster.Packet

