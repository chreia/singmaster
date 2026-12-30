module

public import Pascal.Packet.Transfer

/-!
# Dyadic rank budgets for packet banks

The rate estimate is rational and the rank is rounded down once.
The bounds below retain the full exponent after replacing the
full section dimension by the smaller input dimension.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Fintype Real

variable {p N A n r E L W q u v : ℕ} [Fact p.Prime] {t : ℚ}

theorem allowance_mono {s : ℚ} (h : t ≤ s) :
    allowance p N A n t ≤ allowance p N A n s := by
  unfold allowance
  exact Nat.floor_mono (by gcongr)

theorem allowance_mul (ht : t ≤ (E : ℚ)/2^r) :
    2^r * allowance p N A n t ≤ E * (n * card (Allowed p N A)) := by
  have hh := allowance_le (p := p) (N := N) (A := A) (n := n)
    (by positivity : 0 ≤ (E : ℚ)/2^r)
  have he := (Nat.cast_le.mpr (allowance_mono ht)).trans hh
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    mul_comm, mul_assoc (E : ℚ)] at he
  exact_mod_cast he

theorem allowance_exp {x : ℝ}
    (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A)
    (ht : t ≤ (E : ℚ)/2^u) (he : E*dimConst L W ≤ 2^v)
    (hv : v ≤ u) (hx : 2*x ≤ (u:ℝ)-v) :
    (allowance p N A n t : ℝ) ≤ ↑(n * card (Small p A)) * exp (-x) :=
  normalized_dyadic hq hN hA (allowance_mul ht) he hv hx

theorem allowance_packet {x : ℝ}
    (hq : 0 < q) (hA : q ≤ W*A)
    (ht : t ≤ (E : ℚ)/2^u) (he : E*dimConst L W ≤ 2^v)
    (hv : v ≤ u) (hx : 2*x ≤ (u:ℝ)-v) :
    (allowance p (L*q*p) (A*p) n t : ℝ) ≤ ↑(n * card (Small p (A*p))) * exp (-x) :=
  allowance_exp hq le_rfl ((Nat.mul_le_mul_right p hA).trans_eq (Nat.mul_assoc _ _ _))
    ht he hv hx

variable {Λ σ X M B K : Type*} [Field K] [Fintype X] [DecidableEq X] [CharP K p]
  {d e h b E' u' : ℕ} {s : ℚ} {x y : ℝ}

local notation "F" => (fun m => fullSection N A (reduceMask p K m))

/-- The two numerical conditions on ranks in the estimate for the
error rectangle, together with the repair which realizes the ranks. -/
theorem normalized_repair (input : X → M) (output : X → B) (source : M → Mask)
    (target : Λ → σ → B → Mask) (mid : σ → X → Mask)
    {P : σ → Layer X X d} {T : Λ → σ → Layer X X e}
    (hp : ∀ i, Estimate F (source ∘ input) (mid i) (P i) h t)
    (ht : ∀ l i, Estimate F (mid i) (target l i ∘ output) (T l i) b s)
    (hq : 0 < q) (hN : N ≤ L*q*p) (hA : q*p ≤ W*A)
    (h₁ : t ≤ (E : ℚ)/2^u) (h₂ : s ≤ (E' : ℚ)/2^u')
    (he : E*dimConst L W ≤ 2^v) (he' : E'*dimConst L W ≤ 2^v)
    (hv : v ≤ u) (hv' : v ≤ u')
    (hx : 2*x ≤ (u:ℝ)-v) (hy : 2*y ≤ (u':ℝ)-v) :
    ∃ r₁ r₂ : ℕ, Nonempty ((packetBank p N A K input output source target
        (channelNum (pathLayer P T)) (fun _ _ => 1)).Repair r₁ r₂) ∧
      (r₁ : ℝ) ≤ ↑(card X * card (Small p A)) * exp (-x) ∧
      (r₂ : ℝ) ≤ ↑(card X * card (Small p A)) * exp (-y) :=
  ⟨_,_,pathLayer_repair input output source target mid hp ht,
    allowance_exp hq hN hA h₁ he hv hx, allowance_exp hq hN hA h₂ he' hv' hy⟩

end Singmaster.Packet

