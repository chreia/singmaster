module

public import Pascal.Decoder.Packet
public import Pascal.Cuts.Probe

/-!
# The linear decoding operator

The operator acts on all packet coordinates and the ordinary row together.
The same map at a given output mask works for target columns and helper
difference columns.
-/

@[expose] public section

namespace Singmaster.Decoder

open Packet (Upper Ambient Small project packet)
open Cuts (attach pure)

variable {K ι E : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {p J d A N : ℕ} [Fact p.Prime] [CharP K p]

/-- The full linear decoder associated to an ordinary square matrix
of channel polynomials. -/
noncomputable def linear (A N : ℕ) (G : E → E → Pool ι K) (ν : Channel ι → Upper p K) :
    (Input ι p N → E → K) →ₗ[K] (Output ι p A → E → K) where
  toFun x u r := ∑ s, ∑ i, matrix A N G ν r u s i * x i s
  map_add' x y := by
    funext u r
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext u r
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem linear_pure (A N : ℕ) (G : E → E → Pool ι K) (ν : Channel ι → Upper p K)
    (w : E → K) (v : Channel ι → Ambient p N → K) (u : Output ι p A) (r : E) :
    linear A N G ν (attach _ w (Cuts.pure v)) u r = read (matrix A N G ν) r u w v := by
  change (∑ s, ∑ i, matrix A N G ν r u s i * (w s * ∏ j, v j (i j))) = _
  simp only [read, mul_assoc]

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
variable {k m n e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}
variable {bad : Finset (Channel ι)}

theorem linear_helper (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (b.point j.1 i.2) * ν i)) :
    linear A N (post W V) ν (attach _ (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) (Cuts.pure v)) = 0 := by
  funext u r
  rw [linear_pure]
  exact matrix_helper h W b j hk hA ν u v hd hv r

theorem linear_target (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (a.point j.1 i.2) * ν i)) :
    let out := attach _ (W j) (Cuts.pure fun i => project ((Nat.le_add_right _ _).trans hd) (v i))
    linear A N (post W V) ν (attach _ (g.S₁ J r₁ r₂ j) (Cuts.pure v)) = out ∧
    linear A N (post W V) ν (attach _ (g.S₂ m e J r₁ r₂ j) (Cuts.pure v)) = out := by
  constructor
  · funext u r
    rw [linear_pure]
    exact (matrix_target h W j hk hA ν u v hd hv r).1
  · funext u r
    rw [linear_pure]
    exact (matrix_target h W j hk hA ν u v hd hv r).2

end Singmaster.Decoder
