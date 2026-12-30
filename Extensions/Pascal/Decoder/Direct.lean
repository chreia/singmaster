module

public import Pascal.Decoder.Linear

/-!
# Decoding to the basis of center and order tags

The ordinary output coordinates can be the decoder indices themselves.
This keeps the center and the selected Taylor order visible after the
packet coordinates have been projected.
-/

@[expose] public section

namespace Singmaster.Decoder

open Packet (Upper Ambient Small decode project packet)
open Cuts (attach)

variable {K ι E U : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {p J d A N : ℕ} [Fact p.Prime] [CharP K p]

/-- A linear map from ambient packet and ordinary probe indices to
small packet and tag indices. The only mask data are the output masks. -/
noncomputable def direct (A N : ℕ) (V : U → E → Pool ι K) (ν : Channel ι → Upper p K) :
    (Input ι p N → E → K) →ₗ[K] (Output ι p A → U → K) where
  toFun x i u := ∑ s, ∑ j : Input ι p N,
    decode ν i (fun b => Pi.single (j b) 1) (inChannels (V u s)) * x j s
  map_add' x y := by
    funext i u
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext i u
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem direct_pure (V : U → E → Pool ι K) (ν : Channel ι → Upper p K)
    (w : E → K) (v : Channel ι → Ambient p N → K) (i : Output ι p A) (u : U) :
    direct A N V ν (attach _ w (Cuts.pure v)) i u = applyRow (decode ν i v) (V u) w := by
  simp only [direct, LinearMap.coe_mk, AddHom.coe_mk, attach, Cuts.pure, applyRow]
  apply Finset.sum_congr rfl
  intro s _
  rw [Packet.decode_matrix, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {k m n e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g}
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}
variable {bad : Finset (Channel ι)}

theorem direct_helper (h : ∀ i, Decodes k J m n e d a i (V i))
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (b.point j.1 i.2) * ν i)) :
    direct A N V ν (attach _ (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) (Cuts.pure v)) = 0 := by
  funext i u
  rw [direct_pure]
  exact (h u).helper_apply b j hk hA (packet_kills ν i v hd hv)

theorem direct_target (h : ∀ i, Decodes k J m n e d a i (V i))
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (a.point j.1 i.2) * ν i)) :
    direct A N V ν (attach _ (g.S₁ J r₁ r₂ j) (Cuts.pure v)) =
      attach _ (fun u => if j = u then (1:K) else 0)
        (Cuts.pure fun i => project ((Nat.le_add_right _ _).trans hd) (v i)) := by
  funext i u
  rw [direct_pure, ((h u).target_apply j hk hA (packet_kills ν i v hd hv)).1,
    Packet.decode_one ν i v ((Nat.le_add_right _ _).trans hd)]
  simp only [attach, LinearMap.coe_mk, AddHom.coe_mk, Cuts.pure, ite_mul, one_mul, zero_mul]

end Singmaster.Decoder
