module

public import Pascal.Decoder.Direct
public import Wide.Growing.Joint

/-!
# Decoding with independent channel centers

A sampled residual has bounded degree in each channel and high total order
at the channel centers. The ordinary grid and the channel centers are
independent inputs.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Decoder

open Packet (Upper Ambient Channels decode project packet)
open Cuts (attach)

variable {K ι E U : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype E]
variable {p J d A N : ℕ} [Fact p.Prime] [CharP K p]

/-- The tagged linear operator with coefficients in all the channel variables. -/
def directWide (A N : ℕ) (V : U → E → Channels (Channel ι) K)
    (ν : Channel ι → Upper p K) :
    (Input ι p N → E → K) →ₗ[K] (Output ι p A → U → K) where
  toFun x i u := ∑ s, ∑ j : Input ι p N,
    decode ν i (fun b => Pi.single (j b) 1) (V u s) * x j s
  map_add' x y := by
    funext i u
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext i u
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem direct_pureWide (V : U → E → Channels (Channel ι) K) (ν : Channel ι → Upper p K)
    (w : E → K) (v : Channel ι → Ambient p N → K) (i : Output ι p A) (u : U) :
    directWide A N V ν (attach _ w (Cuts.pure v)) i u =
      decode ν i v (∑ s, w s • V u s) := by
  simp only [directWide, LinearMap.coe_mk, AddHom.coe_mk, attach, Cuts.pure,
    map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Packet.decode_matrix, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

variable {X Y X' Y' : Type} [DecidableEq X] [DecidableEq Y]
variable {k L m e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]

/-- The two polynomial conditions at the channel centers of one sample. -/
def AtWide (p d L : ℕ) [Fact p.Prime] [CharP K p]
    (a : Channel ι → ℤ) (F : Channels (Channel ι) K) : Prop :=
  Packet.Split p d F ∧
  Polarization.Witt.shift p (fun c => (a c : Graph.W p K)) F ∈
    orderIdeal K (Polarization.Witt.weight p) (L+1)

/-- The contraction on target samples reproduces the tag basis. -/
def TargetWide (p d L : ℕ) [Fact p.Prime] [CharP K p]
    (g : Products.Grid X Y K) (α : X × Y → Channel ι → ℤ)
    (V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Channels (Channel ι) K) : Prop :=
  ∀ i j, AtWide p d L (α j.1)
    ((∑ s, g.S₁ J r₁ r₂ j s • V i s) - if j = i then 1 else 0)

/-- The contraction on helper difference samples vanishes. -/
def HelperWide (p d L m e : ℕ) [Fact p.Prime] [CharP K p]
    (z : Products.Grid X' Y' K) (α : X' × Y' → Channel ι → ℤ)
    (V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Channels (Channel ι) K) : Prop :=
  ∀ i j, AtWide p d L (α j.1)
    (∑ s, (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) s • V i s)

variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Channels (Channel ι) K}
variable {bad : Finset (Channel ι)}

omit [DecidableEq X] [DecidableEq Y] in
theorem direct_helperWide {z : Products.Grid X' Y' K} {α : X' × Y' → Channel ι → ℤ}
    (h : HelperWide p d L m e z α V)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k)
    (hA : Fintype.card (Channel ι) * A + k*d ≤ L)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (α j.1 i : Graph.W p K) * ν i)) :
    directWide A N V ν (attach _ (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) (Cuts.pure v)) = 0 := by
  funext i u
  rw [direct_pureWide]
  obtain ⟨hs,ho⟩ := h u j
  exact Packet.decode_zero_joint ν i v (fun c => (α j.1 c : Graph.W p K)) bad hd hs hk hA ho hv

theorem direct_targetWide {g : Products.Grid X Y K} {α : X × Y → Channel ι → ℤ}
    (h : TargetWide p d L g α V)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k)
    (hA : Fintype.card (Channel ι) * A + k*d ≤ L)
    (ν : Channel ι → Upper p K) (v : Channel ι → Ambient p N → K)
    (hd : A + d ≤ N)
    (hv : ∀ i ∉ bad, v i ∈ packet N A (Upper.center (α j.1 i : Graph.W p K) * ν i)) :
    directWide A N V ν (attach _ (g.S₁ J r₁ r₂ j) (Cuts.pure v)) =
      attach _ (fun u => if j = u then (1:K) else 0)
        (Cuts.pure fun i => project ((Nat.le_add_right _ _).trans hd) (v i)) := by
  funext i u
  rw [direct_pureWide]
  obtain ⟨hs,ho⟩ := h u j
  have he := Packet.decode_zero_joint ν i v (fun c => (α j.1 c : Graph.W p K)) bad hd hs hk hA ho hv
  rw [map_sub, sub_eq_zero] at he
  rw [he, apply_ite (decode ν i v), Packet.decode_one ν i v ((Nat.le_add_right _ _).trans hd),
    map_zero]
  simp only [attach, LinearMap.coe_mk, AddHom.coe_mk, Cuts.pure, ite_mul, one_mul, zero_mul]

end Singmaster.Decoder
