module

public import Pascal.Decoder.ChannelRows

/-!
# Postcomposition by an ordinary matrix

Combining the decoding rows with the first target matrix gives a square
operator on ordinary row coordinates. When applied at the target it fixes
each first probe column, up to the scalar obtained from the constant
packet polynomial. At each helper it annihilates the difference column.
-/

@[expose] public section

namespace Singmaster.Decoder

open Graph Majority MvPolynomial

variable {K ι E I : Type} [Field K] [Fintype E] [Fintype I]
variable {p J d A : ℕ}

/-- Recombine decoding rows, for instance with the target matrix. -/
noncomputable def post (W : I → E → K) (V : I → E → Pool ι K) (r s : E) : Pool ι K :=
  ∑ i, C (W i r) * V i s

theorem post_contract (W : I → E → K) (V : I → E → Pool ι K) (r : E) (u : E → K) :
    contract (post W V r) u = ∑ i, C (W i r) * contract (V i) u := by
  simp only [post, contract, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem contract_sub (v : E → Pool ι K) (x y : E → K) :
    contract v (x - y) = contract v x - contract v y := by
  simp [contract, mul_sub, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem post_weighted [DecidableEq ι] (W : I → E → K) {V : I → E → Pool ι K}
    (h : ∀ i s j, Weighted (localWeight p j) d (V i s)) (r s : E) (j : ι) :
    Weighted (localWeight p j) d (post W V r s) := by
  let F := weightFiltration K (localWeight p j)
  apply F.sum
  intro i _
  simpa using F.times (weighted_C _ (W i r)) (h i s j)

/-- Read the polynomial matrix against any linear functional on the channels. -/
noncomputable def applyRow (Λ : Packet.Channels (Channel ι) K →ₗ[K] K)
    (v : E → Pool ι K) (w : E → K) : K := ∑ s, Λ (inChannels (v s)) * w s

theorem applyRow_eq (Λ : Packet.Channels (Channel ι) K →ₗ[K] K)
    (v : E → Pool ι K) (w : E → K) :
    applyRow Λ v w = Λ (inChannels (contract v w)) := by
  rw [applyRow, inChannels_contract, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (inChannels _), ← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

theorem applyRow_post (Λ : Packet.Channels (Channel ι) K →ₗ[K] K)
    (W : I → E → K) (V : I → E → Pool ι K) (r : E) (u : E → K) :
    applyRow Λ (post W V r) u = ∑ i, W i r * applyRow Λ (V i) u := by
  rw [applyRow_eq, post_contract, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, inChannels_C, ← smul_eq_C_mul, map_smul, smul_eq_mul, applyRow_eq]

variable [DecidableEq ι] [Fact p.Prime] [CharP K p]

/-- A linear test on the packet channels that kills all excess terms. -/
def Kills (A d : ℕ) (a : Fin 4 → W p K) (bad : Finset (Channel ι))
    (Λ : Packet.Channels (Channel ι) K →ₗ[K] K) : Prop :=
  ∀ f, Vanishes A d a bad f → Λ (inChannels f) = 0

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
variable {k m n e : ℕ} {r₁ r₂ : Products.Exp4 → Prop}
variable [Fintype (Subtype r₁)] [Fintype (Subtype r₂)]
variable {g : Products.Grid X Y K} {a : Lift p m n g} {i : (X × Y) × Products.Jet J}
variable {v : RowIndex r₁ r₂ → Pool ι K} {bad : Finset (Channel ι)}
variable {Λ : Packet.Channels (Channel ι) K →ₗ[K] K}

theorem Decodes.helper_apply (h : Decodes k J m n e d a i v)
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (hΛ : Kills A d (b.point j.1) bad Λ) :
    applyRow Λ v (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) = 0 := by
  rw [applyRow_eq, contract_sub]
  exact hΛ _ (h.helper_channels b j hk hA)

theorem Decodes.target_apply (h : Decodes k J m n e d a i v)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (hΛ : Kills A d (a.point j.1) bad Λ) :
    applyRow Λ v (g.S₁ J r₁ r₂ j) = (if j = i then Λ 1 else 0) ∧
    applyRow Λ v (g.S₂ m e J r₁ r₂ j) = (if j = i then Λ 1 else 0) := by
  have aux (w : RowIndex r₁ r₂ → K)
      (hv : Vanishes A d (a.point j.1) bad (contract v w - if j = i then 1 else 0)) :
      applyRow Λ v w = if j = i then Λ 1 else 0 := by
    have he := hΛ _ hv
    rw [map_sub, map_sub, sub_eq_zero] at he
    rw [applyRow_eq, he]
    split <;> simp
  have ht := h.target_channels j hk hA
  exact ⟨aux _ ht.1, aux _ ht.2⟩

variable [Fintype X] [Fintype Y]
variable {V : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → Pool ι K}

/-- A common postcomposition works for every helper. -/
theorem post_helper (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    {X' Y' : Type} {z : Products.Grid X' Y' K} (b : Lift p m n z)
    (j : (X' × Y') × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (hΛ : Kills A d (b.point j.1) bad Λ) (r : RowIndex r₁ r₂) :
    applyRow Λ (post W V r) (z.S₁ J r₁ r₂ j - z.S₂ m e J r₁ r₂ j) = 0 := by
  rw [applyRow_post]
  exact Finset.sum_eq_zero fun i _ => by rw [(h i).helper_apply b j hk hA hΛ, mul_zero]

/-- Choose W to be the first probe to recover its entire ordinary column. -/
theorem post_target (h : ∀ i, Decodes k J m n e d a i (V i))
    (W : (X × Y) × Products.Jet J → RowIndex r₁ r₂ → K)
    (j : (X × Y) × Products.Jet J) (hk : bad.card ≤ k) (hA : 4 * A ≤ J * p)
    (hΛ : Kills A d (a.point j.1) bad Λ) (r : RowIndex r₁ r₂) :
    applyRow Λ (post W V r) (g.S₁ J r₁ r₂ j) = W j r * Λ 1 ∧
    applyRow Λ (post W V r) (g.S₂ m e J r₁ r₂ j) = W j r * Λ 1 := by
  have h₁ (i) := ((h i).target_apply j hk hA hΛ).1
  have h₂ (i) := ((h i).target_apply j hk hA hΛ).2
  simp [applyRow_post, h₁, h₂, mul_ite]

end Singmaster.Decoder
