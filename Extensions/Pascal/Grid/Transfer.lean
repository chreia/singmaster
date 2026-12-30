module

public import Pascal.Grid.Targets
public import Pascal.Affine.Transfer

/-!
# Bounded transfer for all translates of an auxiliary polynomial

The certificate contains the signed polynomial identity, a nonzero value
at every target, and coordinate degree bounds for all the coefficients.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Grid

open Singmaster.Affine (Poly axis rect good)
open Singmaster.Products (extra_le)

variable {K : Type*} [Field K] {τ : Type*}

/-- The bivariate identity before substitution of the base slots. -/
structure Transfer (B M₁ M₂ d : ℕ) (T : Finset τ) (φ : τ → K × K) (f : Poly K) where
  A : Poly K
  H₀ : Poly K
  H₁ : Poly K
  H : ↥(shiftBox M₁ M₂) → Poly K
  identity : A = H₀ * axis K 0 M₁ d + H₁ * axis K 1 M₂ d -
    ∑ z, H z * translate z.val f
  degree_left : A.degreeOf 0 ≤ 3 * B * M₁
  degree_right : A.degreeOf 1 ≤ 3 * B * M₂
  nonvanishing : good T φ A
  bound : ∀ z, H z ∈ rect K 0 1 ((d+4*B)*M₁) ((d+4*B)*M₂)
  bound₀ : H₀ ∈ rect K 0 1 ((d+4*B)*M₁) ((d+4*B)*M₂)
  bound₁ : H₁ ∈ rect K 0 1 ((d+4*B)*M₁) ((d+4*B)*M₂)

/-- A single characteristic threshold for both the lines and the affine step. -/
def transferThreshold (B M₁ M₂ n N : ℕ) : ℕ :=
  max (lineThreshold B M₁ M₂ n N)
    (2 * (B*M₁) * (B*M₂) + 2 * (B*M₁) + 2 * (B*M₂))

variable {B M₁ M₂ k m n N a b p : ℕ} {T : Finset τ} {φ : τ → K × K}
  [Fintype K] [CharP K p] {f : Poly K}

/-- Transfer over the given finite field. The finite target family may
have repetitions, or be only a subset of a rectangular window. -/
theorem transfer_translates
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * M₁) (hf₂ : f.degreeOf 1 ≤ B * M₂)
    (hB : 0 < B) (hM : M₁ ≤ M₂) (hlarge : 2500 * B ≤ M₂) (hm : M₂ ≤ 2 * m)
    (hp : transferThreshold B M₁ M₂ n N < p) (hn : M₁ ≤ n) (hN : M₂ ≤ N)
    (hfar : ¬ ∃ w, NearLine (200 * B) m n N w) (hw : inWindow M₁ M₂ n N T φ)
    (hT : T.card < Fintype.card K) (d : ℕ) :
    Nonempty (Transfer B M₁ M₂ d T φ f) := by
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hp
  have hsep := separated_translates hf hf₁ hf₂ hB hM hlarge hm hp₁ hn hN hfar hw
  have hg := good_axis hB hp₁ hn hw d
  have hne : ∃ z : ↥(shiftBox M₁ M₂), translate z.val f ≠ 0 :=
    ⟨⟨(0,0), by simp⟩, (translate_ne_zero _).mpr hf⟩
  have hd (z : ↥(shiftBox M₁ M₂)) :
      (translate z.val f).degreeOf 0 ≤ B*M₁ ∧ (translate z.val f).degreeOf 1 ≤ B*M₂ := by
    simpa only [degreeOf_translate] using And.intro hf₁ hf₂
  obtain ⟨A,H₀,H₁,H,he,ha,hb,hg',hh,hh₀,hh₁⟩ :=
    Affine.transfer hne hsep hd (hp₂.trans_le (char_le_card K)) hT hg
  exact ⟨⟨A,H₀,H₁,H,he, by simpa only [Nat.mul_assoc] using ha,
    by simpa only [Nat.mul_assoc] using hb, hg',
    by simpa only [Nat.add_mul, Nat.mul_assoc] using hh,
    by simpa only [Nat.add_mul, Nat.mul_assoc] using hh₀,
    by simpa only [Nat.add_mul, Nat.mul_assoc] using hh₁⟩⟩

/-- The full target family with independently specified extra lengths. -/
theorem transfer_window
    (hk : 0 < k) (hm : 0 < m) (ha : a ≤ k) (hb : b ≤ m)
    (hn : 2*k ≤ n) (hN : 2*m ≤ N)
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * (k+a)) (hf₂ : f.degreeOf 1 ≤ B * (m+b))
    (hB : 0 < B) (hM : k+a ≤ m+b) (hlarge : 2500 * B ≤ m+b)
    (hp : transferThreshold B (k+a) (m+b) n N < p)
    (hfar : ¬ ∃ w, NearLine (200 * B) m n N w) (d : ℕ) :
    Nonempty (Transfer B (k+a) (m+b) d Finset.univ (windowPoint K n N a b) f) :=
  transfer_translates hf hf₁ hf₂ hB hM hlarge (by omega) hp (by omega) (by omega) hfar
    (windowPoint_mem K k m n N a b) (window_card_lt K hk hm (max_lt_iff.mp hp).1) d

theorem transfer_floorTargets {R : Type*} [CommSemiring R] [LinearOrder R]
    [IsOrderedRing R] [FloorSemiring R] {δ : R} {t : ℕ}
    (h : Left t n k) (H : Left t N m) (hkm : k ≤ m) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1)
    (hf : f ≠ 0) (hf₁ : f.degreeOf 0 ≤ B * (k+⌊δ * k⌋₊))
    (hf₂ : f.degreeOf 1 ≤ B * (m+⌊δ * m⌋₊))
    (hB : 0 < B) (hlarge : 2500 * B ≤ m)
    (hp : transferThreshold B (k+⌊δ * k⌋₊) (m+⌊δ * m⌋₊) n N < p)
    (hfar : ¬ ∃ w, NearLine (200 * B) m n N w) (d : ℕ) :
    let a := ⌊δ * k⌋₊
    let b := ⌊δ * m⌋₊
    Nonempty (Transfer B (k+a) (m+b) d Finset.univ (windowPoint K n N a b) f) := by
  have hab : ⌊δ * k⌋₊ ≤ ⌊δ * m⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkm) hδ₀)
  exact transfer_window h.1.1 H.1.1 (extra_le hδ k) (extra_le hδ m) h.2 H.2 hf hf₁ hf₂ hB
    (Nat.add_le_add hkm hab) (by omega) hp hfar d

end Singmaster.Grid
