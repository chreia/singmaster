module

public import Wide.FixedWide.Action

/-!
# Expanding a coded pair at total power T

The total Witt cost and ordinary degree both use a coefficient independent
of the radix length. The high divisor is expanded before its quotient.
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Pair Decoder Majority Polarization.Witt MvPolynomial Slot
open Products (P weights4 scale4)

variable {K : Type} [Field K] {p a M k L A B D U T J : ℕ} [Fact p.Prime] [CharP K p]
    {f g : Jet K}

def totalWidth (k D U : ℕ) := widthCost (D+376+(U+U+U)) U k
def lowRow (T J D U : ℕ) := T*(D+376+1) + J*(U+U+1)
def highRow (T D U : ℕ) := (D+382)*T + T*(U+U+U+1)

theorem width_le (ha : A ≤ D+376+(U+U+U)) (k : ℕ) :
    widthCost A U k ≤ totalWidth k D U :=
  Nat.add_le_add_right (Nat.mul_le_mul_right k ha) _

theorem image_amplify {R : Type} [CommRing R] (F : Filtration R) (φ : Jet K →+* R)
    (hf : F.bound A (φ f)) (hg : F.bound (A+B) (φ g)) (T J : ℕ) :
    F.bound (T*A+J*B) (φ (amplify T J f g)) := by
  rw [amplify, map_trunc]
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using
    F.trunc_bound (U := Finset.range T) (a := fun _ => A) (c := B)
      (A := φ ∘ fun _ => f) (B := φ ∘ fun _ => g) J (fun _ _ => hf) (fun _ _ => hg)

theorem low_expand (h : Second.Paired p M k D U f g) (hM : 0 < M) (hk : 0 < k)
    (hL : 2*U ≤ L) (a T J : ℕ) :
    Expand (codedChart K p a M (k*a) L)
      (lowRow T J D U * scale4 M (k*a) L)
      (T*(totalWidth k D U*p) + 4*p) 0 (C (substitute p a (amplify T J f g))) := by
  have h₁ := substituted h.1 hM hL a
  have h₂ := substituted (widen hk h.2.1) hM hL a
  apply reduce_bounds (Fact.out : p.Prime).pos
  · let R := weightFiltration K (ordinaryGrade a M (k*a) L)
    have ha := image_amplify R (substitute p a) h₁.1
      (R.mono h₂.1 (Nat.le_add_left _ _)) T J
    exact R.mono ha (le_of_eq (by unfold lowRow; ring))
  · let R := weightFiltration K (activeGrade a p)
    have hf := R.mono h₁.2 (Nat.mul_le_mul_right p
      (width_le (show D+376 ≤ D+376+(U+U+U) by omega) k))
    have hg := R.mono h₂.2 (Nat.mul_le_mul_right p
      (width_le (show U+U ≤ D+376+(U+U+U) by omega) k))
    exact R.mono (image_amplify R (substitute p a) hf
      (R.mono hg (Nat.le_add_right _ 0)) T J) (by simp)

theorem expand_divisor (K : Type) [Field K] (p a M N L : ℕ) [Fact p.Prime] [CharP K p] :
    Expand (codedChart K p a M N L) (scale4 M N L) 0 1 (C (substitute p a (q₁ p M))) := by
  have hv : substitute p a (X (.inl x) : Jet K) = X (.inr 0,false) := substitute_base p a 0
  rw [q₁, Products.map_P, map_pow, hv, Products.map_P, map_pow]
  have he : M * weights4 M N L 0 = scale4 M N L := (Nat.mul_assoc _ _ _).symm
  rw [← he]
  exact (codedBase K p a M N L 0).falling rfl

theorem high_expand (h : Paired p M k D U f g) (hM : 0 < M) (hk : 0 < k)
    (hL : 2*U ≤ L) (a T : ℕ) :
    Expand (codedChart K p a M (k*a) L)
      (highRow T D U * scale4 M (k*a) L)
      (T*(totalWidth k D U*p) + 4*p) ((D+382)*T) (C (substitute p a (g^T))) := by
  obtain ⟨H,hg,hH⟩ := h.quotient hM hk
  have hh := substituted (widen hk (Controlled.of_width hH)) hM hL a
  have ht : Expand (codedChart K p a M (k*a) L)
      (T*(U+U+U+1)*scale4 M (k*a) L) (T*(totalWidth k D U*p)+4*p)
      0 (C (substitute p a H ^ T)) := by
    apply reduce_bounds (Fact.out : p.Prime).pos
    · let R := weightFiltration K (ordinaryGrade a M (k*a) L)
      exact R.mono (R.power hh.1 T) (le_of_eq (by ring))
    · let R := weightFiltration K (activeGrade a p)
      exact R.power (R.mono hh.2 (Nat.mul_le_mul_right p
        (width_le (show U+U+U ≤ D+376+(U+U+U) by omega) k))) T
  have hx := (expand_divisor K p a M (k*a) L).power ((D+382)*T)
  rw [hg,mul_pow, ← pow_mul,map_mul,map_pow,map_pow,map_mul,map_pow,highRow,Nat.add_mul]
  simpa only [Nat.mul_zero, Nat.mul_one, Nat.add_zero, Nat.zero_add] using hx.times ht

end Singmaster.FixedWide
