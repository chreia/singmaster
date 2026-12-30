module

public import Pascal.MixedDecoder.Approximation

/-!
# Normalization at a single target
-/

@[expose] public section

noncomputable section
namespace Singmaster.MixedDecoder

open Contact Graph Decoder Majority FixedWide Polarization.Witt MvPolynomial
open Products (scale4 weights4)

structure Normal (p M a b c L T J C₀ d : ℕ) [Fact p.Prime]
    {K : Type} [Field K] [CharP K p] (z : Fin 4 → ℤ) (A H : Mixed 0 K) : Prop where
  ordA : Weighted (weights4 M M L) (lowCost T J C₀ d * scale4 M M L) A
  ordH : Weighted (weights4 M M L) (C₀*T * scale4 M M L) H
  witA : ∀ i, Weighted (weight p) (C₀*T*p) (A.coeff i)
  witH : ∀ i, Weighted (weight p) (C₀*T*p) (H.coeff i)
  agree : ∀ {w}, Center M a b c w →
    Agrees p J (input w) A (Products.P M (X 0)^(d*T-2*J) * H)
  unit : Agrees p J (input z) A 1

variable {K : Type} [Field K] {p M a b c L T J C₀ D U : ℕ} [Fact p.Prime] [CharP K p]
    {z : Fin 4 → ℤ} {f g : Jet K}

theorem normalize (hM : 0 < M) (s : Decoder.Slack T J D U C₀ L)
    (h : MixedPair.Paired p M a b c D U f g) (hz : Center M a b c z)
    (hne : wEval (point p z) f ≠ 0) :
    ∃ A H : Mixed 0 K, Normal p M a b c L T J C₀ (D+382) z A H := by
  let F := frame K p M L
  have hn : constantCoeff (shift p (codeCenter p (input z)) (embed p (g ^ T))) ≠ 0 := by
    rw [constant_embed, map_pow]
    change wEval (point p z) g ^ T ≠ 0
    rw [← eval_pair h hz]
    exact pow_ne_zero _ hne
  obtain ⟨r,hr,hr'⟩ := inverse_code _ hn (J*p)
  have hrO : F.c.ord.bound 0 (C r) := weighted_C _ _
  have hrW : F.c.wit.bound (J*p) (C r) :=
    Filtration.coefficients_C (weightFiltration K (weight p)) hr
  let _ : Fact F.c.p.Prime := (inferInstance : Fact p.Prime)
  let _ : CharP K F.c.p := (inferInstance : CharP K p)
  obtain ⟨A,H,h₁,h₂,ho,_,ho',hw,_,hw'⟩ := F.mixed_approximate hM h s
  let B := Products.P M (X 0) ^ ((D+382)*T-2*J) * H
  have he : C (embed p (amplify T J f g)) - A ∈ (ideal K p 0)^(2*J+1) := h₁
  have he' : C (embed p (g^T)) - B ∈ (ideal K p 0)^(2*J+1) := h₂
  refine ⟨C r * A,C r * H,?_,?_,?_,?_,?_,?_⟩
  · have hx := F.c.ord.times hrO ho
    rw [Nat.zero_add] at hx
    exact hx
  · have hx := F.c.ord.times hrO ho'
    rw [Nat.zero_add] at hx
    exact hx
  · exact F.c.wit.mono (F.c.wit.times hrW hw) (s.witt p)
  · exact F.c.wit.mono (F.c.wit.times hrW hw') (s.witt p)
  · intro w hW
    apply (probe_agrees _).mp
    rw [mul_left_comm _ (C r) H, map_mul, map_mul, probe_replace _ he]
    have hh : FixedWide.probe K p J (input w) B = FixedWide.probe K p J (input w) (C (embed p (g^T))) :=
      probe_replace _ he'
    rw [hh,probe_match _ (embed_amplify h hW T J)]
  · apply (probe_agrees _).mp
    rw [map_mul,probe_replace _ he,probe_match _ (embed_amplify h hz T J),← map_mul,← map_mul,map_one]
    exact probe_unit _ hr'

end Singmaster.MixedDecoder
