module

public import Wide.FixedWide.Budget
public import Wide.FixedWide.Inverse
public import Wide.FixedWide.Tests

/-!
# Normalization of a pair at a chosen coded center
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Contact Graph Pair Decoder Majority Polarization.Witt MvPolynomial
open Products (weights4 scale4)

variable {K : Type} [Field K] {p a M k L D U c T J x t : ℕ} [Fact p.Prime] [CharP K p]
    {f g : Jet K}

theorem divisor_weight (K : Type) [CommRing K] (p a M N L : ℕ) :
    (codedChart K p a M N L).ord.bound (scale4 M N L) (codedChart K p a M N L).q ∧
    (codedChart K p a M N L).wit.bound 0 (codedChart K p a M N L).q := by
  let Z := codedChart K p a M N L
  have h := codedBase K p a M N L 0
  have he : M * weights4 M N L 0 = scale4 M N L := (Nat.mul_assoc _ _ _).symm
  exact ⟨he ▸ Z.ord.falling h.ou M, by simpa using Z.wit.falling h.wu M⟩

theorem normalized (F : Family x t M k a) (u : Fin x × Fin 1)
    (hM : 0 < M) (hk : 0 < k) (hL : 2*U ≤ L)
    (s : FixedWide.Slack k D U c T J)
    (h : Second.Paired p M k D U f g)
    (hne : wEval (unpack (codeCenter p (K := K) (F.input u))) f ≠ 0) :
    ∃ A B H : Mixed a K, Normalized p M k L T J c (D+382) (F.input u) A B H := by
  let Z := codedChart K p a M (k*a) L
  have hp : Paired p M k D U f g := ⟨h.1.1,h.2⟩
  have hn : constantCoeff (shift p (codeCenter p (F.input u)) (substitute p a (g ^ T))) ≠ 0 := by
    rw [constant_substitution, map_pow, ← wEval_pair hp (centered_unpack F u)]
    exact pow_ne_zero _ hne
  obtain ⟨r,hr,hr'⟩ := inverse_code _ hn (J*p)
  have hrO : Z.ord.bound 0 (C r) := weighted_C _ _
  have hrW : Z.wit.bound (J*p) (C r) :=
    Filtration.coefficients_C (weightFiltration K (weight p)) hr
  obtain ⟨A,he,hO,hW⟩ := (low_expand h hM hk hL a T J).truncate (2*J)
  obtain ⟨H,he',hO',hW'⟩ := (high_expand hp hM hk hL a T).truncate (2*J)
  simp only [Nat.zero_sub,pow_zero,one_mul] at he
  let B := Z.q ^ ((D+382)*T - 2*J) * H
  have hq := divisor_weight K p a M (k*a) L
  have hbO : Z.ord.bound (((D+382)*T - 2*J)*scale4 M (k*a) L +
      highRow T D U * scale4 M (k*a) L) B :=
    Z.ord.times (Z.ord.power hq.1 _) hO'
  have hbW : Z.wit.bound ((T*(totalWidth k D U*p)+4*p) + 2*J*p) B := by
    have hm := Z.wit.times (Z.wit.power hq.2 ((D+382)*T-2*J)) hW'
    rw [Nat.mul_zero,Nat.zero_add] at hm
    exact hm
  refine ⟨C r * A,C r * B,C r * H,mul_left_comm _ _ _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Z.ord.mono (Z.ord.times hrO hO) (s.degreeA _)
  · exact Z.ord.mono (Z.ord.times hrO hbO) (s.degreeB _)
  · exact Z.ord.mono (Z.ord.times hrO hO') (s.degreeH _)
  · exact Z.wit.mono (Z.wit.times hrW hW) (s.witt p)
  · exact Z.wit.mono (Z.wit.times hrW hbW) (s.witt p)
  · exact Z.wit.mono (Z.wit.times hrW hW') (s.witt p)
  · intro x' t' E i
    apply (probe_agrees _).mp
    rw [map_mul,map_mul,probe_replace _ he]
    have hh : probe K p J (E.input i) B = probe K p J (E.input i) (C (substitute p a (g^T))) :=
      probe_replace _ he'
    rw [hh,probe_match _ (substitute_amplify hp (centered_unpack E i) T J)]
  · apply (probe_agrees _).mp
    rw [map_mul,probe_replace _ he,probe_match _ (substitute_amplify hp (centered_unpack F u) T J),
      ← map_mul,← map_mul,map_one]
    exact probe_unit _ hr'

end Singmaster.FixedWide
