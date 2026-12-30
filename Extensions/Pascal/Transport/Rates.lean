module

public import Pascal.Transport.FixedHelper

/-!
# Rank fractions for a full step on the fixed alphabet
-/

@[expose] public section

noncomputable section

namespace Singmaster.Transport

open Module

variable {D J ν m M d e q j r W a E Z C u v b B k : ℕ}

def expandRate (C u : ℕ) : ℚ := ((10*C+528 : ℕ) : ℚ)/u
def repairRate (C v : ℕ) : ℚ := ((6*C+96 : ℕ) : ℚ)/v

structure Spacing (u J m M : ℕ) : Prop where
  pos : 0 < u
  growing : m ≤ M
  first : u*J ≤ m
  second : u*J*M ≤ m^2
  ratio : u*m ≤ M

structure Room (v j W q a : ℕ) : Prop where
  pos : 0 < v
  first : v*j ≤ W
  second : v*j*(a+6*Word.repairRadius q a) ≤ W^2

theorem rate_of_mul {n : ℕ} (hu : 0 < u) (he : u*E ≤ C*(n*k)) :
    (E : ℚ) ≤ ((C : ℚ)/u) * n * k := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  rw [mul_comm, mul_assoc (C : ℚ)]
  exact_mod_cast he

theorem expand_rate (hs : Spacing u J m M) (he : u*E ≤ C*(J*ν*k)) :
    (expandError J ν m M k E : ℚ) ≤
      expandRate C u * Fintype.card (ExpansionIndex J ν m M) * k :=
  rate_of_mul hs.pos (expansion_fraction hs.first hs.second hs.ratio he)

theorem repair_rate (hr : Room v j W q a) (hz : v*Z ≤ C*(j*r*k)) :
    (repairError j r W q a k Z : ℚ) ≤
      repairRate C v * Fintype.card (Alphabet j r W) * k :=
  rate_of_mul hr.pos (repair_fraction hr.first hr.second hz)

private theorem paired_repetition {x y z t f g : ℕ} {c r : ℚ} (hd : y*x = D)
    (hf : (f : ℚ) ≤ c*y*t) (hg : (g : ℚ) ≤ r*z*t) :
    ((x * (z*f + 22*(y*g)) : ℕ) : ℚ) ≤ (c+22*r) * ((z*D : ℕ) : ℚ) * t := by
  rw [← hd]
  push_cast
  calc
    _ ≤ (x:ℚ) * (z*(c*y*t) + 22*(y*(r*z*t))) := by gcongr
    _ = _ := by ring

theorem paired_rate (hd : order J ν m M ∣ D)
    (hs : Spacing u J m M) (hr : Room v j W q a)
    (he : u*E ≤ C*(J*ν*k)) (hz : v*Z ≤ C*(j*r*k)) :
    ((Fintype.card (Extra D J ν m M) * pairedExpandError J ν m M j r W q a k E Z : ℕ) : ℚ)
      ≤ (expandRate C u + 22*repairRate C v) * Fintype.card (Alphabet j r W × Fin D) * k := by
  rw [Fintype.card_prod, Fintype.card_fin D]
  have hh := card_enlarged hd
  rw [Fintype.card_prod] at hh
  exact paired_repetition hh (expand_rate hs he) (repair_rate hr hz)

variable {K : Type*} [Field K] {U V : Type*}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K U]
  {F : Mask → U →ₗ[K] V} {L : Line J ν d} {T : Line j r e}

theorem estimate_step (hp : 0 < D) (hd : order J ν m M ∣ D) (hs : Spacing u J m M)
    (hc : LineCost F L M (lineHeight J ν M) E)
    (he : u*E ≤ C*(J*ν*finrank K U)) (hb : 2+J+M ≤ 2^b) :
    Estimate F (canonical D m) (canonical D M) (fixedStep L hp hd)
      (expansionBits J ν b) (expandRate C u) :=
  fixedStep_estimate hp hd (Estimate.of_cost (expansion_cost hc hs.growing)
    (expansion_bits hb ν) (expand_rate hs he))

theorem estimate_helper (hp : 0 < D) (hd : order J ν m M ∣ D)
    (hs : Spacing u J m M) (hr : Room v j W q a)
    (hc : Assistance F q a L T (lineHeight J ν (q^2)) E
      (lineHeight j r (Word.repairRadius q a)) Z)
    (he : u*E ≤ C*(J*ν*finrank K U)) (hz : v*Z ≤ C*(j*r*finrank K U))
    (hb : 2+J+q^2 ≤ 2^b) (hB : 2+j+Word.repairRadius q a ≤ 2^B) (c : Mask)
    {A' B' : Fin D → Mask}
    (hA : Replacement q a A' (fun i => c * canonical D m i))
    (hB' : Replacement q a B' (fun i => c * canonical D M i)) :
    Layer.Compatible q (Layer.copies (Alphabet j r W) (fixedStep L hp hd))
      (fixedHelper L T q W hp hd c A' B') ∧
    Estimate F (buffered j r W A') (buffered j r W B')
      (fixedHelper L T q W hp hd c A' B')
      (expansionBits J ν b + 22 * repairBits j r B)
      (expandRate C u + 22*repairRate C v) := by
  have hh := simulate_fixed hc W hp hd hs.growing c hA hB'
  exact ⟨hh.compatible, Estimate.of_cost hh.cost (paired_bits hb hB ν)
    (paired_rate hd hs hr he hz)⟩

end Singmaster.Transport
