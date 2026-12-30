module

public import Pascal.Graph.Measures

/-!
# Assembly at one pair of roots

Each second-row component is replaced by a bounded polynomial over the
eight independent slots. The same replacement works in every target algebra
where the cross-product difference is small.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n j k e : ℕ} {K : Type*} [CommRing K] [Fact p.Prime] [CharP K p]

def LocalIdentity (G U A B : W p (Jet K)) (H : Poly K) (L : Jet K) : Prop :=
  ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R),
    Small (W.map ψ B * W.map ψ U - W.map ψ G * W.map ψ A) →
    ψ (B.lo^(7164*p)*atRows C G U H) = ψ (G.lo^(382*p)*L)

variable {G U A B : W p (Jet K)} {H : Poly K}

theorem component_replacement [Nontrivial K] (hm : 0 < m) (hn : 0 < n)
    (hb : Bounds p m n H) (hd : DirectionalContact p H)
    (hcost : ∀ i, LocalBounds m n i G U A B) (he : e ∈ weightSet p H) :
    ∃ L : Jet K, (∀ i, Bdd i (20000*width p m n i) L) ∧
      LocalIdentity G U A B (component p e H) L := by
  rcases le_or_gt e (3582*p) with hlo | hhi
  · obtain ⟨L, hL⟩ := low_quotients hm hn hb hd he
    refine ⟨lowLift C G U A B e L,
      fun i => low_bound hm hn (hcost i) hlo (fun d h => (hL d h).2), ?_⟩
    intro R _ _ ψ hs
    rw [map_mul, map_mul, map_pow, map_pow, map_atRows, map_lowLift]
    exact low_identity (ψ.comp C) _ _ _ _ hs H hlo L (fun d h => (hL d h).1)
  · obtain ⟨q, hq, hq'⟩ := high_quotient hm hn hb hhi
    refine ⟨highLift C G U A B q, fun i => high_bound (hcost i) hq', ?_⟩
    intro R _ _ ψ hs
    rw [map_mul, map_mul, map_pow, map_pow, map_atRows, map_highLift]
    exact high_identity (ψ.comp C) _ _ _ _ hs H q hq

theorem local_replacement [Nontrivial K] (hm : 0 < m) (hn : 0 < n)
    (hb : Bounds p m n H) (hd : DirectionalContact p H)
    (hcost : ∀ i, LocalBounds m n i G U A B) :
    ∃ L : Jet K, (∀ i, Bdd i (20000*width p m n i) L) ∧ LocalIdentity G U A B H L := by
  classical
  have hex (e : ℕ) : ∃ L : Jet K, e ∈ weightSet p H →
      (∀ i, Bdd i (20000*width p m n i) L) ∧ LocalIdentity G U A B (component p e H) L := by
    by_cases he : e ∈ weightSet p H
    · obtain ⟨L,hL⟩ := component_replacement hm hn hb hd hcost he
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (he h).elim⟩
  let L := fun e => (hex e).choose
  refine ⟨∑ e ∈ weightSet p H, L e, ?_, ?_⟩
  · intro i
    exact Bdd.sum (fun e he => ((hex e).choose_spec he).1 i)
  · intro R _ _ ψ hs
    conv_lhs => rw [← components p H, map_sum, Finset.mul_sum, map_sum]
    conv_rhs => rw [Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl (fun e he => ((hex e).choose_spec he).2 ψ hs)

end Singmaster.Graph

