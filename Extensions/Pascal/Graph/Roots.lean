module

public import Pascal.Graph.Assembly

/-!
# Replacement at any pair of distinct-root grids

After restoring the two omitted factors, a local replacement gives the
desired denominator multiplied by explicit powers of the two cofactors.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n j k : ℕ} {K : Type*} [CommRing K]

noncomputable def co₁ (p m j : ℕ) : Jet K := Q m j ((X (.inl x))^p)
noncomputable def co₂ (p n k : ℕ) : Jet K := Q n k ((X (.inl y))^p)

section Cost

variable [Nontrivial K]

theorem bound_xW (p : ℕ) (i : Increment) : PairBound i (dx i) (pos i) (xW (K := K) p) := by
  rcases i with s | s <;> cases s <;> simp [PairBound, xW, Bdd, degreeOf_X, dx, pos]

theorem bound_yW (p : ℕ) (i : Increment) : PairBound i (dy i) (pos i) (yW (K := K) p) := by
  rcases i with s | s <;> cases s <;> simp [PairBound, yW, Bdd, degreeOf_X, dy, pos]

theorem bound_uW (p : ℕ) (i : Increment) : PairBound i (dv i) (pos i) (uW (K := K) p) := by
  rcases i with s | s <;> cases s <;> simp [PairBound, uW, Bdd, degreeOf_X, dv, pos]

theorem bound_vW (p : ℕ) (i : Increment) : PairBound i (dv i) (pos i) (vW (K := K) p) := by
  rcases i with s | s <;> cases s <;> simp [PairBound, vW, Bdd, degreeOf_X, dv, pos]

end Cost

variable [Fact p.Prime] [CharP K p]

noncomputable def firstGap (p j : ℕ) [Fact p.Prime] [CharP K p] : W p (Jet K) :=
  xW p - (j : W p (Jet K))

noncomputable def secondGap (p k : ℕ) [Fact p.Prime] [CharP K p] : W p (Jet K) :=
  yW p - (k : W p (Jet K))

noncomputable def firstFactor (p m j : ℕ) [Fact p.Prime] [CharP K p] : W p (Jet K) :=
  vW p * Q m j (xW p)

noncomputable def secondFactor (p n k : ℕ) [Fact p.Prime] [CharP K p] : W p (Jet K) :=
  uW p * Q n k (yW p)

theorem root_bounds [Nontrivial K] (j k : ℕ) (i : Increment) :
    LocalBounds m n i (firstGap (K := K) p j) (secondGap p k)
      (firstFactor p m j) (secondFactor p n k) := by
  refine ⟨(bound_xW p i).minus_nat j, (bound_yW p i).minus_nat k, ?_, ?_⟩
  · exact ((bound_vW p i).times ((bound_xW p i).Q_bound m j)).mono (by unfold size; omega)
  · exact ((bound_uW p i).times ((bound_yW p i).Q_bound n k)).mono (by unfold size; omega)

theorem firstGap_base (hj : j < m) :
    (co₁ p m j : Jet K)^382 * (firstGap p j).lo^(382*p) = q₁ p m ^382 := by
  have hg : (firstGap (K := K) p j).lo = X (.inl x) - (j : Jet K) := by
    rw [show (firstGap (K := K) p j).lo =
      (xW p).lo - (j : W p (Jet K)).lo from map_sub W.base (xW p) (j : W p (Jet K)), W.nat_lo]
    rfl
  have hjp : (j : Jet K) ^ p = j := map_natCast (frobenius (Jet K) p) j
  rw [hg, Nat.mul_comm 382 p, pow_mul, sub_pow_char, hjp, ← mul_pow, q₁, P_split hj, co₁,
    mul_comm]

theorem secondFactor_base (n k : ℕ) :
    (secondFactor (K := K) p n k).lo^(7164*p) = co₂ p n k ^7164 * v₁ p ^7164 := by
  have hc : (Q n k (yW (K := K) p)).lo = Q n k (X (.inl y)) :=
    map_Q W.base n k (yW p)
  have hp : (Q n k (X (.inl y) : Jet K)) ^ p = co₂ p n k :=
    map_Q (frobenius (Jet K) p) n k _
  rw [secondFactor, W.mul_lo, hc, Nat.mul_comm 7164 p, pow_mul, mul_pow, hp, mul_comm, mul_pow]
  rfl

theorem OnGraph.at_roots {R : Type*} [CommRing R] [CharP R p]
    {ψ : Jet K →+* R} (h : OnGraph p m n ψ) (hj : j < m) (hk : k < n) :
    Small (W.map ψ (secondFactor p n k) * W.map ψ (secondGap p k) -
      W.map ψ (firstGap p j) * W.map ψ (firstFactor p m j)) := by
  simp only [secondFactor, firstFactor, firstGap, secondGap,
    map_mul, map_Q, map_sub, map_natCast]
  exact split_graph hj hk _ _ _ _ h

noncomputable def mark (p j k : ℕ) [Fact p.Prime] [CharP K p] : Point K :=
  rows (j : W p K) (k : W p K)

def Marked (p m n : ℕ) [Fact p.Prime] [CharP K p] (F : Poly K) : Prop :=
  ∀ j < m, ∀ k < n, DirectionalContact p (translate p (mark p j k) F)

def RootIdentity (p m n j k : ℕ) [Fact p.Prime] [CharP K p] (F : Poly K) (L : Jet K) : Prop :=
  ∀ {R : Type} [CommRing R] [CharP R p] (ψ : Jet K →+* R), OnGraph p m n ψ →
    ψ (co₁ p m j ^382 * co₂ p n k ^7164 * (v₁ p ^7164 * rename Sum.inl F)) =
      ψ (q₁ p m ^382 * L)

theorem root_replacement [Nontrivial K] {F : Poly K}
    (hb : Bounds p m n F) (hd : Marked p m n F) (hj : j < m) (hk : k < n) :
    ∃ L : Jet K, (∀ i, Bdd i (20000*width p m n i) L) ∧ RootIdentity p m n j k F L := by
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  obtain ⟨L,hL,hi⟩ := local_replacement hm hn (hb.translated (mark p j k))
    (hd j hj k hk) (root_bounds j k)
  refine ⟨L,hL,?_⟩
  intro R _ _ ψ hg
  have he := hi ψ (OnGraph.at_roots hg hj hk)
  rw [firstGap, secondGap, mark, translated_rows, atRows_eq_rename, secondFactor_base] at he
  have he' := congrArg (fun t => ψ (co₁ p m j ^382) * t) he
  change ψ _ * ψ _ = ψ _ * ψ _ at he'
  rw [← map_mul, ← map_mul, ← mul_assoc (co₁ p m j ^382) _ L, ← firstGap,
    firstGap_base hj] at he'
  rw [← he']
  simp only [mul_assoc]

end Singmaster.Graph

