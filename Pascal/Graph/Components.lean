module

public import Pascal.Graph.Relation
public import Pascal.Contact.Invariant

/-!
# Components in the second Witt pair

In the substitution (G, GY) each monomial of the second pair retains its
weight in Y. Taking the coefficient of the d-th base increment subtracts
exactly d. Consequently distinct weight components have disjoint supports,
and divisibility by a power of the first base descends to each component.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Slot MvPolynomial

variable {p e d m n : ℕ} {K : Type*} [CommRing K]

def wt₂ (p : ℕ) : Point ℕ := point 0 1 0 p

def weightSet (p : ℕ) (H : Poly K) : Finset ℕ :=
  H.support.image (cost (wt₂ p))

noncomputable def component (p e : ℕ) (H : Poly K) : Poly K :=
  ∑ k ∈ H.support with cost (wt₂ p) k = e, monomial k (H.coeff k)

theorem components (p : ℕ) (H : Poly K) :
    ∑ e ∈ weightSet p H, component p e H = H := by
  unfold component weightSet
  rw [Finset.sum_fiberwise_of_maps_to (g := cost (wt₂ p))
      (fun k hk => Finset.mem_image_of_mem _ hk), support_sum_monomial_coeff]

theorem component_support {H : Poly K} {k : Exponent} (hk : k ∈ (component p e H).support) :
    k ∈ H.support ∧ cost (wt₂ p) k = e := by
  unfold component at hk
  obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp (support_sum hk)
  obtain rfl : k = i := Finset.mem_singleton.mp (support_monomial_subset hki)
  exact Finset.mem_filter.mp hi

theorem component_bounds {H : Poly K} (h : Bounds p m n H) (e : ℕ) :
    Bounds p m n (component p e H) :=
  fun k hk => h k (component_support hk).1

theorem high_component [Nontrivial K] {H : Poly K} (h : Bounds p m n H) (he : 315*p < e) :
    X y ^ (238*p) ∣ component p e H := by
  apply (X_pow_dvd _ _ _).mpr
  intro k hk
  have hw := (h k (component_support hk).1).2.1
  have hp := Nat.mul_le_mul_left p (show k w ≤ 76 by omega)
  have hweight := (component_support hk).2
  simp only [wt₂, cost, point, zero_mul, one_mul, zero_add] at hweight
  omega

noncomputable def rowSubst (p : ℕ) : Poly K →+* Poly K :=
  eval₂Hom C (point (X x) (X x * X y) (X z) (X x^p*X w + X y^p*X z))

noncomputable def directional (p d : ℕ) : Poly K →+ Poly K :=
  AddMonoidHom.mk' (fun H => rowSubst p (invariantCoeff p (Finsupp.single y d) H))
    (by intro a b; simp [invariantCoeff])

/-- The two rows consist of an independent Witt pair and its product with a second pair. -/
noncomputable def freeG (p : ℕ) : W p (Poly K) := ⟨X x, X z⟩
noncomputable def freeY (p : ℕ) : W p (Poly K) := ⟨X y, X w⟩

theorem rowSubst_eq (p : ℕ) : (rowSubst p : Poly K →+* Poly K) =
    eval₂Hom C (rows (freeG p) (freeG p * freeY p)) := rfl

theorem directional_eval (p d : ℕ) (H : Poly K) :
    directional p d H =
      (expandAt p C (rows (freeG p) (freeG p * freeY p)) H).coeff (Finsupp.single y d) := by
  have hh := map_expand p (C : K →+* Poly K) (rowSubst p) X H (Finsupp.single y d)
  have hφ : (rowSubst (K := K) p).comp C = C := by
    ext a
    rw [RingHom.comp_apply, rowSubst, eval₂Hom_C]
  have hx : rowSubst (K := K) p ∘ X = rows (freeG p) (freeG p * freeY p) := by
    funext i
    rw [Function.comp_apply, rowSubst_eq, eval₂Hom_X']
  rw [hφ, hx] at hh
  exact hh

def DirectionalContact (p : ℕ) (H : Poly K) : Prop :=
  ∀ d < p, X x ^ (238*p) ∣ directional p d H

/-- Exact second-row degree throughout the common-factor substitution. -/
private def Hom (p n : ℕ) (f : Poly K) : Prop :=
  ∀ i ∈ f.support, cost (wt₂ p) i = n

private theorem Hom.plus {F G : Poly K} (hf : Hom p e F) (hg : Hom p e G) :
    Hom p e (F+G) :=
  fun i hi => (Finset.mem_union.mp (support_add hi)).elim (hf i) (hg i)

private theorem Hom.times {F G : Poly K} (hf : Hom p d F) (hg : Hom p e G) :
    Hom p (d+e) (F*G) := by
  intro i hi
  obtain ⟨j, hj, k, hk, rfl⟩ := Finset.mem_add.mp (support_mul F G hi)
  rw [Elimination.cost_add, hf j hj, hg k hk]

private theorem hom_C (p : ℕ) (a : K) : Hom p 0 (C a) := by
  intro i hi
  have he : i = 0 := Finset.mem_singleton.mp (support_monomial_subset (s := 0) (a := a) hi)
  simp [he, cost]

private theorem Hom.power {F : Poly K} (hf : Hom p d F) (i : ℕ) :
    Hom p (d*i) (F^i) := by
  induction i with
  | zero => simpa using hom_C p (1 : K)
  | succ i ih => rw [pow_succ, Nat.mul_succ]; exact ih.times hf

private theorem row_subst_weight (p : ℕ) (s : Slot) :
    Hom p (wt₂ p s) (rowSubst p (X s : Poly K)) := by
  have h (t : Slot) : Hom p (wt₂ p t) (X t : Poly K) := by
    intro i hi
    have he : i = Finsupp.single t 1 :=
      Finset.mem_singleton.mp (support_monomial_subset (s := Finsupp.single t 1) (a := (1 : K)) hi)
    rw [he, Elimination.cost_single, Nat.mul_one]
  rw [rowSubst, eval₂Hom_X']
  cases s with
  | x => exact h x
  | y => simpa [wt₂, point] using (h x).times (h y)
  | z => exact h z
  | w =>
    apply Hom.plus
    · simpa [wt₂, point] using ((h x).power p).times (h w)
    · simpa [wt₂, point] using ((h y).power p).times (h z)

theorem directional_weight [Fact p.Prime] [Nontrivial K] [CharP K p] {H : Poly K} {k : Exponent}
    (hd : d < p) (hk : k ∈ (directional p d (component p e H)).support) :
    cost (wt₂ p) k + d = e := by
  let Q := invariantCoeff p (Finsupp.single y d) (component p e H)
  change k ∈ (rowSubst p Q).support at hk
  rw [← support_sum_monomial_coeff Q, map_sum] at hk
  obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp (support_sum hk)
  obtain ⟨j, hj, hc⟩ := Direct.inv_support hd hi
  have hw := (hc (wt₂ p)).2 (by simp [wt₂, point])
  have hu : Hom p (cost (wt₂ p) i) (rowSubst p (monomial i (Q.coeff i))) := by
    have h := row_subst_weight (K := K) p
    have hm := (hom_C p (Q.coeff i)).times (((h x).power (i x)).times
      (((h y).power (i y)).times (((h z).power (i z)).times ((h w).power (i w)))))
    simp only [rowSubst, eval₂Hom_X', Nat.zero_add] at hm
    rw [rowSubst, monomial_eval]
    exact hm
  rw [hu _ hki, ← (component_support hj).2, ← hw]
  simp [wt₂, point]

theorem DirectionalContact.component [Fact p.Prime] [CharP K p] [Nontrivial K] {H : Poly K} (h : DirectionalContact p H)
    (he : e ∈ weightSet p H) : DirectionalContact p (Graph.component p e H) := by
  intro d hd
  apply (X_pow_dvd _ _ _).mpr
  intro k hk
  apply (X_pow_dvd _ _ _).mp (h d hd) k
  apply mem_support_iff.mpr
  conv_lhs => rw [← components p H, map_sum, coeff_sum]
  rw [Finset.sum_eq_single e]
  · exact mem_support_iff.mp hk
  · intro j _ hj
    apply notMem_support_iff.mp
    intro he'
    exact hj ((directional_weight hd he').symm.trans (directional_weight hd hk))
  · intro hn
    exact (hn he).elim

theorem translate_translate [Fact p.Prime] (a b : Point K) (H : Poly K) :
    translate p b (translate p a H) = translate p (Contact.add p a b) H := by
  change eval₂Hom C _ (translate p a H) = _
  rw [eval_translate, translate, map_add_witt, add_associative (Fact.out : p.Prime)]

end Singmaster.Graph
