module

public import Pascal.Graph.Relation

/-!
# Components in the second Witt pair

In the substitution (G,GY) each monomial of the second pair retains its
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

theorem X_pow_dvd [Nontrivial K] (s : Slot) (d : ℕ) (H : Poly K) :
    X s ^ d ∣ H ↔ ∀ k ∈ H.support, d ≤ k s := by
  constructor
  · rintro ⟨q,rfl⟩ k hk
    obtain ⟨i,hi,j,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hk)
    rw [support_X_pow] at hi
    obtain rfl := Finset.mem_singleton.mp hi
    simp
  · intro h
    rw [← support_sum_monomial_coeff H]
    apply Finset.dvd_sum
    intro k hk
    rw [X_pow_eq_monomial, monomial_dvd_monomial]
    exact ⟨Or.inr (Finsupp.single_le_iff.mpr (h k hk)), one_dvd _⟩

theorem high_component [Nontrivial K] {H : Poly K} (h : Bounds p m n H) (he : 3582*p < e) :
    X y ^ (382*p) ∣ component p e H := by
  apply (X_pow_dvd _ _ _).mpr
  intro k hk
  have hw := (h k (component_support hk).1).2.1
  have hp := Nat.mul_le_mul_left p (show k w ≤ 3199 by omega)
  have hweight := (component_support hk).2
  simp only [wt₂, cost, point, zero_mul, one_mul, zero_add] at hweight
  omega

noncomputable def rowSubst (p : ℕ) : Poly K →+* Poly K :=
  eval₂Hom C (point (X x) (X x * X y) (X z) (X x^p*X w + X y^p*X z))

noncomputable def directional (p d : ℕ) : Poly K →+ Poly K :=
  AddMonoidHom.mk' (fun H => rowSubst p (invariantCoeff p (Finsupp.single y d) H))
    (by intro a b; simp [invariantCoeff])

/-- The two rows consist of an independent Witt pair and its product with a second pair. -/
noncomputable def freeG (p : ℕ) : W p (Poly K) := ⟨X x,X z⟩
noncomputable def freeY (p : ℕ) : W p (Poly K) := ⟨X y,X w⟩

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
  rw [hφ,hx] at hh
  exact hh

def DirectionalContact (p : ℕ) (H : Poly K) : Prop :=
  ∀ d < p, X x ^ (382*p) ∣ directional p d H

private def jetWt₂ (p : ℕ) : Increment → ℕ := Sum.elim (wt₂ p) (wt₂ p)

private noncomputable def rowJet (p : ℕ) : Point (Jet K) :=
  Contact.add p
    (point (delta x) (delta x * delta y) (delta z) (delta x^p*delta w + delta y^p*delta z))
    xi

private theorem zero_carry_pure {a b : Jet K}
    (ha : Pure (jetWt₂ p) 0 a) (hb : Pure (jetWt₂ p) 0 b) :
    Pure (jetWt₂ p) 0 (carry p a b) := by
  unfold carry
  apply Pure.neg
  apply Pure.sum
  intro i _
  have h := ((ha.power i).times (hb.power (p-i))).times
    (Pure.const (jetWt₂ p) ((p.choose i / p : ℕ) : K))
  simpa only [Nat.zero_mul, Nat.add_zero, map_natCast] using h

private theorem rowJet_pure (p : ℕ) (s : Slot) :
    Pure (jetWt₂ p) (wt₂ p s) (rowJet p s : Jet K) := by
  have h (i : Slot) : Pure (jetWt₂ p) (wt₂ p i) (delta i : Jet K) :=
    Pure.var_bound _ (Sum.inl i)
  have h' (i : Slot) : Pure (jetWt₂ p) (wt₂ p i) (xi i : Jet K) :=
    Pure.var_bound _ (Sum.inr i)
  have hxy : Pure (jetWt₂ p) 1 (delta x * delta y : Jet K) := (h x).times (h y)
  have hxw := ((h x).power p).times (h w)
  have hyz := ((h y).power p).times (h z)
  simp only [wt₂, point, Nat.zero_mul, Nat.one_mul, Nat.zero_add, Nat.add_zero] at hxw hyz
  cases s with
  | x => exact (h x).plus (h' x)
  | y => exact hxy.plus (h' y)
  | z => exact ((h z).plus (h' z)).plus (zero_carry_pure (h x) (h' x))
  | w => exact ((hxw.plus hyz).plus (h' w)).plus (Pure.carry_bound hxy (h' y) p)

private theorem rowJet_component (p e : ℕ) (H : Poly K) :
    Pure (jetWt₂ p) e (eval₂Hom C (rowJet p) (component p e H)) := by
  rw [component, map_sum]
  apply Pure.sum
  intro k hk
  have he := (Finset.mem_filter.mp hk).2
  rw [← he, monomial_eval]
  have h := (Pure.const (jetWt₂ p) (H.coeff k)).times
    (((rowJet_pure p x).power (k x)).times (((rowJet_pure p y).power (k y)).times
      (((rowJet_pure p z).power (k z)).times ((rowJet_pure p w).power (k w)))))
  rw [Nat.zero_add] at h
  exact h

private theorem rowJet_split (p : ℕ) (H : Poly K) :
    splitJet (eval₂Hom C (rowJet p) H) =
      expandAt p C (rows (freeG p) (freeG p * freeY p)) H := by
  have h : (splitJet (R := K)).comp (eval₂Hom C (rowJet p)) =
      expandAt p C (rows (freeG p) (freeG p * freeY p)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, splitJet, expandAt, eval₂Hom_C]
    · intro s
      cases s <;> simp only [RingHom.comp_apply, splitJet, rowJet, expandAt, eval₂Hom_X',
        Contact.add, point, Function.comp_apply, map_add, map_mul, map_pow,
        map_carry, delta, xi, Sum.elim_inl, Sum.elim_inr, rows, freeG, freeY, W.mul_lo, W.mul_hi]
  exact DFunLike.congr_fun h H

private theorem join_weight₂ (p d : ℕ) (i : Exponent) :
    indexWeight (jetWt₂ p) (joinIndex i (Finsupp.single y d)) = cost (wt₂ p) i + d := by
  rw [indexWeight, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp only [joinIndex, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr, jetWt₂, Sum.elim_inl,
    Sum.elim_inr, slot_univ]
  simp [cost, wt₂, point]

theorem directional_weight {H : Poly K} {k : Exponent}
    (hk : k ∈ (directional p d (component p e H)).support) :
    cost (wt₂ p) k + d = e := by
  have he := mem_support_iff.mp hk
  rw [directional_eval, ← rowJet_split, split_coeff] at he
  rw [← join_weight₂]
  exact rowJet_component p e H _ (mem_support_iff.mpr he)

theorem DirectionalContact.component [Nontrivial K] {H : Poly K} (h : DirectionalContact p H)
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
    exact hj ((directional_weight he').symm.trans (directional_weight hk))
  · intro hn
    exact (hn he).elim

theorem expand_translate [Fact p.Prime] {R : Type*} [CommRing R] (φ : K →+* R)
    (a : Point K) (u : Point R) (H : Poly K) :
    expandAt p φ u (translate p a H) = expandAt p φ (Contact.add p (φ ∘ a) u) H := by
  rw [expandAt, eval_translate, expandAt, map_add_witt,
    add_associative (Fact.out : p.Prime)]
  rfl

theorem translate_translate [Fact p.Prime] (a b : Point K) (H : Poly K) :
    translate p b (translate p a H) = translate p (Contact.add p a b) H := by
  change eval₂Hom C _ (translate p a H) = _
  rw [eval_translate, translate, map_add_witt, add_associative (Fact.out : p.Prime)]

theorem contact_direction [Fact p.Prime] {a : Point (ZMod p)} {f : Poly (ZMod p)}
    (hf : ContactAt p a f) {j : Exponent} (hj : cost (slotWeight p) j ≤ 8*p) :
    DirectionalContact p (translate p a (invariantCoeff p j f)) := by
  intro d hd
  rw [directional_eval, expand_translate]
  have hi : cost (slotWeight p) (Finsupp.single y d) ≤ p := by
    simpa [cost, slotWeight, point] using hd.le
  have hu : Contact.mul p (X x) (X z) (point 1 (X y) 0 (X w)) =
      rows (freeG p) (freeG p * freeY p) (R := Poly (ZMod p)) := by
    funext i
    cases i <;> simp [Contact.mul, rows, point, freeG, freeY, W.mul_hi]
  have h := ContactAt.specialized hf (C : ZMod p →+* Poly (ZMod p)) (X x) (X z)
    (point 1 (X y) 0 (X w)) _ _ hi hj
  rw [hu] at h
  exact h

end Singmaster.Graph

