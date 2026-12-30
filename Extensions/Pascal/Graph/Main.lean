module

public import Pascal.Graph.Roots
public import Pascal.Products.Hermite

/-!
# The four-coordinate graph replacement

A univariate partition of unity in each row combines the simultaneous
root identities. The final degree bound is uniform in the two lengths.
-/

@[expose] public section

namespace Singmaster.Graph

open Singmaster.Contact Singmaster.Products Slot MvPolynomial

variable {p m n a d : ℕ} {K : Type*}

theorem bdd_eval [CommRing K] {i : Increment} {v : Jet K} (hv : Bdd i d v)
    (f : Polynomial K) (hf : f.natDegree ≤ a) :
    Bdd i (a*d) (Polynomial.eval₂RingHom C v f) := by
  rw [Polynomial.as_sum_support_C_mul_X_pow f, map_sum]
  apply Bdd.sum
  intro k hk
  have hle := (Polynomial.le_natDegree_of_mem_supp k hk).trans hf
  rw [map_mul, map_pow]
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]
  exact ((Bdd.const i _).times (hv.power k)).mono
    (by rw [Nat.zero_add]; exact Nat.mul_le_mul_right _ hle)

variable [Field K] [CharP K p]

theorem hermite_data {r : ℕ} (hr : 0 < r) (hrp : r ≤ p) (ha : 0 < a)
    (v : Jet K) (hv : ∀ i, Bdd i (width p m n i) v) :
    ∃ h : ℕ → Jet K,
      (∀ j ∈ Finset.range r, ∀ i, Bdd i (a*width p m n i) (h j)) ∧
      ∑ j ∈ Finset.range r, h j * Q r j v ^a = 1 := by
  obtain ⟨f,hf,hs⟩ := exists_Q_pow_sum_charP K hr ha hrp
  refine ⟨fun j => Polynomial.eval₂RingHom C v (f j),
    fun j hj i => bdd_eval (hv i) _ (hf j hj).le, ?_⟩
  have he := map_Q_pow_sum hs (Polynomial.eval₂RingHom C v)
  simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using he

theorem hermite_first (hm : 0 < m) (hmp : m ≤ p) (n : ℕ) :
    ∃ c : ℕ → Jet K, (∀ j ∈ Finset.range m, ∀ i, Bdd i (382*width p m n i) (c j)) ∧
      ∑ j ∈ Finset.range m, c j * co₁ p m j ^382 = 1 := by
  apply hermite_data hm hmp (show 0 < 382 by decide) ((X (.inl x) : Jet K)^p)
  intro i
  have hx : Bdd i (dx i) (X (.inl x) : Jet K) := (bound_xW p i).1
  exact (hx.power p).mono ((Nat.mul_le_mul_left p (dx_le hm n i)).trans
    (Nat.le_add_right _ _))

theorem hermite_second (hn : 0 < n) (hnp : n ≤ p) (m : ℕ) :
    ∃ c : ℕ → Jet K, (∀ k ∈ Finset.range n, ∀ i, Bdd i (7164*width p m n i) (c k)) ∧
      ∑ k ∈ Finset.range n, c k * co₂ p n k ^7164 = 1 := by
  apply hermite_data hn hnp (show 0 < 7164 by decide) ((X (.inl y) : Jet K)^p)
  intro i
  have hy : Bdd i (dy i) (X (.inl y) : Jet K) := (bound_yW p i).1
  exact (hy.power p).mono ((Nat.mul_le_mul_left p (dy_le m hn i)).trans
    (Nat.le_add_right _ _))

omit [CharP K p] in
theorem partition_two {c b r s : ℕ → Jet K}
    (h₁ : ∑ j ∈ Finset.range m, c j * r j = 1)
    (h₂ : ∑ k ∈ Finset.range n, b k * s k = 1) (z : Jet K) :
    z = ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n,
      c j * b k * (r j * s k * z) := by
  calc
    _ = ((∑ j ∈ Finset.range m, c j * r j) * (∑ k ∈ Finset.range n, b k * s k))*z := by
      rw [h₁, h₂, one_mul, one_mul]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_mul_mul_comm (c j) (r j), mul_assoc (c j * b k)]

variable [Fact p.Prime]

/-- The weighted support bound and directional contact at each root pair
give one common replacement valid at all graph jets. -/
theorem exists_replacement {F : Poly K} (hm : 0 < m) (hn : 0 < n)
    (hmp : m ≤ p) (hnp : n ≤ p) (hb : Bounds p m n F) (hd : Marked p m n F) :
    Replacement p m n F := by
  classical
  obtain ⟨c,hc,h₁⟩ := hermite_first (K := K) hm hmp n
  obtain ⟨b,hb',h₂⟩ := hermite_second (K := K) hn hnp m
  have hex (j k : ℕ) : ∃ L : Jet K, j ∈ Finset.range m → k ∈ Finset.range n →
      (∀ i, Bdd i (20000*width p m n i) L) ∧ RootIdentity p m n j k F L := by
    by_cases hj : j ∈ Finset.range m
    · by_cases hk : k ∈ Finset.range n
      · obtain ⟨L,hL⟩ := root_replacement hb hd (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)
        exact ⟨L,fun _ _ => hL⟩
      · exact ⟨0,fun _ h => (hk h).elim⟩
    · exact ⟨0,fun h => (hj h).elim⟩
  let L := fun j k => (hex j k).choose
  refine ⟨∑ j ∈ Finset.range m, ∑ k ∈ Finset.range n, c j * b k * L j k, ?_, ?_⟩
  · intro i
    apply Bdd.sum
    intro j hj
    apply Bdd.sum
    intro k hk
    exact (((hc j hj i).times (hb' k hk i)).times
      (((hex j k).choose_spec hj hk).1 i)).mono (by omega)
  · intro R _ _ ψ hg
    conv_lhs => rw [partition_two h₁ h₂ (v₁ p ^7164 * rename Sum.inl F)]
    simp only [Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro k hk
    have he := ((hex j k).choose_spec hj hk).2 ψ hg
    rw [map_mul (f := ψ) (c j * b k), he, ← map_mul, mul_left_comm]

/-- The replacement applies to every derivative and translation for which
the corresponding translated marks were included in the contact theorem. -/
theorem derivative_replacement {f : Poly (ZMod p)} (hm : 0 < m) (hn : 0 < n)
    (hmp : m ≤ p) (hnp : n ≤ p) (hb : Bounds p m n f)
    (a : Point (ZMod p)) {r : Exponent} (hr : cost (slotWeight p) r ≤ 8*p)
    (hc : ∀ j < m, ∀ k < n, ContactAt p (Contact.add p a (mark p j k)) f) :
    Replacement p m n (translate p a (invariantCoeff p r f)) := by
  apply exists_replacement hm hn hmp hnp ((hb.invariant r).translated a)
  intro j hj k hk
  rw [translate_translate]
  exact contact_direction (hc j hj k hk) hr

end Singmaster.Graph

