module

public import Wide.FixedWide.Chart

/-!
# Contact at a long interval and an arbitrary second interval

The marks in the first slot must have at most h distinct first base
coordinates in h rows. All other slots may vary freely across the grid.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Slot MvPolynomial

variable {p m h k : ℕ} {K R : Type*} [CommRing K] [CommRing R]

theorem chart_dvd (φ : K →+* R) (p : ℕ) (g t : R) (v : Point R) (f : Poly K)
    (hf : ∀ i ∈ f.support, 400*p ≤ i x + i y + 2*p*i w) :
    g^(400*p) ∣ eval₂Hom φ (chartBack p (mul p g t v)) f := by
  rw [← support_sum_monomial_coeff f, map_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [monomial_eval]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (pow_dvd_pow g (hf i hi))
  rw [add_assoc, pow_add, pow_add, pow_mul]
  apply mul_dvd_mul
  · exact pow_dvd_pow_of_dvd (dvd_mul_right g (v x)) _
  apply mul_dvd_mul
  · exact pow_dvd_pow_of_dvd (dvd_mul_right g (v y)) _
  apply dvd_mul_of_dvd_right
  apply pow_dvd_pow_of_dvd
  simp only [chartBack, point, mul]
  rw [determinant]
  exact dvd_mul_right _ _

noncomputable def equations (p : ℕ) (a : Fin h → K) (b : Marks h k → Point K) :
    (Input p h k → K) →+ (Marks h k → Output p → K) :=
  AddMonoidHom.mk'
    (fun c i j => (chart p a i.1 (b i) (encode inputExp c)).coeff (outputExp j))
    (by intro v w; funext i j; simp)

theorem nullvector {I A J : Type*} [Fintype I] [Fintype A] [Fintype J]
    [Fintype K] [Nontrivial K] (he : Fintype.card A * Fintype.card J < Fintype.card I)
    (T : (I → K) →+ (A → J → K)) :
    ∃ c, c ≠ 0 ∧ T c = 0 := by
  classical
  have less : Fintype.card (A → J → K) < Fintype.card (I → K) := by
    simp only [Fintype.card_fun, ← Nat.pow_mul]
    rw [Nat.mul_comm (Fintype.card J)]
    exact (Nat.pow_lt_pow_iff_right Fintype.one_lt_card).mpr he
  obtain ⟨v,w,hvw,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt T less
  exact ⟨v-w, sub_ne_zero.mpr hvw, by rw [map_sub, heq, sub_self]⟩

set_option maxRecDepth 4096 in
theorem exists_primary [IsDomain K] [Fintype K]
    (hp : 0 < p) (hk : 2 ≤ k) (hm : m ≤ h) (hh : 375*h+3200 ≤ 376*m)
    (a : Fin h → K) (b : Marks h k → Point K) (hb : ∀ i, b i x = a i.1) :
    ∃ f : Poly K, f ≠ 0 ∧ Bounds p m k f ∧ ∀ i, Primary p (b i) f := by
  obtain ⟨c,hc,he⟩ := nullvector (slots hp (show 0 < h by omega) (show 0 < k by omega))
    (equations p a b)
  refine ⟨twist p a (encode inputExp c), ?_, twist_bounds hk hm hh a c, ?_⟩
  · intro heq
    rw [← map_zero (twist p a)] at heq
    have hiz := twist_inj p a heq
    exact hc ((encode_inj inputExp_inj) (hiz.trans (map_zero (encode inputExp)).symm))
  intro i R _ φ g t v
  rw [← chart_eval p a i.1 (b i) (hb i) φ (mul p g t v)]
  apply chart_dvd
  intro e hey
  by_contra! hlt
  obtain ⟨hz,hw⟩ := chart_small a i.1 (b i) c e hey
  obtain ⟨j,rfl⟩ := outputExp_surj hlt hz hw
  exact mem_support_iff.mp hey (congrFun (congrFun he i) j)

theorem exists_contact [Fact p.Prime]
    (hk : 2 ≤ k) (hm : m ≤ h) (hh : 375*h+3200 ≤ 376*m)
    (a : Fin h → ZMod p) (b : Marks h k → Point (ZMod p)) (hb : ∀ i, b i x = a i.1) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Bounds p m k f ∧ ∀ i, ContactAt p (b i) f := by
  obtain ⟨f,hf,hf',hf''⟩ :=
    exists_primary (p := p) (Fact.out (p := p.Prime)).pos hk hm hh a b hb
  exact ⟨f,hf,hf',fun i => Primary.contact (hf'' i)⟩

end Singmaster.FixedWide
