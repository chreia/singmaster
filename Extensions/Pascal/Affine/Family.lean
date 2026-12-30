module

public import Pascal.Affine.Representative
public import Mathlib.Algebra.Field.ZMod

/-!
# Rectangular representatives for families

An elementary avoidance argument chooses one linear combination excluding all
irreducible factors of a fixed nonzero member. The same argument gives a single
candidate with simultaneous nonvanishing at any prescribed set of targets.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {ι : Type*} {a b : ℕ}

theorem irreducible_degree {f : Poly K} (hf : Irreducible f) :
    1 ≤ f.degreeOf 0 + f.degreeOf 1 := by
  by_contra! hz
  have he : f.totalDegree = 0 := by
    rw [totalDegree_eq_zero_iff]
    intro m hm i
    have hi : i = 0 ∨ i = 1 := by omega
    have h := monomial_le_degreeOf i hm
    rcases hi with rfl | rfl <;> omega
  have hc := totalDegree_eq_zero_iff_eq_C.mp he
  have hn := hf.ne_zero
  rw [hc] at hn
  apply hf.not_isUnit
  rw [hc]
  exact (isUnit_iff_ne_zero.mpr (C_ne_zero.mp hn)).map C

theorem factor_set {f : Poly K} (hf : f ≠ 0) :
    ∃ S : Finset (Poly K),
      S.card ≤ f.degreeOf 0 + f.degreeOf 1 ∧
      (∀ q ∈ S, Irreducible q ∧ q ∣ f) ∧
      (∀ g : Poly K, (∀ q ∈ S, ¬q ∣ g) → IsRelPrime f g) := by
  classical
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu => exact ⟨∅, by simp, by simp, fun _ _ => hu.isRelPrime_left⟩
  | mul f q hn hq ih =>
    obtain ⟨S,hs,hf',hr⟩ := ih hn
    refine ⟨insert q S, ?_, ?_, ?_⟩
    · rw [degreeOf_mul_eq hq.ne_zero hn, degreeOf_mul_eq hq.ne_zero hn]
      have hd := irreducible_degree hq
      exact (Finset.card_insert_le _ _).trans (by omega)
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact ⟨hq,dvd_mul_right _ _⟩
      · exact ⟨(hf' p hp).1,dvd_mul_of_dvd_right (hf' p hp).2 _⟩
    · intro g hg
      exact (hq.isRelPrime_iff_not_dvd.mpr (hg _ (Finset.mem_insert_self _ _))).mul_left
        (hr g fun p hp => hg p (Finset.mem_insert_of_mem hp))

theorem avoid_scalar [Fintype K] (J : ι → Ideal (Poly K)) (S : Finset ι)
    (hc : S.card < Fintype.card K) (f g : Poly K)
    (hs : ∀ q ∈ S, f ∉ J q ∨ g ∉ J q) :
    ∃ c : K, ∀ q ∈ S, f+C c*g ∉ J q := by
  classical
  by_contra! bad
  choose t ht1 ht2 using bad
  have hinj : Function.Injective (fun x => (⟨t x, ht1 x⟩ : S)) := by
    intro x y he
    have heq : t x = t y := congrArg Subtype.val he
    by_contra hn
    have hm := ht2 y
    rw [← heq] at hm
    have hmem := (J (t x)).sub_mem (ht2 x) hm
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at hmem
    have hgi : g ∈ J (t x) := by
      have hh := (J (t x)).mul_mem_left (C (x-y)⁻¹) hmem
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hn),map_one,one_mul] at hh
    have hfi := (J (t x)).sub_mem (ht2 x) ((J (t x)).mul_mem_left (C x) hgi)
    rw [add_sub_cancel_right] at hfi
    exact (hs _ (ht1 x)).elim (fun h => h hfi) (fun h => h hgi)
  have hh := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe] at hh
  exact hc.not_ge hh


theorem avoid_ideals [Fintype K] (I : Ideal (Poly K))
    (J : ι → Ideal (Poly K)) (S : Finset ι)
    (hc : S.card < Fintype.card K)
    (hlocal : ∀ t ∈ S, ∃ f ∈ rect K 0 1 a b, f ∈ I ∧ f ∉ J t) :
    ∃ f ∈ rect K 0 1 a b, f ∈ I ∧ ∀ t ∈ S, f ∉ J t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp [rect], I.zero_mem, by simp⟩
  | @insert t S ht ih =>
    obtain ⟨f,hf,hfi,hfj⟩ := ih
      ((Finset.card_le_card (Finset.subset_insert _ _)).trans_lt hc)
      (fun q hq => hlocal q (Finset.mem_insert_of_mem hq))
    obtain ⟨g,hg,hgi,hgj⟩ := hlocal t (Finset.mem_insert_self _ _)
    obtain ⟨c,hc'⟩ := avoid_scalar J _ hc f g (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Or.inr hgj
      · exact Or.inl (hfj q hq))
    refine ⟨f+C c*g, ?_, I.add_mem hfi (I.mul_mem_left _ hgi), hc'⟩
    exact ⟨(degreeOf_add_le _ _ _).trans (max_le hf.1 ((degreeOf_C_mul_le _ _ _).trans hg.1)),
      (degreeOf_add_le _ _ _).trans (max_le hf.2 ((degreeOf_C_mul_le _ _ _).trans hg.2))⟩

theorem family_representative [Fintype K] (F : ι → Poly K)
    (h₀ : ∃ i, F i ≠ 0)
    (hcop : ∀ q : Poly K, (∀ i, q ∣ F i) → IsUnit q)
    (hdeg : ∀ i, (F i).degreeOf 0 ≤ a ∧ (F i).degreeOf 1 ≤ b)
    (hcard : 2*a*b + 2*a + 2*b < Fintype.card K) (p : Poly K) :
    ∃ q : Poly K, q.degreeOf 0 ≤ 2*a ∧ q.degreeOf 1 ≤ 2*b ∧
      p-q ∈ Ideal.span (Set.range F) := by
  classical
  obtain ⟨i, hi⟩ := h₀
  let I := Ideal.span (Set.range F)
  have hf (l : ι) : F l ∈ I := Ideal.subset_span (Set.mem_range_self l)
  obtain ⟨S,hs,hfac,hrel⟩ := factor_set hi
  have hc : S.card < Fintype.card K := by
    have ht := hdeg i
    omega
  let J (q : Poly K) := Ideal.span ({q} : Set (Poly K))
  have hex (q : Poly K) (hq : q ∈ S) :
      ∃ f ∈ rect K 0 1 a b, f ∈ I ∧ f ∉ J q := by
    have he : ∃ l, ¬ q ∣ F l := by
      by_contra! h
      exact (hfac q hq).1.not_isUnit (hcop q h)
    obtain ⟨l,hl⟩ := he
    exact ⟨F l, hdeg l, hf l, fun h => hl (Ideal.mem_span_singleton.mp h)⟩
  obtain ⟨g,hg,hgi,hgj⟩ := avoid_ideals I J S hc hex
  have hr := hrel g fun q hq h => hgj q hq (Ideal.mem_span_singleton.mpr h)
  by_cases hg₀ : g = 0
  · have hu := hr.isUnit_of_dvd (by rw [hg₀]; exact dvd_zero _)
    obtain ⟨t,ht⟩ := hu.exists_left_inv
    have hi₁ := I.mul_mem_left t (hf i)
    rw [ht] at hi₁
    have hi₂ := I.mul_mem_left p hi₁
    rw [mul_one] at hi₂
    exact ⟨0, by simp, by simp, by rw [sub_zero]; exact hi₂⟩
  have hc' : a*b+b*a+a+b+a+b < Fintype.card K := by
    rw [show a*b+b*a+a+b+a+b = 2*a*b+2*a+2*b by ring]
    exact hcard
  rw [two_mul,two_mul]
  exact representative_of_mem (by decide) hi hg₀ hr (hf i) hgi
    (hdeg i).1 (hdeg i).2 hg.1 hg.2 hc' p


theorem family_representative_mod {p : ℕ} [Fact p.Prime] (F : ι → Poly (ZMod p))
    (h₀ : ∃ i, F i ≠ 0)
    (hcop : ∀ q : Poly (ZMod p), (∀ i, q ∣ F i) → IsUnit q)
    (hdeg : ∀ i, (F i).degreeOf 0 ≤ a ∧ (F i).degreeOf 1 ≤ b)
    (hcard : 2*a*b + 2*a + 2*b < p) (P : Poly (ZMod p)) :
    ∃ q : Poly (ZMod p), q.degreeOf 0 ≤ 2*a ∧ q.degreeOf 1 ≤ 2*b ∧
      P-q ∈ Ideal.span (Set.range F) :=
  family_representative (K := ZMod p) (a := a) (b := b) F h₀ hcop hdeg (by rwa [ZMod.card]) P

end Singmaster.Affine

