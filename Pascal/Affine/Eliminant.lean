module

public import Pascal.Affine.Rect
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.Ring

/-!
# A pure-coordinate eliminant

Equal coefficient arrays in the positive powers of the second variable
give a linear combination depending only on the first. Relative
primality ensures this combination is nonzero.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {a b c d : ℕ}

theorem eliminate [Fintype K] (h : i ≠ j)
    {f g : Poly K} (hf : f ≠ 0) (hcop : IsRelPrime f g)
    (ha : f.degreeOf i ≤ a) (hc : g.degreeOf i ≤ a)
    (hb : f.degreeOf j = b) (hd : g.degreeOf j = d) :
    ∃ u v : Poly K, f*u+g*v ≠ 0 ∧ (f*u+g*v).degreeOf j = 0 ∧
      u.degreeOf j ≤ d ∧ v.degreeOf j ≤ b := by
  classical
  let n := a*(b+d)
  let Src := Table K (n+1) (d+1) × Table K (n+1) b
  let Dst := Table K (a+n+1) (b+d)
  let combine : Src → Poly K := fun t => f * pack i j t.1 + g * pack i j t.2
  let record : Src → Dst :=
    fun t r => (combine t).coeff (bi i j r.1.val (r.2.val+1))
  have hcard : Fintype.card Dst < Fintype.card Src := by
    simp only [Src, Dst, Table, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    apply Nat.pow_lt_pow_right Fintype.one_lt_card
    change (a+n+1)*(b+d)+1 ≤ (n+1)*(d+1)+(n+1)*b
    exact le_of_eq (by unfold n; ring)
  obtain ⟨s, t, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt record hcard
  let u := pack i j s.1 - pack i j t.1
  let v := pack i j s.2 - pack i j t.2
  have hu : u.degreeOf i ≤ n ∧ u.degreeOf j ≤ d := by
    by_cases e : u = 0
    · simp [e]
    simpa only [u, Nat.lt_succ_iff] using sub_pack_bounds h s.1 t.1 e
  have hv : v.degreeOf i ≤ n ∧ v.degreeOf j ≤ b := by
    by_cases e : v = 0
    · simp [e]
    exact ⟨Nat.le_of_lt_succ (sub_pack_bounds h s.2 t.2 e).1, (sub_pack_bounds h s.2 t.2 e).2.le⟩
  have hn : f*u+g*v ≠ 0 := by
    intro hz
    have hdv : f ∣ g*v := by
      rw [eq_neg_of_add_eq_zero_right hz]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hv₀ : v = 0 := by
      by_contra hv₀
      obtain ⟨q, hq⟩ := hcop.dvd_of_dvd_mul_left hdv
      have hq₀ : q ≠ 0 := fun hq₀ => hv₀ (by rw [hq, hq₀, mul_zero])
      have hh : v.degreeOf j < b := (sub_pack_bounds h s.2 t.2 hv₀).2
      rw [hq, degreeOf_mul_eq hf hq₀, hb] at hh
      omega
    rw [hv₀, mul_zero, add_zero] at hz
    have hu₀ := (mul_eq_zero.mp hz).resolve_left hf
    exact hne (Prod.ext (pack_inj h (sub_eq_zero.mp hu₀)) (pack_inj h (sub_eq_zero.mp hv₀)))
  have hx : (f*u+g*v).degreeOf i ≤ a+n :=
    (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add ha hu.1))
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hc hv.1)))
  have hy : (f*u+g*v).degreeOf j ≤ b+d :=
    (degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (Nat.add_le_add hb.le hu.2))
      ((degreeOf_mul_le _ _ _).trans ((Nat.add_le_add hd.le hv.2).trans_eq (Nat.add_comm _ _))))
  refine ⟨u, v, hn, Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_), hu.2, hv.2⟩
  intro e he'
  have hi := degreeOf_le_iff.mp hx e he'
  have hj := degreeOf_le_iff.mp hy e he'
  by_contra! hj₀
  have hrec := congrFun he (⟨e i, by omega⟩, ⟨e j-1, by omega⟩)
  change (combine s).coeff (bi i j (e i) (e j-1+1)) =
    (combine t).coeff (bi i j (e i) (e j-1+1)) at hrec
  rw [Nat.sub_add_cancel hj₀, bi_recover h] at hrec
  apply mem_support_iff.mp he'
  rw [show f*u+g*v = combine s - combine t by unfold combine u v; ring,
    coeff_sub, hrec, sub_self]

end Singmaster.Affine
end
