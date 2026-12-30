module

public import Pascal.Affine.Rect
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.Ring

/-!
# Eliminating one coordinate over a finite field

To eliminate the second variable it suffices to set its positive coefficients to
zero in a combination fU + gV. The strict second-degree bounds exclude the
syzygy (g, -f) and its multiples.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial

variable {K : Type*} [Field K] {i j : Fin 2} {a b c d : ℕ}

private theorem count_tables (ha : a ≤ a*d+b*c) (hc : c ≤ a*d+b*c)
    (hb : 0 < b) (hd : 0 < d) :
    (a*d+b*c+1) * (b+d-1) <
    (a*d+b*c-a+1)*d + (a*d+b*c-c+1)*b := by
  have aux (n : ℕ) (h₁ : a ≤ n) (h₂ : c ≤ n) :
      (n-a+1)*d + (n-c+1)*b + (a*d+b*c) = (n+1)*(b+d) := by
    calc
      _ = ((n-a)+a+1)*d + ((n-c)+c+1)*b := by ring
      _ = _ := by rw [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂]; ring
  have he := aux _ ha hc
  rw [show b+d = b+d-1+1 by omega, Nat.mul_succ] at he
  omega

theorem eliminant [Fintype K] (h : i ≠ j)
    {f g : Poly K} (hf : f ≠ 0) (hg : g ≠ 0) (hcop : IsRelPrime f g)
    (ha : f.degreeOf i = a) (hb : f.degreeOf j = b)
    (hc : g.degreeOf i = c) (hd : g.degreeOf j = d)
    (hb' : 0 < b) (hd' : 0 < d) :
    ∃ u v : Poly K, f*u+g*v ≠ 0 ∧ (f*u+g*v).degreeOf i ≤ a*d+b*c ∧
      (f*u+g*v).degreeOf j = 0 := by
  classical
  let n := a*d+b*c
  have ha' : a ≤ n :=
    (Nat.le_mul_of_pos_right a hd').trans (Nat.le_add_right _ _)
  have hc' : c ≤ n :=
    (Nat.le_mul_of_pos_left c hb').trans (Nat.le_add_left _ _)
  let Src := Table K (n-a+1) d × Table K (n-c+1) b
  let Dst := Table K (n+1) (b+d-1)
  let combine : Src → Poly K := fun t => f * pack i j t.1 + g * pack i j t.2
  let record : Src → Dst :=
    fun t r => (combine t).coeff (bi i j r.1.val (r.2.val+1))
  have hcard : Fintype.card Dst < Fintype.card Src := by
    simp only [Src, Dst, Table, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← pow_add]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (count_tables ha' hc' hb' hd')
  obtain ⟨s,t,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt record hcard
  let u := pack i j s.1 - pack i j t.1
  let v := pack i j s.2 - pack i j t.2
  have hu (h₀ : u ≠ 0) : u.degreeOf i < n-a+1 ∧ u.degreeOf j < d :=
    sub_pack_bounds h s.1 t.1 h₀
  have hv (h₀ : v ≠ 0) : v.degreeOf i < n-c+1 ∧ v.degreeOf j < b :=
    sub_pack_bounds h s.2 t.2 h₀
  have hn : f*u+g*v ≠ 0 := by
    intro hz
    have hdv : g ∣ f*u := by
      rw [eq_neg_of_add_eq_zero_left hz]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    have hu₀ : u = 0 := by
      by_contra hu₀
      obtain ⟨q,hq⟩ := hcop.symm.dvd_of_dvd_mul_left hdv
      have hq₀ : q ≠ 0 := fun hq₀ => hu₀ (by rw [hq,hq₀,mul_zero])
      have hh := (hu hu₀).2
      rw [hq, degreeOf_mul_eq hg hq₀, hd] at hh
      omega
    rw [hu₀, mul_zero, zero_add] at hz
    have hv₀ := (mul_eq_zero.mp hz).resolve_left hg
    exact hne (Prod.ext (pack_inj h (sub_eq_zero.mp hu₀)) (pack_inj h (sub_eq_zero.mp hv₀)))
  have hfu : (f*u).degreeOf i ≤ n ∧ (f*u).degreeOf j ≤ b+d-1 := by
    by_cases h₀ : u = 0
    · simp [h₀]
    have hh := hu h₀
    rw [degreeOf_mul_eq hf h₀, degreeOf_mul_eq hf h₀, ha, hb]
    omega
  have hgv : (g*v).degreeOf i ≤ n ∧ (g*v).degreeOf j ≤ b+d-1 := by
    by_cases h₀ : v = 0
    · simp [h₀]
    have hh := hv h₀
    rw [degreeOf_mul_eq hg h₀, degreeOf_mul_eq hg h₀, hc, hd]
    omega
  have hx : (f*u+g*v).degreeOf i ≤ n :=
    (degreeOf_add_le _ _ _).trans (max_le hfu.1 hgv.1)
  have hy : (f*u+g*v).degreeOf j ≤ b+d-1 :=
    (degreeOf_add_le _ _ _).trans (max_le hfu.2 hgv.2)
  refine ⟨u, v, hn, hx, Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr ?_)⟩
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

