module

public import Mathlib.Data.Sym.Card
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Monomial interpolation for diagonal tensors

Multiplication and formal differentiation on homogeneous monomials give
a two-term identity in every characteristic. Adjacent homogeneous levels
have controlled cardinality ratios after a single rounding.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Monomial

universe u v

variable {Q : Type u} {K : Type v} {l : ℕ}

theorem level_nonempty (Q : Type u) [Nonempty Q] (l : ℕ) : Nonempty (Sym Q l) :=
  ⟨Sym.replicate l (Classical.arbitrary Q)⟩

section Identity

variable [DecidableEq Q] [CommRing K]

/-- Multiplication by a symbol, from level l to level l+1. -/
def insert (K : Type v) [CommRing K] (i : Q) (p : Sym Q (l+1)) (u : Sym Q l) : K :=
  if p = i ::ₛ u then 1 else 0

/-- Differentiation, with the multiplicity interpreted in the coefficient ring. -/
def remove (K : Type v) [CommRing K] (j : Q) (v : Sym Q l) (p : Sym Q (l+1)) : K :=
  if p = j ::ₛ v then ((p : Multiset Q).count j : K) else 0

theorem commutator [Fintype Q] (i j : Q) (u v : Sym Q (l+1)) :
    (∑ p : Sym Q (l+2), remove K j v p * insert K i p u) +
      (∑ m : Sym Q l, (-insert K i v m) * remove K j m u) =
    if i = j ∧ u = v then 1 else 0 := by
  have hfirst : (∑ p : Sym Q (l+2), remove K j v p * insert K i p u) =
      remove K j v (i ::ₛ u) := by simp [insert]
  rw [hfirst]
  by_cases hmem : j ∈ u
  · obtain ⟨m,rfl⟩ : ∃ m : Sym Q l, u = j ::ₛ m :=
      ⟨u.erase j hmem, (Sym.cons_erase hmem).symm⟩
    have hsecond : (∑ m' : Sym Q l, (-insert K i v m') * remove K j m' (j ::ₛ m)) =
        -insert K i v m * (((j ::ₛ m : Sym Q (l+1)) : Multiset Q).count j : K) := by
      simp [remove]
    rw [hsecond]
    have he : i ::ₛ j ::ₛ m = j ::ₛ v ↔ v = i ::ₛ m := by
      rw [Sym.cons_swap, Sym.cons_inj_right,eq_comm]
    rw [remove, insert]
    simp only [he, Sym.coe_cons, Multiset.count_cons, Nat.cast_add]
    by_cases hij : i = j
    · subst j
      by_cases hv : v = i ::ₛ m
      · subst v
        simp
      · simp [hv,Ne.symm hv]
    · simp [hij,Ne.symm hij]
  · have hz : (u : Multiset Q).count j = 0 :=
      Multiset.count_eq_zero_of_notMem hmem
    have hsecond (m : Sym Q l) : remove K j m u = 0 := by simp [remove,hz]
    simp only [hsecond,mul_zero,Finset.sum_const_zero,add_zero]
    rw [remove,Sym.coe_cons,Multiset.count_cons,hz]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij,Ne.symm hij]

end Identity

section Dimensions

variable (Q : Type u) [Fintype Q] [DecidableEq Q] [Nonempty Q]

theorem adjacent (n : ℕ) :
    (Fintype.card Q + n) * Fintype.card (Sym Q n) =
      Fintype.card (Sym Q (n+1)) * (n+1) := by
  have hq : 0 < Fintype.card Q := Fintype.card_pos
  rw [Sym.card_sym_eq_choose, Sym.card_sym_eq_choose]
  have h := Nat.add_one_mul_choose_eq (Fintype.card Q + n - 1) n
  rw [Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card Q + n)] at h
  rwa [show Fintype.card Q + (n+1) - 1 = Fintype.card Q + n by omega]

theorem adjacent_real (n : ℕ) :
    ((Fintype.card Q : ℝ) + n) * Fintype.card (Sym Q n) =
      (Fintype.card (Sym Q (n+1)) : ℝ) * (n+1) := by
  exact_mod_cast adjacent Q n

theorem level_pos (n : ℕ) : 0 < (Fintype.card (Sym Q n) : ℝ) := by
  have : Nonempty (Sym Q n) := level_nonempty Q n
  exact Nat.cast_pos.mpr Fintype.card_pos

omit [DecidableEq Q] in
theorem level_choice {e : ℝ} (hq : e ≤ Real.log (Fintype.card Q)) :
    ∃ n : ℕ, (↑(n+1 : ℕ) : ℝ) ≤ (Fintype.card Q : ℝ) * Real.exp (-e) ∧
      (Fintype.card Q : ℝ) ≤ Real.exp e * (↑(n+1 : ℕ) + 1) := by
  have hq₀ : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let x := (Fintype.card Q : ℝ) * Real.exp (-e)
  have hx : 1 ≤ x := by
    have h := Real.one_le_exp_iff.mpr (sub_nonneg.mpr hq)
    rwa [sub_eq_add_neg, Real.exp_add, Real.exp_log hq₀] at h
  have hn := (Nat.one_le_floor_iff x).mpr hx
  refine ⟨⌊x⌋₊-1, ?_⟩
  rw [Nat.sub_add_cancel hn]
  refine ⟨Nat.floor_le (zero_le_one.trans hx), ?_⟩
  calc
    (Fintype.card Q : ℝ) = Real.exp e * x := by
      unfold x
      rw [mul_left_comm, ← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one x).le (Real.exp_pos _).le

theorem level_bounds {e : ℝ} (he : 0 ≤ e) (hq : e ≤ Real.log (Fintype.card Q)) :
    ∃ n : ℕ,
      Real.log (Fintype.card (Sym Q (n+2))) ≤
        Real.log (Fintype.card (Sym Q (n+1))) + e + Real.log 2 ∧
      Real.log (Fintype.card (Sym Q n)) ≤
        Real.log (Fintype.card (Sym Q (n+1))) - e := by
  obtain ⟨n,h₀,h₁⟩ := level_choice Q hq
  have hq₀ : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr := level_pos Q (n+1)
  have hm := level_pos Q n
  have hp := level_pos Q (n+2)
  refine ⟨n, ?_, ?_⟩
  · rw [Real.log_le_iff_le_exp hp, Real.exp_add, Real.exp_add, Real.exp_log hr,
      Real.exp_log (by exact_mod_cast (by decide : 0 < (2:ℕ)) : (0:ℝ) < 2)]
    have hn : 0 ≤ (↑(n+1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hne : (↑(n+1 : ℕ) : ℝ) ≤ Real.exp e * (↑(n+1 : ℕ) + 1) :=
      (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_left (add_nonneg hn zero_le_one) (Real.one_le_exp_iff.mpr he))
    apply le_of_mul_le_mul_right _ (add_pos_of_nonneg_of_pos hn zero_lt_one)
    rw [← adjacent_real Q (n+1)]
    calc
      _ ≤ (Real.exp e * (↑(n+1 : ℕ) + 1) + Real.exp e * (↑(n+1 : ℕ) + 1)) *
          Fintype.card (Sym Q (n+1)) := mul_le_mul_of_nonneg_right (add_le_add h₁ hne) hr.le
      _ = _ := by ring
  · rw [Real.log_le_iff_le_exp hm, sub_eq_add_neg, Real.exp_add, Real.exp_log hr]
    apply le_of_mul_le_mul_left _ hq₀
    calc
      _ ≤ ((Fintype.card Q : ℝ) + n) * Fintype.card (Sym Q n) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hm.le
      _ = _ := adjacent_real Q n
      _ ≤ (Fintype.card (Sym Q (n+1)) : ℝ) * ((Fintype.card Q : ℝ) * Real.exp (-e)) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        simpa using h₀
      _ = _ := by ring

end Dimensions

/-- The three level sets and four kernels for interpolation at a nonnegative offset. -/
theorem exists_kernels (Q : Type u) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (K : Type v) [CommRing K] {c d : ℝ} (hd : 0 < d) (hc : 0 ≤ c)
    (hcd : c ≤ d * Real.log (Fintype.card Q)) :
    ∃ (R P M : Type u) (_fr : Fintype R) (_fp : Fintype P) (_fm : Fintype M)
      (_nr : Nonempty R) (_np : Nonempty P) (_nm : Nonempty M) (_dr : DecidableEq R)
      (A : Q → P → R → K) (B : Q → R → P → K) (C : Q → R → M → K) (D : Q → M → R → K),
      (∀ (i j : Q) (x y : R), (∑ p, B j y p * A i p x) + (∑ m, C i y m * D j m x) =
         if i = j ∧ x = y then 1 else 0) ∧
      Real.log (Fintype.card P) ≤ Real.log (Fintype.card R) + c/d + Real.log 2 ∧
      Real.log (Fintype.card M) ≤ Real.log (Fintype.card R) - c/d := by
  have he : c/d ≤ Real.log (Fintype.card Q) := (div_le_iff₀ hd).mpr (by rwa [mul_comm])
  obtain ⟨n,hp,hm⟩ := level_bounds Q (div_nonneg hc hd.le) he
  exact ⟨Sym Q (n+1), Sym Q (n+2), Sym Q n, inferInstance, inferInstance, inferInstance,
    level_nonempty Q _, level_nonempty Q _, level_nonempty Q _, inferInstance,
    insert K, remove K, (fun i y m => -insert K i y m), remove K,
    fun i j x y => commutator i j x y, hp, hm⟩

/-- Both signs of the offset, with the logarithmic bounds in distance units. -/
theorem exists_kernels_signed (Q : Type u) [Fintype Q] [Nonempty Q] [DecidableEq Q]
    (K : Type v) [CommRing K] {c d : ℝ} (hd : 0 < d)
    (hcd : |c| ≤ d * Real.log (Fintype.card Q)) :
    ∃ (R P M : Type u) (_fr : Fintype R) (_fp : Fintype P) (_fm : Fintype M)
      (_nr : Nonempty R) (_np : Nonempty P) (_nm : Nonempty M) (_dr : DecidableEq R)
      (A : Q → P → R → K) (B : Q → R → P → K) (C : Q → R → M → K) (D : Q → M → R → K),
      (∀ (i j : Q) (x y : R), (∑ p, B j y p * A i p x) + (∑ m, C i y m * D j m x) =
         if i = j ∧ x = y then 1 else 0) ∧
      d * (Real.log (Fintype.card P) - Real.log (Fintype.card R)) ≤ c + d * Real.log 2 ∧
      d * (Real.log (Fintype.card M) - Real.log (Fintype.card R)) ≤ -c + d * Real.log 2 := by
  obtain ⟨R,P,M,fr,fp,fm,nr,np,nm,dr,A,B,C,D,h,hp,hm⟩ :=
    exists_kernels Q K hd (abs_nonneg _) hcd
  have hl := mul_nonneg hd.le (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have hp' := mul_le_mul_of_nonneg_left hp hd.le
  have hm' := mul_le_mul_of_nonneg_left hm hd.le
  have he : d * (|c| / d) = |c| := mul_div_cancel₀ _ hd.ne'
  by_cases hc : 0 ≤ c
  · rw [abs_of_nonneg hc] at hp' hm' he
    exact ⟨R,P,M,fr,fp,fm,nr,np,nm,dr,A,B,C,D,h,by linarith,by linarith⟩
  · rw [abs_of_neg (lt_of_not_ge hc)] at hp' hm' he
    refine ⟨R,M,P,fr,fm,fp,nr,nm,np,dr,D,C,B,A,?_,by linarith,by linarith⟩
    intro i j x y
    rw [add_comm, h]
    by_cases heq : i = j <;> simp [heq, Ne.symm]

end Singmaster.Monomial

