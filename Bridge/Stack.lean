module

public import Bridge.Rational

/-!
# Choosing at most a square number of helpers

For a word of length m, maximize the exponential of the stack value
divided by the square of m plus the size of the stack.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V I : Type} [Fintype V] [DecidableEq V] {X : V → Type}
    [∀ v, Fintype (X v)] {s : Stage V} {W : ℝ} {m : ℕ}

private theorem square_bound {m k t : ℝ} (hk : 1 ≤ k) (ht : 0 < t) (hm : 1 ≤ m)
    (h : t ≤ k * ((m+1)^2 * (t / (m+k)^2))) : k ≤ m^2 := by
  by_contra! hkm
  have hp : 0 < m+k := by linarith
  rw [← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (m+k)^2)] at h
  have h' : (m+k)^2 ≤ k*(m+1)^2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith
  have h1 : 1 < k := (by nlinarith : 1 ≤ m^2).trans_lt hkm
  nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hkm)]

private theorem gap_bound {a b m k r : ℝ} (hw : 0 < W) (hm : 0 < m)
    (hk : 0 ≤ k) (hr : 0 ≤ r) (hr' : r ≤ k+1)
    (h : Real.exp (b/W) / (m+r)^2 ≤ Real.exp (a/W) / (m+k)^2) :
    b ≤ a + 2*W/m := by
  have hlog := Real.log_le_log (by positivity : 0 < Real.exp (b/W) / (m+r)^2) h
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow] at hlog
  have h₁ : Real.log (m+r) - Real.log (m+k) ≤ 1/m := by
    rw [← Real.log_div (by positivity) (by positivity)]
    apply (Real.log_le_sub_one_of_pos (by positivity : 0 < (m+r)/(m+k))).trans
    apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ (by positivity : 0 < m+k)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hr' hm.le]
  have h₂ : b/W ≤ a/W + 2/m := by
    push_cast at hlog
    simp only [div_eq_mul_inv] at hlog h₁ ⊢
    linarith
  rw [div_le_iff₀ hw] at h₂
  rw [add_mul, div_mul_cancel₀ _ hw.ne', div_mul_eq_mul_div] at h₂
  exact h₂

variable [DecidableEq I]

def stacked (u : V) (A : I → Arr X ℤ) (J : Finset I) : Arr (fun v => X v × J) ℤ :=
  stack u fun i : J => A i

omit [DecidableEq I] in
theorem stacked_singleton (s : Stage V) (u : V) (A : I → Arr X ℤ) (i : I) :
    s.cost (stacked u A {i}) = s.cost (A i) := by
  have h : (fun j : ({i} : Finset I) => A (j : I)) = (fun _ => A i) := by
    funext j
    rw [mem_singleton.mp j.property]
  unfold stacked
  rw [h]
  exact s.cost_one_stack _ _

theorem select_helpers (u : V) (A : I → Arr X ℤ) (P : Finset I) (hp : P.Nonempty)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) (hm : 0 < m) :
    ∃ J : Finset I, J ⊆ P ∧ J.Nonempty ∧ J.card ≤ m^2 ∧
    ∀ i ∈ P, s.cost (stacked u A (insert i J)) ≤ s.cost (stacked u A J) + 2*W/m := by
  classical
  let F (J : Finset I) := Real.exp (s.cost (stacked u A J) / W) / (m+J.card : ℝ)^2
  let Q := P.powerset.filter (fun J => J.Nonempty)
  have hq (J : Finset I) : J ∈ Q ↔ J ⊆ P ∧ J.Nonempty := by
    simp [Q]
  obtain ⟨J,hJ,hmax⟩ := exists_max_image Q F ⟨P,(hq P).mpr ⟨Subset.rfl, hp⟩⟩
  obtain ⟨hsub, hne⟩ := (hq J).mp hJ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : (1:ℝ) ≤ J.card := by exact_mod_cast hne.card_pos
  refine ⟨J, hsub, hne, ?_, fun i hi => ?_⟩
  · have : Nonempty J := hne.to_subtype
    have hs := exp_stack u (fun i : J => A i) hg hw
    have hmax' (i : J) : Real.exp (s.cost (A i) / W) ≤ (m+1 : ℝ)^2 * F J := by
      have hh := hmax {i.val} ((hq _).mpr
        ⟨singleton_subset_iff.mpr (hsub i.property), singleton_nonempty _⟩)
      change Real.exp (s.cost (stacked u A {i.val}) / W) / (m+({i.val} : Finset I).card : ℝ)^2
        ≤ F J at hh
      rw [stacked_singleton,card_singleton,Nat.cast_one,div_le_iff₀ (by positivity)] at hh
      exact hh.trans_eq (mul_comm _ _)
    have he := hs.trans (sum_le_card_nsmul univ _ _ (fun i _ => hmax' i))
    rw [card_univ,Fintype.card_coe,nsmul_eq_mul] at he
    have hc := square_bound hk (Real.exp_pos _) hm' he
    exact_mod_cast hc
  · have hh := hmax (insert i J) ((hq _).mpr
      ⟨insert_subset hi hsub,insert_nonempty _ _⟩)
    exact gap_bound hw (by positivity : 0 < (m:ℝ)) (Nat.cast_nonneg J.card)
      (Nat.cast_nonneg (insert i J).card) (by exact_mod_cast card_insert_le i J) hh

end Singmaster.Arithmetic.Stage
