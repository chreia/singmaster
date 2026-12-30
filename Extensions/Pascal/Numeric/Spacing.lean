module

public import Pascal.Numeric.Selector

/-!
# Translating the logarithmic exclusions into separation inequalities
-/

@[expose] public section
noncomputable section

namespace Singmaster.Numeric.Selector

open Real

variable {T C i : ℕ} {P z : ℝ} {u : Fin 6 → ℕ}

theorem apart_one {x d : ℝ} (hx : 0 ≤ x) (hd : 0 < d)
    (h : 0 < x → log d ≤ |log x|) : x ≤ 1/d ∨ d ≤ x := by
  rcases hx.eq_or_lt with h₀ | hx'
  · exact Or.inl (h₀.symm.le.trans (by positivity))
  rcases le_or_gt d x with he | he
  · exact Or.inr he
  have h₁ := log_lt_log hx' he
  have h₂ := h hx'
  left
  apply (log_le_log_iff hx' (by positivity)).mp
  rw [one_div,log_inv]
  rcases le_total 0 (log x) with ha | ha
  · rw [abs_of_nonneg ha] at h₂
    linarith
  rw [abs_of_nonpos ha] at h₂
  linarith

theorem apart_two {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (h : log d ≤ |log x - log y|) : x*d ≤ y ∨ y*d ≤ x := by
  rw [← log_div hx.ne' hy.ne'] at h
  rcases apart_one (div_pos hx hy).le hd (fun _ => h) with he | he
  · left
    rw [div_le_div_iff₀ hy hd,one_mul] at he
    exact he
  · right
    rw [mul_comm]
    exact (le_div_iff₀ hy).mp he

structure Chosen (T C i : ℕ) (P z : ℝ) (u : Fin 6 → ℕ) : Prop where
  avoids : Avoids z i C u
  hp : 1 < P
  hp' : log P = i*z
  hd : log (D T P) ≤ z/2

theorem Chosen.dpos (w : Chosen T C i P z u) : 0 < D T P :=
  Real.rpow_pos_of_pos (zero_lt_one.trans w.hp) _

theorem Chosen.sizes (w : Chosen T C i P z u) (v : Fin 6) (j : ℕ)
    (hj : 1 ≤ j) (hj' : j ≤ J C) :
    (u v:ℝ)/P^j ≤ 1/D T P ∨ D T P ≤ (u v:ℝ)/P^j := by
  have hp := zero_lt_one.trans w.hp
  apply apart_one (by positivity) w.dpos
  intro hx
  have hu : (u v:ℝ) ≠ 0 := by
    intro he
    rw [he,zero_div] at hx
    exact lt_irrefl _ hx
  rw [log_div hu (by positivity), log_pow, w.hp']
  exact w.hd.trans (w.avoids.size _ _ hj hj')

theorem Chosen.gaps (w : Chosen T C i P z u) (v r : Fin 6) :
    |(u v:ℝ)-u r|/P ≤ 1/D T P ∨ D T P ≤ |(u v:ℝ)-u r|/P := by
  have hp := zero_lt_one.trans w.hp
  apply apart_one (by positivity) w.dpos
  intro hx
  have hu : |(u v:ℝ)-u r| ≠ 0 := by
    intro he
    rw [he,zero_div] at hx
    exact lt_irrefl _ hx
  rw [log_div hu hp.ne',w.hp']
  exact w.hd.trans (w.avoids.gap v r)

theorem Chosen.ratios (w : Chosen T C i P z u) (hu : ∀ v, 0 < u v) (v r : Fin 6)
    (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ J C) :
    ((u v:ℝ)/P^j) * D T P ≤ (u r:ℝ)/P ∨ ((u r:ℝ)/P) * D T P ≤ (u v:ℝ)/P^j := by
  have hp := zero_lt_one.trans w.hp
  have hv := hu v
  have hr := hu r
  apply apart_two (by positivity) (by positivity) w.dpos
  rw [log_div (by positivity) (by positivity), log_div (by positivity) hp.ne', log_pow, w.hp']
  apply w.hd.trans
  convert w.avoids.ratio v r j hj hj' using 2
  ring

theorem chosen_exp {X : ℕ} (ht : T = 1000000*C) (hc : 1 ≤ C) (hx : 1 < X)
    (hz : log (X:ℝ) = 450000*C*z)
    (hi : i ∈ Finset.Icc (4500*C) (9000*C)) (hw : Avoids z i C u) :
    Chosen T C i (exp (i*z)) z u ∧
    log (X:ℝ) ≤ 100*log (exp (i*z)) ∧ 50*log (exp (i*z)) ≤ log (X:ℝ) := by
  have hc₀ : 0 < (C:ℝ) := by exact_mod_cast hc
  have ht₀ : 0 < (T:ℝ) := by rw [ht]; positivity
  have ht' : (T:ℝ) = 1000000*C := by rw [ht]; push_cast; rfl
  have hx₀ : 1 < (X:ℝ) := by exact_mod_cast hx
  have hz₀ : 0 < z := by
    have h := log_pos hx₀
    rw [hz] at h
    exact pos_of_mul_pos_right h (by positivity)
  have ha : 4500*(C:ℝ) ≤ (i:ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
  have hb : (i:ℝ) ≤ 9000*C := by exact_mod_cast (Finset.mem_Icc.mp hi).2
  have hi₀ : 0 < (i:ℝ) := by linarith
  rw [log_exp]
  have h₁ := mul_le_mul_of_nonneg_right ha hz₀.le
  have h₂ := mul_le_mul_of_nonneg_right hb hz₀.le
  refine ⟨⟨hw, one_lt_exp_iff.mpr (by positivity), log_exp _,?_⟩, by linarith, by linarith⟩
  rw [D, log_rpow (exp_pos _), log_exp, div_mul_eq_mul_div, div_le_iff₀ ht₀,ht']
  linarith [mul_pos hc₀ hz₀]

end Singmaster.Numeric.Selector
