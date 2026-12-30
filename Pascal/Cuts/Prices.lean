module

public import Pascal.Cuts.Three
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

/-!
# Explicit size bounds on the three cuts

The estimates use real exponential budgets, with no logarithms of zero.
A nonzero entry then gives positive dimensions and the corresponding
logarithmic inequalities.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Real Fintype

variable {K Λ J L P R S X I Y V : Type*} [Field K]

theorem RankLE.positive {Z : X → Y → K} {r : ℕ} (h : RankLE Z r)
    {x : X} {y : Y} (hz : Z x y ≠ 0) : 0 < r := by
  by_contra! hr
  obtain rfl := Nat.eq_zero_of_le_zero hr
  obtain ⟨B,H,h⟩ := h
  exact hz (by simp [h])

theorem ThreeCuts.positive {Z : Left X L I P → Middle Λ J Y → Right R V S → K}
    {r₁ r₂ r₃ : ℕ} (h : ThreeCuts Z r₁ r₂ r₃) {x m y} (hz : Z x m y ≠ 0) :
    0 < r₁ ∧ 0 < r₂ ∧ 0 < r₃ := by
  exact ⟨h.first_le.positive (x := x) (y := (m,y)) hz,
    h.second_le.positive (x := y) (y := (m,x)) hz,
    h.third_le.positive (x := (x.2,y.2)) (y := (m.1,x.1,m.2,y.1)) hz⟩

variable {σ : Type*} [Fintype σ] {g l q r s t n k : ℕ} {u v a b z : ℝ}

theorem compressed (ht : t < 2*k) (hk : k ≤ n) (hu : 0 ≤ u)
    (hr : (r : ℝ) ≤ q * exp (-u)) (hg : (g : ℝ) ≤ exp a)
    (hz : a - u * (t+1) / 2 ≤ z) :
    ↑(g * (r^k * q^(n-k)) : ℕ) ≤ exp z * (q : ℝ)^n := by
  have hkt : (t:ℝ)+1 ≤ 2*(k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht
  have hku := mul_le_mul_of_nonneg_left hkt hu
  have he : a + k * (-u) ≤ z := by linarith
  simp only [Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ exp a * (((q:ℝ) * exp (-u))^k * (q:ℝ)^(n-k)) := by
      apply mul_le_mul hg _ (by positivity) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr _) (by positivity)
    _ = exp (a + k * (-u)) * (q:ℝ)^n := by
      rw [exp_add, exp_nat_mul, mul_pow]
      rw [show (q:ℝ)^n = (q:ℝ)^k * (q:ℝ)^(n-k) by
        rw [← pow_add, Nat.add_sub_of_le hk]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr he) (by positivity)

theorem pattern_bound (p : Pattern σ t) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : (r:ℝ) ≤ q * exp (-u)) (hs : (s:ℝ) ≤ q * exp (-v))
    (hg : (g:ℝ) ≤ exp a) (hl : (l:ℝ) ≤ exp b)
    (ha : a - u * (t+1) / 2 ≤ z) (hb : b - v * (t+1) / 2 ≤ z) :
    (patternSize q r s g l p : ℝ) ≤ exp z * (q:ℝ)^card σ := by
  unfold patternSize
  split
  next hp => exact compressed hp (count_le _ _) hu hr hg ha
  next hp => exact compressed ((pattern_cases p).resolve_left hp) (count_le _ _) hv hs hl hb

variable [DecidableEq σ]

theorem left_exp (σ : Type*) [Fintype σ] [DecidableEq σ] (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : (r:ℝ) ≤ q * exp (-u)) (hs : (s:ℝ) ≤ q * exp (-v))
    (hg : (g:ℝ) ≤ exp a) (hl : (l:ℝ) ≤ exp b)
    (ha : a - u * (t+1) / 2 ≤ z) (hb : b - v * (t+1) / 2 ≤ z) :
    (leftSize σ t q r s g l : ℝ) ≤ (3:ℝ)^card σ * (exp z * (q:ℝ)^card σ) := by
  rw [leftSize, Nat.cast_sum]
  have h := Finset.sum_le_card_nsmul Finset.univ
    (fun p : Pattern σ t => (patternSize q r s g l p : ℝ)) (exp z * (q:ℝ)^card σ)
    (fun p _ => pattern_bound p hu hv hr hs hg hl ha hb)
  rw [Finset.card_univ, nsmul_eq_mul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast pattern_card σ t

theorem left_log (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : (r:ℝ) ≤ q * exp (-u)) (hs : (s:ℝ) ≤ q * exp (-v))
    (hg : (g:ℝ) ≤ exp a) (hl : (l:ℝ) ≤ exp b)
    (ha : a - u * (t+1) / 2 ≤ z) (hb : b - v * (t+1) / 2 ≤ z)
    (hq : 0 < q) (hdim : 0 < leftSize σ t q r s g l) :
    log (leftSize σ t q r s g l) ≤ card σ * log 3 + (z + card σ * log q) := by
  rw [log_le_iff_le_exp (by positivity), exp_add, exp_add, exp_nat_mul, exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 3), exp_log (by positivity : 0 < (q:ℝ))]
  exact left_exp σ hu hv hr hs hg hl ha hb


/-- The first-cut saving for a threshold t that covers all discrepancy
counts at most β times the number of channels. -/
theorem first_price {B β lam kap c : ℝ} (hB : 0 ≤ B) (hlam : 0 ≤ lam) (hkap : 0 ≤ kap)
    (ht : β * card σ ≤ (t:ℝ) + 1)
    (hc : 2*c ≤ lam*β/2) (hk : 2*c + 200 ≤ kap*β/2)
    (h₃ : log 3 ≤ c*B)
    (hr : (r:ℝ) ≤ q * exp (-(lam*B))) (hs : (s:ℝ) ≤ q * exp (-(kap*B)))
    (hg : (g:ℝ) ≤ exp a) (hl : (l:ℝ) ≤ exp (a + 200 * (card σ * B)))
    (hq : 0 < q) (hdim : 0 < leftSize σ t q r s g l) :
    log (leftSize σ t q r s g l) ≤ card σ * log q + a - c*(card σ * B) := by
  have hn : 0 ≤ (card σ:ℝ) := Nat.cast_nonneg _
  have hua := mul_nonneg hlam hB
  have hva := mul_nonneg hkap hB
  have ha : a - lam*B*((t:ℝ)+1)/2 ≤ a - 2*c*(card σ*B) := by
    linarith only [mul_le_mul_of_nonneg_left ht hua,
      mul_le_mul_of_nonneg_right hc (mul_nonneg hn hB)]
  have hb : a + 200*(card σ*B) - kap*B*((t:ℝ)+1)/2 ≤ a - 2*c*(card σ*B) := by
    linarith only [mul_le_mul_of_nonneg_left ht hva,
      mul_le_mul_of_nonneg_right hk (mul_nonneg hn hB)]
  have hp := left_log hua hva hr hs hg hl ha hb hq hdim
  linarith only [hp,mul_le_mul_of_nonneg_left h₃ hn]

theorem second_price (n : ℕ) (hg : (g:ℝ) ≤ exp a) (hq : 0 < q)
    (hdim : 0 < g * q^n) :
    log (↑(g * q^n) : ℝ) ≤ n * log q + a := by
  rw [log_le_iff_le_exp (by positivity), exp_add, exp_nat_mul, exp_log (by positivity),
    Nat.cast_mul, Nat.cast_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

theorem third_price {B C : ℝ}
    (h₂ : log 2 ≤ 2*B) (hg : (g:ℝ) ≤ exp (a + 200*(n*B)))
    (hr : (r:ℝ) ≤ exp (C*B)) (hs : (s:ℝ) ≤ exp (C*B))
    (hdim : 0 < g * (r+s)^n) :
    log (↑(g * (r+s)^n) : ℝ) ≤ a + (C+202)*(n*B) := by
  have hh : ((r+s:ℕ):ℝ) ≤ exp ((C+2)*B) := by
    rw [Nat.cast_add, add_mul, exp_add]
    have hl := (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mp h₂
    exact (add_le_add hr hs).trans (by
      linarith only [mul_le_mul_of_nonneg_left hl (exp_pos (C*B)).le])
  rw [log_le_iff_le_exp (by positivity), Nat.cast_mul, Nat.cast_pow]
  calc
    _ ≤ exp (a + 200*(n*B)) * exp ((C+2)*B)^n :=
      mul_le_mul hg (pow_le_pow_left₀ (by positivity) hh n) (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring

theorem third_price' {B C : ℝ}
    (h₂ : log 2 ≤ 2*B) (hg : (g:ℝ) * k ≤ exp (a + 200*(n*B)))
    (hr : (r:ℝ) ≤ exp (C*B)) (hs : (s:ℝ) ≤ exp (C*B))
    (hdim : 0 < g * (k * (r+s)^n)) :
    log (↑(g * (k * (r+s)^n)) : ℝ) ≤ a + (C+202)*(n*B) := by
  rw [← Nat.mul_assoc] at hdim ⊢
  exact third_price h₂ (by simpa only [Nat.cast_mul] using hg) hr hs hdim

end Singmaster.Cuts

