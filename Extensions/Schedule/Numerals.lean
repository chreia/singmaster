module
public import Pascal.Final.Data

/-!
# Explicit parameter selection for the original finite comparison

All indices of the schedule are given by arithmetic on natural numbers.
Only the ordinate and the geometric comparison are real-valued.
-/

@[expose] public section

noncomputable section

namespace Singmaster.Numerals

open Real Prices Packet Products

def den (d : ℕ) := 32768 * 4^d * (4^(d+12) + 302)
def level (d : ℕ) : ℝ := 1 / den d

theorem den_pos (d : ℕ) : 0 < den d := by unfold den; positivity

theorem exact_saving (d : ℕ) : saving (fraction (4^d)) = 1 / ((32768 * 4^d : ℕ) : ℝ) := by
  unfold saving fraction rate
  push_cast
  field_simp
  ring

theorem calibrate_at (d : ℕ) :
    Calibration (fraction (4^d)) (d+12) (level d) := by
  have hb := fraction_pos (show 0 < 4^d by positivity)
  have hd : 1 ≤ (den d : ℝ) := by exact_mod_cast den_pos d
  have hq : 1 ≤ (4:ℝ)^d := one_le_pow₀ (by norm_num)
  refine ⟨hb, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold saving
    linarith
  · rw [finalRate,div_mul_cancel₀ _ hb.ne']
    linarith
  · have ht : finalRate (fraction (4^d)) = rate + 1600 * (4:ℝ)^d := by
      unfold finalRate saving fraction rate
      push_cast
      field_simp
      ring
    rw [ht, factor, pow_add]
    unfold rate
    norm_num
    linarith
  · exact div_pos zero_lt_one (zero_lt_one.trans_le hd)
  · exact div_le_one_of_le₀ hd (zero_le_one.trans hd)
  · rw [exact_saving,level,den,factor]
    push_cast
    field_simp
    exact le_rfl

def required (d L : ℕ) :=
  max (2*fixedLoss L) (max (2*(32768*4^d))
    ((2+2*4^(d+12))*bits (dimConst L 1)*(den d)^2))

theorem masks (d L j : ℕ) (hj : required d L ≤ 4^j) :
    BaseScale (fraction (4^d)) (level d) (d+12) (fixedLoss L)
      j (log (dimConst L 1)) := by
  have h : required d L ≤ aperture j :=
    hj.trans (Nat.le_mul_of_pos_left _ (by decide))
  have hk : required d L ≤ budget j :=
    h.trans (by rw [budget_eq]; exact Nat.le_mul_of_pos_left _ (by decide))
  have hA : 2*fixedLoss L ≤ aperture j := (le_max_left _ _).trans h
  have hfirst (i : ℕ) (hi : 2*fixedLoss L ≤ aperture i) :
      2*(rate*budget i) ≤ (aperture i:ℝ)-fixedLoss L := by
    have hb : 2*(fixedLoss L:ℝ) ≤ (aperture i:ℝ) := by exact_mod_cast hi
    rw [rate,budget_eq,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hb,Nat.cast_nonneg (α := ℝ) (fixedLoss L)]
  refine ⟨hA,hfirst j hA,?_,?_,?_,?_⟩
  · apply le_trans _ (hfirst (j+(d+12)) (hA.trans (aperture_mono _ _)))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (mul_le_mul_of_nonneg_right (calibrate_at d).scale
      (Nat.cast_nonneg (budget j))).trans_eq
    simp only [factor,budget_eq,aperture,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  · have h₃ : log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    rw [exact_saving, one_div, inv_mul_eq_div]
    apply h₃.trans
    rw [le_div_iff₀ (by positivity)]
    have ht : 2 * (32768*4^d) ≤ budget j :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    exact_mod_cast ht
  · have ht : 1 ≤ (budget j:ℝ) := by exact_mod_cast budget_pos j
    linarith only [ht,log_two_le_one]
  · have ht : (2+2*4^(d+12))*bits (dimConst L 1)*(den d)^2 ≤ budget j :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hk)
    have hdim := log_bits_upper (t := dimConst L 1) (by unfold dimConst; positivity)
    have hden : (0:ℝ) < den d := Nat.cast_pos.mpr (den_pos _)
    have hmul := mul_le_mul_of_nonneg_left hdim
      (show 0 ≤ 2+horizontal (d+12) by linarith [horizontal_pos (d+12)])
    apply hmul.trans
    rw [level,div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    unfold horizontal factor
    exact_mod_cast ht




def price (A D W K : ℕ) := (K + W * (bits A + 26)) * D^2
def selector (d P B : ℕ) := max d (Nat.clog 4 ((d + bits P + 4) * P / B + 1))
def countIndex (A d W K B : ℕ) := selector d (price A (den d) W K) B

theorem pow_bound (n : ℕ) : n < 2^bits n := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · exact Nat.pow_pos (by decide)
  exact lt_two_pow_bits h

theorem selector_small (d P B : ℕ) : selector d P B + 1 ≤ d + bits P + 4 := by
  let k := d + bits P
  have hk : k+4 ≤ 2^(k+2) := by
    have ht : k+2 ≤ 2^(k+1) := Nat.lt_two_pow_self
    rw [Nat.pow_succ 2 (k+1)]
    omega
  have hp : P < 2^(k+2) := (pow_bound P).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  have h : (k+4) * P / B + 1 ≤ 4^(k+2) := by
    have h₁ : (k+4) * P / B < 2^(k+2) * 2^(k+2) :=
      Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((Nat.mul_lt_mul_of_pos_left hp
        (Nat.succ_pos _)).trans_le (Nat.mul_le_mul_right _ hk))
    rw [← Nat.pow_two, ← Nat.pow_right_comm] at h₁
    exact h₁
  exact Nat.le_trans (Nat.succ_le_succ
    (max_le (show d ≤ k+2 by unfold k; omega) (Nat.clog_le_of_le_pow h))) (by unfold k; omega)

theorem selector_price (d P B : ℕ) (hB : 0 < B) :
    (d + bits P + 4) * P < 4^(selector d P B) * B := by
  rw [← Nat.div_lt_iff_lt_mul hB]
  exact Nat.le_trans (Nat.le_pow_clog (by decide : 1 < 4) _)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem selector_cost (d P B : ℕ) :
    4^(selector d P B) * B ≤ max (4^d * B) (4 * ((d + bits P + 4) * P + B)) := by
  let M := (d + bits P + 4) * P
  let a := M/B + 1
  have h : 4^(Nat.clog 4 a) ≤ 4 * a := by
    have hk : Nat.clog 4 a ≤ (Nat.clog 4 a - 1) + 1 := by omega
    apply (Nat.pow_le_pow_right (by decide : 0 < 4) hk).trans
    rw [Nat.pow_add_one']
    apply Nat.mul_le_mul_left
    rcases Nat.eq_or_lt_of_le (show 1 ≤ a from Nat.succ_pos _) with h1|h1
    · rw [← h1]
      simp
    exact (Nat.pow_pred_clog_lt_self 4 h1).le
  change 4^(max d (Nat.clog 4 a)) * B ≤ max (4^d * B) (4 * (M + B))
  rcases le_total (Nat.clog 4 a) d with hh|hh
  · rw [max_eq_left hh]
    exact le_max_left _ _
  rw [max_eq_right hh]
  apply le_trans _ (le_max_right _ _)
  apply (Nat.mul_le_mul_right B h).trans
  rw [Nat.mul_assoc, show a*B=M/B*B+B by unfold a; rw [Nat.add_mul, Nat.one_mul]]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

variable {W K : ℝ} {A B d x y : ℕ}

theorem separates (hA : 0 < A) (hW : 0 ≤ W) (hw : W ≤ x) (hk : K ≤ y)
    (hB : 0 < B) :
    let n := countIndex A d x y B
    K + W*(log ((A*(4^n)^4:ℕ):ℝ)+momentLoss+log 3) <
      2*((level d)^2*((↑(4*4^n:ℕ):ℝ)*B)) := by
  intro n
  let T := den d
  let M := y + x * (bits A + 26)
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (den_pos _)
  let g := d + bits (price A T x y) + 4
  have hm : M * g * T^2 < 4^n * B := by
    rw [Nat.mul_comm M, Nat.mul_assoc]
    exact selector_price _ _ _ hB
  have hm' : (M:ℝ)*g*(T:ℝ)^2 < (4:ℝ)^n*B := by exact_mod_cast hm
  have hpow : (n:ℝ)+1 ≤ g := by
    exact_mod_cast (show n+1 ≤ g from selector_small _ _ _)
  have h₀ : 1 ≤ (g:ℝ) := by exact_mod_cast (show 1 ≤ g from Nat.succ_pos _)
  have h₁ : log ((A*(4^n)^4:ℕ):ℝ) + momentLoss + log 3 ≤
      ((bits A:ℝ)+26)*g := by
    have h₂ : log ((A*(4^n)^4:ℕ):ℝ) ≤ log A + 8*n := ratioBound_upper hA n
    have h₃ : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have h₄ : log 16 ≤ 4 := by
      rw [show (16:ℝ) = 2^4 by norm_num, log_pow, Nat.cast_ofNat]
      linarith [log_two_le_one]
    unfold momentLoss
    linarith only [h₂,h₃,h₄,log_bits_upper hA,hpow,h₀,
      mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α := ℝ) (bits A))]
  have h₂ : K + W * (log ((A*(4^n)^4:ℕ):ℝ)+momentLoss+log 3) ≤
      (M:ℝ)*g := by
    have hx := (mul_le_mul_of_nonneg_left h₁ hW).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
    have hy := hk.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h₀)
    unfold M
    push_cast at hx ⊢
    linarith only [hx,hy]
  have h₃ : (M:ℝ)*g < ((4:ℝ)^n*B)/(T:ℝ)^2 := (lt_div_iff₀ (by positivity)).mpr hm'
  apply lt_of_le_of_lt h₂
  apply lt_of_lt_of_le h₃
  rw [level]
  change _ ≤ 2*((1/(T:ℝ))^2*((↑(4*4^n:ℕ):ℝ)*B))
  push_cast
  field_simp
  linarith




/-- Fixed inputs, including the two dyadic order exponents. -/
structure Setup where
  C : ℕ
  D : ℕ
  e : ℕ
  x : ℕ
  y : ℕ
  a : ℕ
  d : ℕ
  divisor : 0 < D
  weight : 0 < e
  order : 80*(C+1) ≤ 4^a
  errors : 40*(C+D+1) ≤ 4^d
  pick : ℕ → ℕ
  sufficient : ∀ k, k ≤ 4^(pick k)

namespace Setup

def of (C D e x y : ℕ) (hD : 0 < D) (he : 0 < e) : Setup :=
  ⟨C,D,e,x,y,Nat.clog 4 (80*(C+1)),Nat.clog 4 (40*(C+D+1)),hD,he,
    Nat.le_pow_clog (by decide) _,Nat.le_pow_clog (by decide) _, Nat.clog 4, Nat.le_pow_clog (by decide)⟩

variable (s : Setup)
def scale := 1 + 4 * 4^s.a * s.C
def baseJ := s.pick (required s.d s.scale)
def gap := s.d + 12
def depthV := s.pick (400 * transportCost s.scale s.baseJ s.gap)
def size := max (8*max 900 (max (6*s.D) (4^s.depthV)) + 2) (8*s.e+2)
def initialRatio := rowConstant s.size s.e 1 s.C s.D (4^s.a)
def count := countIndex s.initialRatio s.d s.x s.y (budget s.baseJ)
def words := word (4 * 4^s.count) (budget s.baseJ)
def extra := s.pick s.words + 1

def make : Plan :=
  ⟨s.D,s.C,s.e,s.count,s.a,s.d,s.depthV,s.extra,s.words,s.divisor,s.weight,s.order,
    s.errors,le_max_left _ _⟩

theorem tune_of (σ : Plan) (j : ℕ) (hj : required σ.d σ.channelCost ≤ 4^j)
    (hn : σ.n = countIndex (rowConstant σ.r σ.e 1 σ.C σ.D σ.P) σ.d x y (budget j))
    (hv : 400 * transportCost σ.channelCost j (σ.d+12) ≤ 4^σ.v)
    (hl : σ.m = word σ.channels (budget j)) (hR : 0 < σ.R)
    (hm : σ.m ≤ 4^σ.R) (hW : 0 ≤ W) (hw : W ≤ x) (hk : K ≤ y) :
    Tuned σ j (σ.d+12) (level σ.d) W K := by
  refine ⟨calibrate_at σ.d, masks σ.d σ.channelCost j hj, hv, hl, hR, hm, ?_⟩
  have ha := rowConstant_pos σ.r σ.weight Nat.one_pos σ.C σ.D σ.P_pos
  have hr : σ.ratio = rowConstant σ.r σ.e 1 σ.C σ.D σ.P * (4^σ.n)^4 :=
    rowConstant_scale σ.r σ.e (4^σ.n) σ.C σ.D σ.P
  rw [hr, Plan.channels,Plan.blocks,hn]
  exact separates (d := σ.d) ha hW hw hk (budget_pos _)

theorem tune (hW : 0 ≤ W) (hw : W ≤ s.x) (hk : K ≤ s.y) :
    Tuned s.make s.baseJ s.gap (level s.d) W K := by
  have hw' : s.words ≤ 4^s.extra :=
    (s.sufficient s.words).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hc := s.sufficient
    (400 * transportCost s.scale s.baseJ s.gap)
  exact tune_of s.make s.baseJ (s.sufficient (required s.d s.scale)) rfl hc rfl
    (Nat.succ_pos (s.pick s.words)) hw' hW hw hk


end Setup
end Singmaster.Numerals

