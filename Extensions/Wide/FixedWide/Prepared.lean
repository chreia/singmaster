module

public import Wide.Growing.Family
public import Wide.FixedWide.Cost

/-!
# Choosing the radix length and the sparse tail
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products

variable {t n m N k a B : ℕ} {σ : Plan}

def length (σ : Plan) (k : ℕ) := σ.a / k + 1

theorem length_bound (hk : 0 < k) (hD : k ≤ σ.a) :
    σ.a < k * length σ k ∧ k * length σ k < σ.r := by
  unfold length
  have h₁ := Nat.mod_add_div σ.a k
  have h₂ := Nat.mod_lt σ.a hk
  have h₃ := σ.window_target
  rw [Nat.mul_add, Nat.mul_one]
  omega

def threshold (σ : Plan) (k a B : ℕ) :=
  max (σ.threshold B) <|
  max (ordinaryThreshold (2*σ.r) 12 σ.e (σ.helper+1)) <|
  max (a+4) <|
  max (targetFloor k a σ.a σ.e) <|
  max (heightFloor a σ.a) (heightFloor a σ.helper)

structure Prepared (σ : Plan) (k a : ℕ) (h : Left t n m) : Prop where
  positive : 0 < a
  lower : σ.a < k*a
  upper : k*a < σ.r
  ready : σ.Ready t
  window : Window n m (m/σ.r) σ.r
  far : (4*m)^(2*σ.r) ≤ n
  large : a+4 ≤ m
  digits : targetFloor k a σ.a σ.e ≤ t
  target_margin : heightFloor a σ.a ≤ t
  helper_margin : heightFloor a σ.helper ≤ t
  base : ∀ {q : ℕ}, q ≤ bits t ^ 12 →
    helperBase (max (σ.side m) (k*a)) q σ.e ^ (σ.helper+1) ≤ t

theorem prepare (h : Left t n m) (ha : 0 < a) (h₁ : σ.a < k*a) (h₂ : k*a < σ.r)
    (hm : threshold σ k a B ≤ m) (hf : m^(threshold σ k a B) ≤ n) :
    B ≤ bits t ∧ Prepared σ k a h := by
  have hr : 2 ≤ σ.r := by have := σ.window_target; have := σ.target_large; omega
  have ht : m ≤ t := h.1.2.1.le.trans h.row_le
  have hi : ordinaryThreshold (2*σ.r) 12 σ.e (σ.helper+1) ≤ threshold σ k a B :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hj : ordinaryThreshold σ.r 12 σ.e σ.helper ≤ threshold σ k a B :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hx := (Nat.pow_le_pow_right h.1.1 hi).trans hf
  have hy := (Nat.pow_le_pow_right h.1.1 hj).trans hf
  simp only [threshold, max_le_iff] at hm
  obtain ⟨hσ,hw,hd,hu,hv,hc⟩ := hm
  obtain ⟨ho,hB,hready⟩ := σ.threshold_le h hσ
  have w := threshold_window (show 0 < σ.r by omega) ho hy
  have w' := threshold_window (show 0 < 2*σ.r by omega) hw hx
  refine ⟨hB,ha,h₁,h₂,hready,w,w'.far,hd,hu.trans ht,hv.trans ht,hc.trans ht,?_⟩
  intro q hq
  have hR : max (σ.side m) (k*a) ≤ 2*m := by
    unfold Plan.side
    have := Nat.div_le_self m σ.r
    have := w.long
    omega
  have hl : 2^(expThreshold (2*helperExponent 12 σ.e (σ.helper+1))) ≤ m :=
    (Nat.le_add_left _ _).trans hw
  have hb : 2*helperExponent 12 σ.e (σ.helper+1) ≤ ordinaryThreshold (2*σ.r) 12 σ.e (σ.helper+1) :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact helperBase_le_of_far h w hr hR hq hl ((Nat.pow_le_pow_right h.1.1 hb).trans hx)

theorem prepare_length (h : Left t n m) (hk : 0 < k) (hD : k ≤ σ.a)
    (hm : threshold σ k (length σ k) B ≤ m)
    (hf : m^(threshold σ k (length σ k) B) ≤ n) :
    B ≤ bits t ∧ Prepared σ k (length σ k) h :=
  prepare h (Nat.succ_pos _) (length_bound hk hD).1 (length_bound hk hD).2 hm hf

end Singmaster.FixedWide
