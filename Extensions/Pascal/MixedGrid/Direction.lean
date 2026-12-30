module

public import Pascal.Direction.Line
public import Pascal.Inputs

/-!
# Exclusion of rational directions after shifting the target and the grid

Each coordinate changes by at most eight times the displacement. A bounded
relation on the shifted coordinates gives one on the original coordinates
after subtracting the second coefficient from the first.
-/

@[expose] public section
namespace Singmaster.MixedGrid

open Directions (Shift)

variable {a b d x y B C A M n N : ℕ}

/-- Excluding a direction also needs room for the case of equal coefficients. -/
def Clear (C d x y : ℕ) : Prop :=
  C*d < x ∧ ¬ ∃ w, NearLine C d y x w

def exponent (B : ℕ) : ℕ := Directions.Line.exponent (1600000*B)

private theorem clear_of_power {A C : ℕ} (hC : 1 ≤ C) (hA : 2 ≤ A)
    (hex : ∀ {a b x y p q : ℕ}, 0 < a → 0 < b → Shift a b x y →
      (a+b)^A < x → 1 ≤ p → p ≤ C → 1 ≤ q → q ≤ C →
      p*y ≤ q*x + C*(a+b) → q*x ≤ p*y + C*(a+b) → False)
    (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y) (hd : d = a+b)
    (hc : C ≤ d) (hx : d^A < x) : Clear C d x y := by
  subst d
  constructor
  · apply lt_of_le_of_lt _ hx
    calc
      C*(a+b) ≤ (a+b)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hc
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hA
  · rintro ⟨⟨p,q⟩,hp,hp',hq,hq',h₁,h₂⟩
    exact hex ha hb h hx hp hp' hq hq' h₁ h₂

theorem clear_explicit (ha : 0 < a) (hb : 0 < b) (h : Shift a b x y) (hd : d = a+b)
    (hB : 0 < B) (hlarge : 200000000*B ≤ d) (hx : d^(exponent B) < x) :
    Clear (1600000*B) d x y := by
  have hc : 1 ≤ 1600000*B := by omega
  refine clear_of_power hc ?_ ?_ ha hb h hd (by omega) hx
  · unfold exponent Directions.Line.exponent
    omega
  · intro a b x y p q ha hb h hx hp hp' _ hq' h₁ h₂
    exact hx.not_ge (Directions.Line.coordinate_le hc ha hb h hp hp' hq' h₁ h₂)

/-- A version using any exponent supplied by the line exclusion theorem. -/
theorem clear_exponent (hC : 1 ≤ C) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {a b x y d : ℕ}, 0 < a → 0 < b → Shift a b x y →
      d = a+b → C ≤ d → d^A < x → Clear C d x y := by
  obtain ⟨A,_,hA⟩ := Directions.line_exclusion hC
  refine ⟨max A 2, le_max_right _ _, ?_⟩
  intro a b x y d ha hb h hd hc hx
  refine clear_of_power hC (le_max_right A 2) ?_ ha hb h hd hc hx
  intro a b x y p q ha hb h hx
  exact hA ha hb h ((Nat.pow_le_pow_right (by omega) (le_max_left A 2)).trans_lt hx)

theorem Clear.shifted (h : Clear (20*C) d x y) (hM : M ≤ 4*d)
    (hn : n ≤ y + 8*d) (hn' : y ≤ n + 8*d)
    (hN : N ≤ x+y + 8*d) (hN' : x+y ≤ N + 8*d) :
    ¬ ∃ w, NearLine C M n N w := by
  rintro ⟨⟨r,s⟩,hr,hr',hs,hs',h₁,h₂⟩
  change 0 < r at hr
  change r ≤ C at hr'
  change 0 < s at hs
  change s ≤ C at hs'
  change r*n ≤ s*N + C*M at h₁
  change s*N ≤ r*n + C*M at h₂
  have aux {r u v : ℕ} (hr : r ≤ C) (hu : u ≤ v + 8*d) :
      r*u ≤ r*v + 8*C*d := by
    calc
      _ ≤ r*(v + 8*d) := Nat.mul_le_mul_left _ hu
      _ = r*v + r*(8*d) := by ring
      _ ≤ r*v + C*(8*d) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
      _ = _ := by ring
  have h₃ : r*y ≤ s*x + s*y + 20*C*d := by
    linarith only [h₁, aux hr' hn', aux hs' hN, Nat.mul_le_mul_left C hM]
  have h₄ : s*x + s*y ≤ r*y + 20*C*d := by
    linarith only [h₂, aux hr' hn, aux hs' hN', Nat.mul_le_mul_left C hM]
  rcases le_or_gt r s with hrs | hrs
  · apply h.1.not_ge
    have hsx : x ≤ s*x := Nat.le_mul_of_pos_left _ hs
    linarith only [h₄, Nat.mul_le_mul_right y hrs, hsx]
  · have he : (r-s)*y + s*y = r*y := by rw [← add_mul, Nat.sub_add_cancel hrs.le]
    apply h.2
    exact ⟨(r-s,s), show 0 < r-s by omega, show r-s ≤ 20*C by omega,
      hs, show s ≤ 20*C by omega, show (r-s)*y ≤ s*x + 20*C*d by omega,
      show s*x ≤ (r-s)*y + 20*C*d by omega⟩

end Singmaster.MixedGrid
