module

public import Pascal.Products.Targets
public import Mathlib.Tactic.Linarith

/-!
# Integral estimates on a short target window

Write X for n + m + b. If n is at least (4m)^r, then
X^(m(r-1)) ≤ t^r. Raising coordinate sizes to the r-th power
therefore compares them to powers of t with integral exponents.
-/

@[expose] public section

namespace Singmaster.Products

variable {n m b r t a e : ℕ}

/-- Conditions on the upper index and excess length of an ordinary window. -/
structure Window (n m b r : ℕ) : Prop where
  pos : 0 < r
  long : r ≤ m
  extra : b * r ≤ m
  far : (4*m)^r ≤ n

namespace Window

variable (w : Window n m b r) (h : Left t n m)

include w in
theorem le : b ≤ m := (Nat.le_mul_of_pos_right b w.pos).trans w.extra

include h in
theorem upper (hb : b ≤ m) :
    (n + (m+b))^m ≤ (4*m)^m * t := by
  have hu : n + (m+b) ≤ 4 * (n+1-m) := by have := h.2; omega
  have hd : (n+1-m)^m ≤ m^m * t := by
    apply (Nat.pow_sub_le_descFactorial n m).trans
    rw [Nat.descFactorial_eq_factorial_mul_choose, h.1.2.2]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
  apply (Nat.pow_le_pow_left hu m).trans
  rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hd

include h w in
theorem slope : (n + (m+b))^(m*(r-1)) ≤ t^r := by
  let X := n + (m+b)
  have hX : 0 < X := by unfold X; have := h.1.1; omega
  have hh : (X^m)^r ≤ ((4*m)^m)^r * t^r := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (upper h w.le) r
  have ha : ((4*m)^m)^r ≤ X^m := by
    rw [pow_right_comm]
    exact Nat.pow_le_pow_left (w.far.trans (Nat.le_add_right n _)) _
  have hb : (X^m)^r ≤ X^m * t^r := hh.trans (Nat.mul_le_mul_right _ ha)
  have he : (X^m)^r = X^m * X^(m*(r-1)) := by
    rw [Nat.pow_mul, ← pow_succ', Nat.sub_add_cancel w.pos]
  rw [he] at hb
  exact Nat.le_of_mul_le_mul_left hb (Nat.pow_pos hX)

include h w in
theorem transfer {x p u v : ℕ} (hx : x^r ≤ (n + (m+b))^p)
    (hu : p*u ≤ m*(r-1)*v) : x^u ≤ t^v := by
  have hX : 0 < n + (m+b) := by have := h.1.1; omega
  apply (Nat.pow_le_pow_iff_left w.pos.ne').mp
  rw [pow_right_comm x, pow_right_comm t]
  apply (Nat.pow_le_pow_left hx _).trans
  rw [← Nat.pow_mul]
  apply (Nat.pow_le_pow_right hX hu).trans
  rw [Nat.pow_mul _ _ v]
  exact Nat.pow_le_pow_left (w.slope h) _

include h w in
theorem x_transfer (i : Fin (b+1)) {u v : ℕ} (hu : r*u ≤ m*(r-1)*v) :
    ((targetRow h w.le i).x + 1)^u ≤ t^v := by
  refine w.transfer h (p := r) (Nat.pow_le_pow_left ?_ _) hu
  have := h.1.1
  have := targetRow_x_le h w.le i
  omega

include h w in
theorem v_power (i : Fin (b+1)) :
    ((targetRow h w.le i).v + 1)^r ≤ (n+(m+b))^(2*m) := by
  let X := n + (m+b)
  let v := (targetRow h w.le i).v
  have hm : 0 < m := h.1.1
  have hX : 0 < X := by unfold X; omega
  have hv : v ≤ X^b * m.factorial := targetRow_v_le h w.le i
  have hf : 2 * m.factorial ≤ (4*m)^m := by
    rw [Nat.mul_pow]
    have h₂ : 2 ≤ (4:ℕ)^m := by
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (show 1 ≤ m from hm)
      omega
    exact Nat.mul_le_mul h₂ (Nat.factorial_le_pow _)
  have hu : v + 1 ≤ X^b * (4*m)^m := by
    have hp : 0 < v := (targetRow h w.le i).pos
    apply le_trans (show v+1 ≤ 2*v by omega)
    apply (Nat.mul_le_mul_left 2 hv).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ hf
  apply (Nat.pow_le_pow_left hu _).trans
  rw [Nat.mul_pow, ← Nat.pow_mul, pow_right_comm (4*m), two_mul, pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right hX w.extra)
    (Nat.pow_le_pow_left (w.far.trans (Nat.le_add_right _ _)) _)

include h w in
theorem short_bounds (ha : 2*a+1 ≤ r) (i : Fin (b+1)) :
    ((targetRow h w.le i).x + 1)^((b+1)*a) ≤ t ∧
    ((targetRow h w.le i).v + 1)^a ≤ t := by
  have h₀ : 2*m*a ≤ m*(r-1)*1 := by
    rw [Nat.mul_one]
    have h' : 2*a ≤ r-1 := by omega
    exact le_trans (le_of_eq (by ac_rfl : 2*m*a = m*(2*a))) (Nat.mul_le_mul_left _ h')
  have h₁ : r*((b+1)*a) ≤ m*(r-1)*1 := by
    rw [← Nat.mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _
      (by rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul]; have := w.extra; have := w.long; omega)) h₀
  simpa only [pow_one] using And.intro (w.x_transfer h i h₁) (w.transfer h (w.v_power h i) h₀)

include h w in
theorem full_bounds (ha : 2*a+1 ≤ r) (he : 2*e+1 ≤ r) (i : Fin (b+1)) :
    ((targetRow h w.le i).x + 1)^((m+b)*a) ≤ t^(a+1) ∧
    ((targetRow h w.le i).v + 1)^(e*a) ≤ t^(a+1) := by
  have hr : r-1+1 = r := Nat.sub_add_cancel w.pos
  have hx : r*((m+b)*a) ≤ m*(r-1)*(a+1) := by
    have hh : (r+1)*a ≤ (r-1)*(a+1) := by
      have eq := congrArg (fun k => k*a) hr
      linarith only [eq, ha, hr]
    rw [← Nat.mul_assoc]
    calc
      _ ≤ m*(r+1)*a := Nat.mul_le_mul_right _
        (by rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm r m, Nat.mul_comm r b]
            exact Nat.add_le_add_left w.extra _)
      _ ≤ _ := by rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hh
  have hv : 2*m*(e*a) ≤ m*(r-1)*(a+1) := by
    have h₂ : 2*e ≤ r-1 := by omega
    rw [show 2*m*(e*a) = m*(2*e)*a by ac_rfl]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h₂) (Nat.le_succ _)
  exact ⟨w.x_transfer h i hx, w.transfer h (w.v_power h i) hv⟩

end Window

end Singmaster.Products
