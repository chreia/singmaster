module

public import Pascal.Contact.Order

/-!
# Sums with controlled base multipliers

The row bounds for the base multipliers and for the local generators
are kept separately. Products add their budgets and local orders,
while each invariant derivative costs at most one unit of local order.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Contact.Plain

open Slot MvPolynomial Elimination Direct

variable {K : Type*} [CommRing K] {p m n A B A' B' d e r s : ℕ}
    {a b : Slot} {f g h u : Poly K} {T : Point K → Prop}

/-- Joint row weight and total upper degree, before introducing a base multiplier. -/
structure Degree (p m n d A : ℕ) (f : Poly K) : Prop where
  total : Cap (point 0 0 1 1) d f
  rows : Cap (point n m (n*p) (m*p)) (A*p*m*n) f

namespace Degree

theorem ctrl (hf : Degree p m n d A f) : Control p m n d A f := by
  refine ⟨?_, ?_, hf.rows⟩ <;> intro i hi <;> have := hf.total _ hi <;>
    simp [point, cost] at * <;> omega

theorem from_base (hf : Control p m n 0 A f) : Degree p m n 0 A f := by
  refine ⟨?_, hf.rows⟩
  intro i hi
  have := hf.supports hi
  simp [point, cost]
  omega

theorem plus (hf : Degree p m n d A f) (hg : Degree p m n d A g) :
    Degree p m n d A (f+g) := ⟨hf.total.plus hg.total, hf.rows.plus hg.rows⟩

theorem times (hf : Degree p m n d A f) (hg : Degree p m n e B g) :
    Degree p m n (d+e) (A+B) (f*g) :=
  ⟨hf.total.times hg.total, (hf.ctrl.times hg.ctrl).rows⟩

theorem deriv [Fact p.Prime] (hf : Degree p m n d A f) (hr : Row a b) :
    Degree p m n d A (D p a b f) := by
  refine ⟨?_, (hf.ctrl.deriv hr).rows⟩
  apply cap_D hf.total
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [point]

theorem linear (hf : Degree p m n 1 A f) (hr : Row a b) :
    Control p m n 0 A (pderiv b f) := by
  refine ⟨?_, ?_, cap_partial hf.rows b⟩ <;> intro i hi <;>
    have := hf.total _ (mem_of_pderiv hi).1 <;>
    rcases hr with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> simp [point, cost] at * <;> omega

end Degree

/-- A generator of row weight at most Ap and order at least r on the marked set T. -/
structure Local (p m n d A r : ℕ) (T : Point K → Prop) (f : Poly K) : Prop where
  degree : Degree p m n d A f
  local_order : ∀ t, T t → Deep p r (translate p t f)

theorem Local.mono (hf : Local p m n d A r T f) (hr : s ≤ r) : Local p m n d A s T f :=
  ⟨hf.degree, fun t ht => (hf.local_order t ht).mono hr⟩

theorem Local.deriv [Fact p.Prime] (hf : Local p m n d A r T f) (hr : Row a b) :
    Local p m n d A (r-1) T (D p a b f) := by
  refine ⟨hf.degree.deriv hr, ?_⟩
  intro t ht
  rw [shift_D hr]
  cases r with
  | zero => exact Deep.zero _ _
  | succ r => exact (hf.local_order t ht).step hr

theorem Local.times (hf : Local p m n d A r T f) (hg : Local p m n e B s T g) :
    Local p m n (d+e) (A+B) (r+s) T (f*g) := by
  refine ⟨hf.degree.times hg.degree, ?_⟩
  intro t ht
  rw [map_mul]
  exact (hf.local_order t ht).times (hg.local_order t ht)

/-- Finite sums of local generators with ordinary base multipliers of row weight at most Bp. -/
inductive Span (p m n d A B r : ℕ) (T : Point K → Prop) : Poly K → Prop
  | term {f u : Poly K} (order : Local p m n d A r T f) (small : Control p m n 0 B u) :
      Span p m n d A B r T (u * f)
  | plus {g h : Poly K} : Span p m n d A B r T g → Span p m n d A B r T h →
      Span p m n d A B r T (g + h)

namespace Span

theorem self (hf : Local p m n d A r T f) : Span p m n d A B r T f := by
  simpa using term hf (Control.constant (p := p) (m := m) (n := n) (A := B) (1 : K))

theorem degree (hf : Span p m n d A B r T f) : Degree p m n d (B+A) f := by
  induction hf with
  | term h hu => simpa using (Degree.from_base hu).times h.degree
  | plus _ _ ih ij => exact ih.plus ij

theorem mono (hg : Span p m n d A B r T g) (hBB' : B ≤ B') (hrs : s ≤ r) :
    Span p m n d A B' s T g := by
  induction hg with
  | term hi hu => exact term (hi.mono hrs) (hu.mono hBB')
  | plus _ _ ih ih' => exact ih.plus ih'

theorem times (hg : Span p m n d A B r T g) (hu : Control p m n 0 B' u) :
    Span p m n d A (B'+B) r T (u*g) := by
  induction hg with
  | term hi hv => rw [← mul_assoc]; exact term hi (hu.times hv)
  | plus _ _ ih ih' => rw [mul_add]; exact ih.plus ih'

theorem minus (hg : Span p m n d A B r T g) (hh : Span p m n d A B r T h) :
    Span p m n d A B r T (g-h) := by
  rw [sub_eq_add_neg]
  exact hg.plus (by simpa using hh.times (Control.constant (A := 0) (-1 : K)))

theorem deriv [Fact p.Prime] (hg : Span p m n d A B r T g) (hr : Row a b) :
    Span p m n d A B (r-1) T (D p a b g) := by
  induction hg with
  | term hi hv =>
    rw [D_mul]
    exact (term (hi.mono (Nat.sub_le _ _)) (hv.deriv hr)).plus (term (hi.deriv hr) hv)
  | @plus g h _ _ ih ih' =>
    rw [show D p a b (g+h) = D p a b g + D p a b h by
      simp only [D, map_add, mul_add]
      ring]
    exact ih.plus ih'

theorem mul (hf : Span p m n d A B r T f) (hg : Span p m n e A' B' s T g) :
    Span p m n (d+e) (A+A') (B+B') (r+s) T (f*g) := by
  induction hf with
  | term ht hu =>
    induction hg with
    | term ht' hu' =>
      rw [mul_mul_mul_comm]
      exact term (ht.times ht') (hu.times hu')
    | plus _ _ ih ij => rw [mul_add]; exact ih.plus ij
  | plus _ _ ih ij => rw [add_mul]; exact ih.plus ij

theorem power (hf : Span p m n d A B r T f) (j : ℕ) :
    Span p m n (d*j) (A*j) (B*j) (r*j) T (f^j) := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    apply self
    exact ⟨Degree.from_base (by simpa using
      (Control.constant (p := p) (m := m) (n := n) (A := 0) (1 : K))), fun _ _ => Deep.zero _ _⟩
  | succ j ih => simp only [Nat.mul_succ, pow_succ]; exact ih.mul hf

end Span
end Singmaster.Contact.Plain
end
