module

public import Wide.FixedWide.Count
public import Pascal.Contact.Degree

/-!
# The source and target exponents

The marked first coordinates number h. The short second interval has k elements.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Slot MvPolynomial

variable {p m h k : ℕ} {K : Type*} [CommRing K]

noncomputable def inputExp (i : Input p h k) : Exponent :=
  exponent (h*p*first i.2.1+i.2.2.1.val) (k*p*second i.2.1+i.2.2.2.1.val)
    i.2.2.2.2.val (u i.1)

private theorem block_ext {a b n : ℕ} {r s : Fin n} (h : n*a+r.val = n*b+s.val) :
    a = b ∧ r = s := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have hq := congrArg (fun v => v/n) h
  have hr := congrArg (fun v => v%n) h
  simp only [Nat.mul_add_div hn, Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt s.isLt,
    Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hr
  exact ⟨hq, Fin.ext hr⟩

theorem inputExp_inj : Function.Injective (inputExp (p := p) (h := h) (k := k)) := by
  rintro ⟨i,a,b,c,e⟩ ⟨j,a',b',c',e'⟩ hij
  obtain rfl : i = j := u_inj (congrArg (fun e => e w) hij)
  have hx : h*p*first a+b.val = h*p*first a'+b'.val := congrArg (fun e => e x) hij
  have hy : k*p*second a+c.val = k*p*second a'+c'.val := congrArg (fun e => e y) hij
  obtain ⟨h₁,rfl⟩ := block_ext hx
  obtain ⟨h₂,rfl⟩ := block_ext hy
  obtain rfl : a = a' := tri_ext h₁ h₂
  obtain rfl : e = e' := Fin.ext (congrArg (fun v => v z) hij)
  rfl

noncomputable def outputExp (i : Output p) : Exponent :=
  exponent (first i.2.1) (second i.2.1) i.2.2.val (u i.1)

theorem outputExp_surj {e : Exponent} (he : e x + e y + 2*p*e w < 400*p)
    (hz : e z < 3400) (hw : e w < 200) : ∃ i : Output p, outputExp i = e := by
  obtain ⟨i,hi⟩ := all_u hw
  have h : e x + e y < r i*p := by
    rw [r, hi, Nat.sub_mul, show 2*e w*p = 2*p*e w by ring]
    omega
  refine ⟨⟨i, ⟨⟨e x + e y + 1, by omega⟩, ⟨e x, by simp⟩⟩, ⟨e z,hz⟩⟩, ?_⟩
  change exponent (e x) (e x + e y + 1 - (e x + 1)) (e z) (u i) = _
  rw [hi, show e x + e y + 1 - (e x + 1) = e y by omega, exponent_recover]

theorem cap_subst {θ τ : Point ℕ} {a : ℕ} {f : Poly K} (hf : Cap τ a f)
    {t : Point (Poly K)} (ht : ∀ s, Cap θ (τ s) (t s)) :
    Cap θ a (eval₂Hom C t f) := by
  conv_rhs => rw [← support_sum_monomial_coeff f, map_sum]
  apply Cap.sum
  intro i hi
  rw [monomial_eval]
  have h' := (Cap.const θ (f.coeff i)).times
    (((ht x).power (i x)).times (((ht y).power (i y)).times
      (((ht z).power (i z)).times ((ht w).power (i w)))))
  rw [Nat.zero_add] at h'
  exact h'.mono (hf i hi)

set_option maxRecDepth 4096 in
theorem short_exp (c : Input p h k → K) :
    ∀ e ∈ (encode inputExp c).support, e z < 3200 ∧ e w < 200 := by
  intro e he
  obtain ⟨i,rfl⟩ := encode_support (K := K) (I := Input p h k)
    (e := inputExp) (a := c) (j := e) he
  exact ⟨i.2.2.2.2.isLt, u_lt i.1⟩

private theorem weight {a b : ℕ} (hk : 2 ≤ k) (hm : m ≤ h)
    (hh : 375*h+3200 ≤ 376*m) (i : Fin 200) (hab : a+b < d i) :
    k*((a+1+u i)*h+3200) + m*((b+1)*k + u i) ≤ 375*m*k := by
  unfold d at hab
  have h₁ : (a+1+u i)*h + 3200 ≤ (a+2+u i)*m := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hm
    rw [hv] at hh ⊢
    rw [Nat.mul_add]
    have h' : (a+1+u i)*v ≤ 375*v := Nat.mul_le_mul_right _ (by omega)
    rw [show (a+2+u i)*m = (a+1+u i)*m + m by ring]
    omega
  have h₂ : 2*(a+2+u i+b+1)+u i ≤ 2*375 := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 by decide)
  calc
    _ ≤ 2*(k*((a+2+u i)*m)+m*((b+1)*k+u i)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left k h₁) _)
    _ = 2*(a+2+u i+b+1)*(m*k)+m*(2*u i) := by ring
    _ ≤ 2*(a+2+u i+b+1)*(m*k)+m*(k*u i) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left m (Nat.mul_le_mul_right _ hk)) _
    _ = (2*(a+2+u i+b+1)+u i)*(m*k) := by ring
    _ ≤ (2*375)*(m*k) := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem input_cap (hk : 2 ≤ k) (hm : m ≤ h) (hh : 375*h+3200 ≤ 376*m)
    (c : Input p h k → K) :
    Cap (point k m (k*p) (k*h*p+m*p)) (375*p*m*k) (encode inputExp c) := by
  intro e he
  obtain ⟨⟨i,a,b,l,t⟩,rfl⟩ := encode_support (K := K) (I := Input p h k)
    (e := inputExp) (a := c) (j := e) he
  have h₁ : h*p*first a+b.val ≤ h*p*first a+h*p := Nat.add_le_add_left b.isLt.le _
  have h₂ : k*p*second a+l.val ≤ k*p*second a+k*p := Nat.add_le_add_left l.isLt.le _
  have h₃ : t.val ≤ 3200 := t.isLt.le
  simp only [inputExp, cost, point, exponent_x, exponent_y, exponent_z, exponent_w]
  calc
    _ ≤ k*(h*p*first a+h*p) +
        (m*(k*p*second a+k*p) + (k*p*3200+(k*h*p+m*p)*u i)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
        (Nat.add_le_add (Nat.mul_le_mul_left _ h₂)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₃) _))
    _ = p*(k*((first a+1+u i)*h+3200) + m*((second a+1)*k+u i)) := by ring
    _ ≤ p*(375*m*k) := Nat.mul_le_mul_left _ (weight hk hm hh i (triangular a))
    _ = _ := by ring

end Singmaster.FixedWide
