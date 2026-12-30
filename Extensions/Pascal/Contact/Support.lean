module

public import Pascal.Contact.Count
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Lemmas

/-!
# Four-variable coefficient arrays

The first two coordinates are base slots, and the other two are positive slots.
Triangle truncation retains the coefficients of low joint base degree.
-/

@[expose] public section

namespace Singmaster.Contact

open MvPolynomial

inductive Slot | x | y | z | w deriving DecidableEq

open Slot

instance : Fintype Slot where
  elems := {x,y,z,w}
  complete := by intro i; cases i <;> simp

theorem slot_univ : (Finset.univ : Finset Slot) = {x,y,z,w} := rfl

abbrev Exponent := Slot →₀ ℕ
abbrev Poly (K : Type*) [CommRing K] := MvPolynomial Slot K
abbrev Point (K : Type*) := Slot → K

def point {R : Type*} (a b c d : R) : Point R
  | x => a
  | y => b
  | z => c
  | w => d

noncomputable def exponent (a b c d : ℕ) : Exponent :=
  Finsupp.equivFunOnFinite.symm (point a b c d)

@[simp] theorem exponent_x (a b c d : ℕ) : exponent a b c d x = a := rfl
@[simp] theorem exponent_y (a b c d : ℕ) : exponent a b c d y = b := rfl
@[simp] theorem exponent_z (a b c d : ℕ) : exponent a b c d z = c := rfl
@[simp] theorem exponent_w (a b c d : ℕ) : exponent a b c d w = d := rfl

theorem exponent_recover (e : Exponent) : exponent (e x) (e y) (e z) (e w) = e := by
  ext i
  cases i <;> rfl

variable {n d p h₁ h₂ : ℕ} {K R : Type*} [CommRing K] [CommRing R]

def first (i : Tri n) : ℕ := i.2.val
def second (i : Tri n) : ℕ := i.1.val - (i.2.val+1)

theorem triangular (i : Tri n) : first i + second i < n := by
  unfold first second
  omega

theorem tri_ext {i j : Tri n} (h : first i = first j) (h' : second i = second j) : i = j := by
  rcases i with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  rcases j with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩
  change b = b' at h
  change a - (b+1) = a' - (b'+1) at h'
  change b < a at hb
  change b' < a' at hb'
  obtain rfl : a = a' := by omega
  obtain rfl : b = b' := h
  rfl

abbrev Grid (n d : ℕ) := Tri n × Fin d × Fin d

noncomputable def gridExp (i : Grid n d) : Exponent :=
  exponent (first i.1) (second i.1) i.2.1.val i.2.2.val

theorem gridExp_inj : Function.Injective (gridExp (n := n) (d := d)) := by
  intro i j h
  exact Prod.ext (tri_ext (congrArg (fun e => e x) h) (congrArg (fun e => e y) h))
    (Prod.ext (Fin.ext (congrArg (fun e => e z) h)) (Fin.ext (congrArg (fun e => e w) h)))

theorem gridExp_surj {e : Exponent} (hb : e x + e y < n) (hz : e z < d) (hw : e w < d) :
    ∃ i : Grid n d, gridExp i = e := by
  refine ⟨⟨⟨⟨e x + e y + 1, by omega⟩, ⟨e x, by simp⟩⟩, ⟨e z,hz⟩, ⟨e w,hw⟩⟩, ?_⟩
  change exponent (e x) (e x + e y + 1 - (e x + 1)) (e z) (e w) = _
  rw [show e x + e y + 1 - (e x + 1) = e y by omega, exponent_recover]

noncomputable def sourceExp (i : Source p h₁ h₂) : Exponent :=
  exponent (h₁*p*first i.1+i.2.1.val) (h₂*p*second i.1+i.2.2.1.val)
    i.2.2.2.1.val i.2.2.2.2.val

private theorem block_ext {a b m : ℕ} {r s : Fin m} (h : m*a+r.val = m*b+s.val) :
    a = b ∧ r = s := by
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le r.val) r.isLt
  have hq := congrArg (fun k => k/m) h
  have hr := congrArg (fun k => k%m) h
  simp only [Nat.mul_add_div hm, Nat.div_eq_of_lt r.isLt, Nat.div_eq_of_lt s.isLt,
    Nat.add_zero] at hq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt] at hr
  exact ⟨hq, Fin.ext hr⟩

theorem sourceExp_inj : Function.Injective (sourceExp (p := p) (h₁ := h₁) (h₂ := h₂)) := by
  intro i j h
  have hx : h₁*p*first i.1+i.2.1.val = h₁*p*first j.1+j.2.1.val := congrArg (fun e => e x) h
  have hy : h₂*p*second i.1+i.2.2.1.val = h₂*p*second j.1+j.2.2.1.val :=
    congrArg (fun e => e y) h
  obtain ⟨h1, h2⟩ := block_ext hx
  obtain ⟨h3, h4⟩ := block_ext hy
  exact Prod.ext (tri_ext h1 h3) (Prod.ext h2 (Prod.ext h4
    (Prod.ext (Fin.ext (congrArg (fun e => e z) h)) (Fin.ext (congrArg (fun e => e w) h)))))

variable {I : Type*} [Fintype I]

/-- Encoding a finite coefficient list as a scalar polynomial. -/
noncomputable def encode (e : I → Exponent) : (I → K) →+ Poly K :=
  AddMonoidHom.mk' (fun a => ∑ i, monomial (e i) (a i))
    (by intro a b; simp [Finset.sum_add_distrib])

theorem encode_apply (e : I → Exponent) (a : I → K) :
    encode e a = ∑ i, monomial (e i) (a i) := rfl

theorem encode_coeff {e : I → Exponent} (he : Function.Injective e) (a : I → K) (i : I) :
    (encode e a).coeff (e i) = a i := by
  classical
  simp only [encode_apply, coeff_sum, coeff_monomial, he.eq_iff]
  simp

theorem encode_inj {e : I → Exponent} (he : Function.Injective e) :
    Function.Injective (encode (K := K) e) := by
  intro a b hab
  funext i
  rw [← encode_coeff he a i, ← encode_coeff he b i, hab]

theorem encode_support {e : I → Exponent} {a : I → K} {j : Exponent}
    (h : j ∈ (encode e a).support) : ∃ i, j = e i := by
  rw [encode_apply] at h
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (support_sum h)
  exact ⟨i, Finset.mem_singleton.mp (support_monomial_subset hi)⟩

/-- The low coefficient list retains the full base triangle and two positive intervals. -/
noncomputable def truncate (n d : ℕ) : Poly K →+ (Grid n d → K) :=
  AddMonoidHom.mk' (fun f i => f.coeff (gridExp i))
    (by intro f g; funext i; simp)

def InBox (n d : ℕ) (f : Poly K) : Prop :=
  ∀ e ∈ f.support, e x + e y < n ∧ e z < d ∧ e w < d

theorem truncate_ext {f g : Poly K} (hf : InBox n d f) (hg : InBox n d g)
    (h : truncate n d f = truncate n d g) : f = g := by
  apply MvPolynomial.ext
  intro e
  by_cases eh : e x + e y < n ∧ e z < d ∧ e w < d
  · obtain ⟨i, rfl⟩ := gridExp_surj eh.1 eh.2.1 eh.2.2
    exact congrFun h i
  · rw [notMem_support_iff.mp (mt (hf e) eh), notMem_support_iff.mp (mt (hg e) eh)]

def Bounds (p m n : ℕ) (f : Poly K) : Prop :=
  ∀ e ∈ f.support, e z < 3200 ∧ e w < 3200 ∧
    (e x + p * e z)*n + (e y + p * e w)*m ≤ 375*p*m*n

private theorem row_bound {h v : ℕ} (r : Fin (h*p)) (t : Fin 3200) :
    h*p*v + r.val + p*t.val ≤ (v+1)*h*p + 3200*p := by
  have ht : p*t.val ≤ p*3200 := Nat.mul_le_mul_left _ t.isLt.le
  calc
    _ ≤ h*p*v + h*p + p*3200 :=
      Nat.add_le_add (Nat.add_le_add_left r.isLt.le _) ht
    _ = _ := by ring

set_option maxRecDepth 4096 in
theorem source_bounds {m : ℕ}
    (hm : 1000 ≤ m) (hn : 1000 ≤ n) (hh₁ : 50*h₁ ≤ 51*m) (hh₂ : 50*h₂ ≤ 51*n)
    (a : Source p h₁ h₂ → K) : Bounds p m n (encode sourceExp a) := by
  intro e he
  obtain ⟨i, hi⟩ := encode_support (K := K) (I := Source p h₁ h₂) (e := sourceExp) (a := a) (j := e) he
  rw [hi]
  simp only [sourceExp, exponent_x, exponent_y, exponent_z, exponent_w]
  refine ⟨i.2.2.2.1.isLt, i.2.2.2.2.isLt, ?_⟩
  exact joint_weight hm hn hh₁ hh₂ (triangular i.1)
    (row_bound i.2.1 i.2.2.2.1) (row_bound i.2.2.1 i.2.2.2.2)

/-- Evaluation of a single four-variable monomial in the fixed coordinate order. -/
theorem monomial_eval (φ : K →+* R) (t : Point R) (i : Exponent) (a : K) :
    eval₂Hom φ t (monomial i a) =
      φ a * (t x ^ i x * (t y ^ i y * (t z ^ i z * t w ^ i w))) := by
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by intro; exact pow_zero _), slot_univ]
  simp

end Singmaster.Contact

