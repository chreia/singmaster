module

public import Wide.Polarization.Witt.Primitives

/-!
# The triangular image of the two differential generators
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K : Type} [CommRing K] {p : ℕ} [Fact p.Prime]

/-- Regard an ordinary polynomial as using just one slot. -/
def slot (t : Bool) : MvPolynomial ι K →ₐ[K] Scalar ι K :=
  rename (fun i => (i,t))

@[simp] theorem slot_X (t : Bool) (i : ι) :
    slot t (X i : MvPolynomial ι K) = X (i,t) := rename_X _ _

@[simp] theorem slot_C (t : Bool) (a : K) :
    slot (ι := ι) t (C a) = C a := rename_C _ _

/-- Suppress the positive slot. -/
def keepBase : Scalar ι K →ₐ[K] MvPolynomial ι K :=
  aeval (fun j => if j.2 then 0 else X j.1)

omit [Fact p.Prime] in
theorem keepBase_homogeneous {N : ℕ} {F : Scalar ι K}
    (h : F.IsWeightedHomogeneous (weight p) N) : (keepBase F).IsHomogeneous N := by
  apply (plain K 1).subst h
  · intro r
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, keepBase, aeval_C,
      algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  · rintro ⟨i,b⟩
    change (keepBase (X (i,b) : Scalar ι K)).IsHomogeneous _
    rw [keepBase, aeval_X]
    cases b
    · exact isHomogeneous_X _ _
    · exact isWeightedHomogeneous_zero _ _ _

theorem exponent_single {d : ι × Bool →₀ ℕ} {j : ι × Bool}
    (hd : Finsupp.weight (weight p) d ≤ weight p j) (hj : d j ≠ 0) :
    d = Finsupp.single j 1 := by
  have h := Finsupp.weight_sub_single_add (w := weight p) hj
  have he := exponent_zero (p := p) (d := d - Finsupp.single j 1) (by omega)
  have hl : Finsupp.single j 1 ≤ d := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hj)
  have hx := tsub_add_cancel_of_le hl
  rwa [he, zero_add, eq_comm] at hx


theorem only_base {F : Scalar ι K} (h : ∀ d ∈ F.support, ∀ i, d (i,true) = 0) :
    slot false (keepBase F) = F := by
  rw [F.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [monomial_eq, map_mul, map_mul, keepBase, aeval_C, algebraMap_eq, slot_C]
  congr 1
  rw [Finsupp.prod, map_prod, map_prod]
  refine Finset.prod_congr rfl ?_
  rintro ⟨i,b⟩ hi
  rw [map_pow, aeval_X]
  cases b
  · simp
  · exact ((Finsupp.mem_support_iff.mp hi) (h d hd i)).elim

variable [Fintype ι] [Fintype σ] {A : σ → ι → ℤ}

omit [Fact p.Prime] [Fintype ι] in
theorem slot_form_homogeneous (A : σ → ι → ℤ) (i : ι) (t : Bool) :
    (slot t (Linear.form K A i)).IsWeightedHomogeneous (weight p) (weight p (i,t)) := by
  rw [Linear.form, map_sum]
  apply (plain K _).sum
  intro b _
  rw [map_mul, slot_C, slot_X]
  have h := (isWeightedHomogeneous_C (weight p) (A b i : K)).mul
    (isWeightedHomogeneous_X K (weight p) (b,t))
  rw [zero_add] at h
  exact h

omit [Fintype ι] in
theorem slot_form_coeff (A : σ → ι → ℤ) (i : ι) (t : Bool) (b : σ) :
    (slot t (Linear.form K A i)).coeff (Finsupp.single (b,t) 1) = (A b i : K) := by
  classical
  rw [Linear.form, map_sum, coeff_sum]
  simp only [map_mul, slot_C, slot_X, coeff_C_mul, coeff_X,
    Finsupp.single_left_inj one_ne_zero, Prod.mk.injEq, and_true]
  simp

theorem Represents.base {V : Scalar σ (ZMod p)} {i : ι}
    (h : Represents A p (i,false) V) :
    V = slot false (Linear.form (ZMod p) A i) := by
  apply sub_eq_zero.mp
  have hg := h.homog.sub (slot_form_homogeneous A i false)
  apply MvPolynomial.eq_zero_iff.mpr
  intro d
  by_contra hn
  have hd : Finsupp.weight (weight p) d = 1 := hg hn
  obtain ⟨⟨b,t⟩,hb⟩ : ∃ j, d j ≠ 0 := by
    by_contra! hh
    have : d = 0 := by ext j; exact hh j
    simp [this] at hd
  have hl : Finsupp.weight (weight p) d ≤ weight p (b,t) :=
    hd.le.trans (Nat.pos_of_ne_zero (weight_ne_zero _))
  have he := exponent_single hl hb
  rw [he, Finsupp.weight_single, one_smul] at hd
  cases t
  · apply hn
    simp [he, h.linear b, slot_form_coeff]
  · exact (Fact.out : p.Prime).ne_one hd

theorem Represents.top {V : Scalar σ (ZMod p)} {i : ι}
    (h : Represents A p (i,true) V) :
    ∃ W : MvPolynomial σ (ZMod p), W.IsHomogeneous p ∧
      V = slot true (Linear.form (ZMod p) A i) + slot false W := by
  let U := slot true (Linear.form (ZMod p) A i)
  have hg : (V-U).IsWeightedHomogeneous (weight p) p :=
    h.homog.sub (slot_form_homogeneous A i true)
  refine ⟨keepBase (V-U), keepBase_homogeneous hg, ?_⟩
  have he : slot false (keepBase (V-U)) = V-U := by
    apply only_base
    intro d hd b
    by_contra hn
    rw [mem_support_iff] at hd
    have hh := exponent_single (show Finsupp.weight (weight p) d ≤ weight p (b,true)
      from (hg hd).le) hn
    exact hd (by simp [hh,U,h.linear b,slot_form_coeff])
  change V = U + slot false (keepBase (V-U))
  rw [he, add_sub_cancel]

end Singmaster.Polarization.Witt

