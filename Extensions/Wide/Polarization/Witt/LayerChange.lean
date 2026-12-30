module

public import Wide.Polarization.Witt.LayerGrade
public import Wide.Polarization.Witt.Shape

/-!
# Separating, shifting and rejoining the two polynomial layers
-/

@[expose] public section

noncomputable section
namespace Singmaster.Polarization.Witt

open Singmaster.Graph MvPolynomial

variable {ι σ K R : Type} [CommRing K] [CommRing R] {p n : ℕ}

/-- An outer monomial and its inner coefficient both contribute to degree. -/
theorem Grade.apply_monomial (g : Grade R) (w : ι → ℕ) (φ : MvPolynomial ι K →+* R)
    {c : K} (hc : g.atDeg n (φ (C c))) (hx : ∀ i, g.atDeg (w i) (φ (X i)))
    (d : ι →₀ ℕ) : g.atDeg (n + Finsupp.weight w d) (φ (monomial d c)) := by
  induction d using Finsupp.induction₂ with
  | zero => rw [map_zero, add_zero]; exact hc
  | add_single i b d _ _ ih =>
    rw [monomial_add_single, map_mul, map_pow, map_add, Finsupp.weight_single,
      smul_eq_mul, ← add_assoc]
    exact g.mul ih (g.pow (hx i) b)

abbrev Stratified (p n : ℕ) (F : Layer ι σ K) :=
  Joint (fun _ => p) (fun _ => 1) n F

theorem apply_layers (g : Grade R) (φ : Layer ι σ K →+* R) {F : Layer ι σ K}
    (h : Stratified p n F)
    (hc : ∀ {r : ℕ} {G : MvPolynomial σ K}, G.IsHomogeneous r → g.atDeg r (φ (C G)))
    (hx : ∀ i, g.atDeg p (φ (X i))) : g.atDeg n (φ F) := by
  rw [F.as_sum, map_sum]
  apply g.sum
  intro d hd
  obtain ⟨r,hr,hdr⟩ := h.slice one_pos (mem_support_iff.mp hd)
  rw [mul_one, add_comm] at hdr
  rw [← hdr]
  exact g.apply_monomial _ _ (hc hr) hx d

def separate : Scalar ι K →+* Layer ι ι K :=
  eval₂Hom (C.comp C) (fun j => if j.2 then X j.1 else C (X j.1))

def rejoin : Layer ι ι K →+* Scalar ι K :=
  eval₂Hom (slot false).toRingHom (fun i => X (i,true))

/-- Subtract the drift in the positive generators before acting on the base. -/
def correct (W : ι → MvPolynomial σ K) : Layer ι σ K →+* Layer ι σ K :=
  eval₂Hom C (fun i => X i - C (W i))

@[simp] theorem separate_C (a : K) :
    separate (ι := ι) (C a) = C (C a) := eval₂Hom_C _ _ _

@[simp] theorem separate_base (i : ι) :
    separate (K := K) (X (i,false)) = C (X i) := eval₂Hom_X' _ _ _

@[simp] theorem separate_top (i : ι) :
    separate (K := K) (X (i,true)) = X i := eval₂Hom_X' _ _ _

@[simp] theorem rejoin_C (G : MvPolynomial ι K) :
    rejoin (C G) = slot false G := eval₂Hom_C _ _ _

@[simp] theorem rejoin_X (i : ι) :
    rejoin (K := K) (X i) = X (i,true) := eval₂Hom_X' _ _ _

@[simp] theorem correct_C (W : ι → MvPolynomial σ K) (G : MvPolynomial σ K) :
    correct W (C G) = C G := eval₂Hom_C _ _ _

@[simp] theorem correct_X (W : ι → MvPolynomial σ K) (i : ι) :
    correct W (X i) = X i - C (W i) := eval₂Hom_X' _ _ _

theorem layer_smul (a : K) (F : Layer ι σ K) :
    a • F = C (C a) * F := by
  apply MvPolynomial.ext
  intro d
  rw [coeff_smul, coeff_C_mul, smul_eq_C_mul]

theorem separate_smul (a : K) (F : Scalar ι K) :
    separate (a • F) = a • separate F := by
  rw [smul_eq_C_mul, map_mul, separate_C, layer_smul]

theorem correct_smul (a : K) (W : ι → MvPolynomial σ K) (F : Layer ι σ K) :
    correct W (a • F) = a • correct W F := by
  rw [layer_smul, map_mul, correct_C, layer_smul]

theorem rejoin_smul (a : K) (F : Layer ι ι K) :
    rejoin (a • F) = a • rejoin F := by
  rw [layer_smul, map_mul, rejoin_C, slot_C, smul_eq_C_mul]

theorem separate_grade {F : Scalar ι K} (h : F.IsWeightedHomogeneous (weight p) n) :
    Stratified p n (separate F) := by
  apply (nested K _ _).subst h
  · intro r
    rw [separate_C]
    exact joint_C _ (isWeightedHomogeneous_C _ _)
  · rintro ⟨i,b⟩
    cases b
    · rw [separate_base]
      exact joint_C _ (isWeightedHomogeneous_X _ _ _)
    · rw [separate_top]
      exact joint_X _ _ _

theorem rejoin_grade {F : Layer ι ι K} (h : Stratified p n F) :
    (rejoin F).IsWeightedHomogeneous (weight p) n := by
  apply apply_layers (plain K _) _ h
  · intro r G hG
    rw [rejoin_C]
    apply (plain K _).subst hG
    · intro c
      change (slot false (C c : MvPolynomial ι K)).IsWeightedHomogeneous (weight p) 0
      rw [slot_C]
      exact isWeightedHomogeneous_C _ _
    · intro i
      change (slot false (X i : MvPolynomial ι K)).IsWeightedHomogeneous (weight p) 1
      rw [slot_X]
      exact isWeightedHomogeneous_X _ _ _
  · intro i
    rw [rejoin_X]
    exact isWeightedHomogeneous_X _ (weight p) (i,true)

theorem correct_grade {F : Layer ι σ K} {W : ι → MvPolynomial σ K}
    (h : Stratified p n F) (hw : ∀ i, (W i).IsHomogeneous p) :
    Stratified p n (correct W F) := by
  let g := nested K (fun _ : ι => p) (fun _ : σ => 1)
  apply apply_layers g _ h
  · intro r G hG
    rw [correct_C]
    exact joint_C _ hG
  · intro i
    rw [correct_X, sub_eq_add_neg]
    exact g.add (joint_X _ _ _) (g.neg (joint_C _ (hw i)))

theorem separate_slot_base (G : MvPolynomial ι K) :
    separate (slot false G) = C G := by
  induction G using MvPolynomial.induction_on <;> simp_all

theorem separate_slot_top (G : MvPolynomial ι K) :
    separate (slot true G) = MvPolynomial.map C G := by
  induction G using MvPolynomial.induction_on <;> simp_all

end Singmaster.Polarization.Witt

