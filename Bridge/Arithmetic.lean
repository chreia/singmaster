module

public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicCycleLowerBound
public import P.Framework.TensorValuations.LiouvilleFlats.NonemptyLiouvilleFlatCertificate
public import P.Framework.TensorValuations.LabelSpaceGeometry.VleftIdentity
public import P.Framework.FlatPrimeFunctionals.PadicTensorValuations.LogBound
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MaximalIdealIdentity
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MulActionElimCondition
import P.Framework.TensorValuations.LabelSpaceGeometry.FlatHG

@[expose] public section

open ArithmeticProofFramework ArithmeticProofFramework.FlatRealization
open ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Finset
noncomputable section

namespace Singmaster.Arithmetic

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {X : V → Type} [∀ v, Fintype (X v)]

theorem certificate : Nonempty LiouvilleFlatCertificate :=
  DyadicCycleBound.dyadicCycleLowerBound.nonempty_liouvilleFlatCertificate

/-- Retaining the legs at one common translate can only decrease the value. -/
theorem duplicate_lower (G : Flat) (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) :
    PolynomialVleftCondition G T y 0 := by
  intro A _ _ _ k
  let a : A := Classical.arbitrary A
  rw [zero_mul, add_zero, ← G.evalIdentity_10 (labelledTensor T y) (k a)]
  change G.val (labelledTensor T (fun v => y v + k a)) ≤ _
  rw [polynomialEqEvalIdentity_2, polynomialEqEvalIdentity]
  exact polynomialBoundImpLe G _ fun v => Or.inr ⟨(v, a), rfl, le_rfl⟩

/-- A split of each leg into an ordinary symbol and a symbol whose entropy
is accounted for by duplication. -/
def Priced (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h : ℝ) : Prop :=
  ∃ (D W : V → Type) (_ : ∀ v, Fintype (D v)) (_ : ∀ v, Fintype (W v))
    (e : ∀ v, D v × W v ≃ X v),
    OrdUpdateCondition (fun z => T (fun v => e v (z v))) ord h ∧
    ∀ G : Flat, PolynomialVleftCondition G T y (∑ v, Real.log (Fintype.card (W v)))

theorem ordinary [∀ v, Nonempty (X v)] (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane)
    (ord : V → ℕ) {h : ℝ} (hT : ∀ x, |(T x : ℝ)| ≤ Real.exp h) :
    Priced T y ord (h + ∑ v, Real.log (Fintype.card (X v))) := by
  refine ⟨X, fun _ => Unit, inferInstance, inferInstance, fun v => Equiv.prodPUnit (X v), ?_, ?_⟩
  · refine ⟨fun v _ => (Fintype.card (X v) : ℝ)⁻¹, fun _ _ => by positivity,
      fun _ _ _ _ _ => rfl, ?_, ?_⟩
    · intro v z
      have hc : 0 < (Fintype.card (X v) : ℝ) := by positivity
      simp [hc.ne']
    · intro z
      rw [Real.exp_add, Real.exp_sum, Finset.prod_inv_distrib]
      simp_rw [Real.exp_log (by positivity : 0 < (Fintype.card (X _) : ℝ))]
      rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      exact hT _
  · intro G
    simpa using duplicate_lower G T y


variable {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h : ℝ}

/-- The Liouville comparison in the original alphabets. Heights paid for by
duplication do not appear on the right hand side. -/
theorem Priced.comparison (C : LiouvilleFlatCertificate) (hT : Priced T y ord h)
    (hI : Integral T) (h0 : T ≠ 0)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, X v) → ℚ) (b : ℕ → ℕ)
    {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (labelledTensor (U ℓ) y) ≤ C.F.val (labelledTensor T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.Vleft y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h := by
  obtain ⟨D, W, hD, hW, e, ho, hg⟩ := hT
  let reindex (A : (∀ v, X v) → ℚ) (z : ∀ v, D v × W v) := A fun v => e v (z v)
  have val_eq (A : (∀ v, X v) → ℚ) :
      C.F.val (labelledTensor (reindex A) y) = C.F.val (labelledTensor A y) :=
    C.F.toTensorValuation.congr (ProtectedCondition.of_isomorphic e (fun _ => rfl)) y
  have h0' : reindex T ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp h0
    exact Function.ne_iff.mpr ⟨fun v => (e v).symm (x v), by simpa [reindex] using hx⟩
  have sec : SecNilIsNilpotentSecData (reindex T) y
      (C.F.val (labelledTensor (reindex T) y) - 1) (∑ v, Real.log (Fintype.card (W v))) := by
    intro G _
    exact (PolynomialVleftCondition.castSuccEqLast (S := T) (T := reindex T)
      (fun v => e v) (fun v => (e v).injective) (fun _ => rfl)
      (fun x _ v => (e v).surjective (x v))).mp (hg G)
  have bound := logBound_135 C (T := reindex T) (fun _ => hI _) h0' y ho
    (by norm_num : (0 : ℝ) < 1) sec (R := 1) (by norm_num) (by simp)
    S hS (fun ℓ => reindex (U ℓ)) b (η := η) (κ := κ) (by
      intro ℓ hℓ
      obtain ⟨hI', hc, hval⟩ := hU ℓ hℓ
      refine ⟨fun _ => hI' _, fun _ => hc _, fun hne => ?_⟩
      rw [val_eq, val_eq]
      apply hval
      intro hz
      exact hne (by rw [hz]; rfl)) hκ hη
  simpa using bound

/-- For a single prime the required precision is one. The condition on the prime
depends only on the paid height, regardless of the dimensions of auxiliary legs. -/
theorem Priced.lift (C : LiouvilleFlatCertificate) (hT : Priced T y ord h)
    (hI : Integral T) (h0 : T ≠ 0) {p : ℕ} (hp : p.Prime) (hlarge : 2 * h < Real.log p)
    {L : (∀ v, X v) → ℚ} (hL : Integral L) (hc : ∀ x, ∃ n : ℤ, T x - L x = p * n) :
    L ≠ 0 ∧ C.F.val (labelledTensor T y) - (2 * (Flat.Vleft y * Real.log 4) + 1) <
      C.F.val (labelledTensor L y) := by
  by_contra bad
  have bound := hT.comparison C hI h0 {p} (by simpa using hp) (fun _ => L) (fun _ => 1)
    (η := 2 * (Flat.Vleft y * Real.log 4) + 1) (κ := 1/2) (by
      intro ℓ hℓ
      obtain rfl := Finset.mem_singleton.mp hℓ
      exact ⟨hL, by simpa using hc, fun hne => le_of_not_gt fun hlt => bad ⟨hne, hlt⟩⟩)
    (by constructor <;> norm_num) (by linarith)
  simp at bound
  linarith

variable {Y : V → Type} [∀ v, Fintype (Y v)] {U : (∀ v, Y v) → ℚ} {h' : ℝ}

omit [Nonempty V] in
theorem Priced.mul (hT : Priced T y ord h) (hU : Priced U y ord h') (ht : T ≠ 0) (hu : U ≠ 0) :
    Priced (tensorKroneckerProduct T U) y ord (h + h') := by
  obtain ⟨D, W, hD, hW, e, ho, hg⟩ := hT
  obtain ⟨D', W', hD', hW', e', ho', hg'⟩ := hU
  refine ⟨fun v => D v × D' v, fun v => W v × W' v, inferInstance, inferInstance,
    fun v => (Equiv.prodProdProdComm _ _ _ _).trans ((e v).prodCongr (e' v)), ?_, ?_⟩
  · exact ProdSumUnusedSectionVarsTheory.ordInProof_7 ho ho'
  · intro G
    obtain ⟨x, _⟩ := Function.ne_iff.mp ht
    obtain ⟨x', _⟩ := Function.ne_iff.mp hu
    have (v : V) : Nonempty (W v) := ⟨((e v).symm (x v)).2⟩
    have (v : V) : Nonempty (W' v) := ⟨((e' v).symm (x' v)).2⟩
    convert PolynomialVleftCondition.kroneckerMapEqTrace ht hu (hg G) (hg' G) using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private structure Split (M : Type) [Fintype M] (P : Prop) [Decidable P] where
  D : Type
  W : Type
  [d : Fintype D]
  [w : Fintype W]
  e : D × W ≃ M
  dCard : P → Fintype.card D = 1
  wCard : Fintype.card W = if P then Fintype.card M else 1

private def splitAt (M : Type) [Fintype M] (P : Prop) [Decidable P] : Split M P := by
  by_cases hp : P
  · exact { D := Unit, W := M, e := Equiv.punitProd M,
            dCard := by simp, wCard := by simp [hp] }
  · exact { D := M, W := Unit, e := Equiv.prodPUnit M,
            dCard := by simp [hp], wCard := by simp [hp] }

omit [Nonempty V] in
/-- On a diagonal only the least leg carries a free symbol. The outside legs
are also free, and all remaining symbols are determined by that first leg. -/
theorem diagonal (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane)
    (hinj : Function.Injective ord) : Priced (equalityTensor (A := M) S) y ord 0 := by
  classical
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image ord hS
  let F := insert i Sᶜ
  let A := fun v => splitAt M (v ∈ F)
  let D := fun v => (A v).D
  let W := fun v => (A v).W
  let _ : ∀ v, Fintype (D v) := fun v => (A v).d
  let _ : ∀ v, Fintype (W v) := fun v => (A v).w
  let e : ∀ v, D v × W v ≃ M := fun v => (A v).e
  have past {v : V} (hv : v ∉ F) : v ∈ S ∧ i ≠ v ∧ ord i < ord v := by
    simp only [F, mem_insert, mem_compl, not_or, not_not] at hv
    exact ⟨hv.2, Ne.symm hv.1, (hmin v hv.2).lt_of_ne (fun h => hv.1 (hinj h.symm))⟩
  refine ⟨D, W, inferInstance, inferInstance, e, ?_, ?_⟩
  · let prob (v : V) (x : ∀ v, D v × W v) : ℝ :=
      if v ∈ F then 1 else if (x v).1 = ((e v).symm (e i (x i))).1 then 1 else 0
    refine ⟨prob, fun v x => by unfold prob; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · intro v x x' hv h
      by_cases hf : v ∈ F
      · simp [prob, hf]
      simp only [prob, ite_eq_right hf, hv, h i (past hf).2.2]
    · intro v x
      by_cases hf : v ∈ F
      · have hd : Fintype.card (D v) = 1 := (A v).dCard hf
        simp [prob, hf, hd]
      · simp [prob, hf, Function.update_of_ne (past hf).2.1]
    · intro x
      simp only [equalityTensor]
      split_ifs with hc
      · have hone (v : V) : prob v x = 1 := by
          by_cases hf : v ∈ F
          · simp [prob, hf]
          simp only [prob, ite_eq_right hf, ← hc v (past hf).1 i hi, Equiv.symm_apply_apply, ite_true]
        simp [hone]
      · simp only [Rat.cast_zero, abs_zero, Real.exp_zero, one_mul]
        exact prod_nonneg fun v _ => by unfold prob; split_ifs <;> norm_num
  · intro G
    have hsum : (∑ v, Real.log (Fintype.card (W v))) =
        (1 + #Sᶜ) * Real.log (Fintype.card M) := by
      have hw (v : V) : Fintype.card (W v) = if v ∈ F then Fintype.card M else 1 := (A v).wCard
      simp_rw [hw, apply_ite Nat.cast, apply_ite Real.log, Nat.cast_one, Real.log_one]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      simp [F, hi, add_comm]
    rw [hsum]
    exact logCard_6 G hS y

omit [Nonempty V] in
theorem Priced.pow (hT : Priced T y ord h) (ht : T ≠ 0) (n : ℕ) :
    Priced (tensorPower n T) y ord (n * h) := by
  obtain ⟨D, W, hD, hW, e, ho, hg⟩ := hT
  let E (v : V) : (Fin n → D v) × (Fin n → W v) ≃ (Fin n → X v) := {
    toFun := fun z i => e v (z.1 i, z.2 i)
    invFun := fun z => (fun i => (e v).symm (z i) |>.1, fun i => (e v).symm (z i) |>.2)
    left_inv := by intro z; simp
    right_inv := by intro z; simp }
  refine ⟨fun v => Fin n → D v, fun v => Fin n → W v, inferInstance, inferInstance, E, ?_, ?_⟩
  · exact ProdSumUnusedSectionVarsTheory.ordInProof_5 ho n
  · intro G
    convert PolynomialVleftCondition.finrankEqSubmodule ht (hg G) n using 1
    simp [Real.log_pow, Finset.mul_sum]

/-- An auxiliary factor that can be included in every comparison at no
height cost. The order is fixed across all factors. -/
structure Free (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) : Prop where
  int : Integral T
  nz : T ≠ 0
  paid : Priced T y ord 0

omit [Nonempty V] in
theorem Free.diag (M : Type) [Fintype M] [DecidableEq M] [Nonempty M]
    {S : Finset V} (hS : S.Nonempty) (y : V → EuclideanPlane) (hinj : Function.Injective ord) :
    Free (equalityTensor (A := M) S) y ord :=
  ⟨integralInProof_2 S, neIffArbitrary S, diagonal M hS y hinj⟩

omit [Nonempty V] in
theorem Free.mul (hT : Free T y ord) (hU : Free U y ord) :
    Free (tensorKroneckerProduct T U) y ord :=
  ⟨hT.int.kroneckerMapEqTrace hU.int, valueNeZero_9 hT.nz hU.nz,
    by simpa using hT.paid.mul hU.paid hT.nz hU.nz⟩

omit [Nonempty V] in
theorem Free.pow (hT : Free T y ord) (n : ℕ) : Free (tensorPower n T) y ord :=
  ⟨hT.int.finrankEqSubmodule n, valueNeZero_8 hT.nz n, by simpa using hT.paid.pow hT.nz n⟩

/-- A single reduction modulo p suffices even after adjoining auxiliary
diagonals of unbounded cardinality. -/
theorem Priced.cancel (C : LiouvilleFlatCertificate) (hT : Priced T y ord h)
    (hI : Integral T) (h0 : T ≠ 0) (hU : Free U y ord) {p : ℕ} (hp : p.Prime)
    (hlarge : 2 * h < Real.log p) {L : (∀ v, X v × Y v) → ℚ} (hL : Integral L)
    (hc : ∀ x, ∃ n : ℤ, tensorKroneckerProduct T U x - L x = p * n)
    {s : ℝ} (hs : L ≠ 0 → C.F.val (labelledTensor L y) ≤ s + C.F.val (labelledTensor U y)) :
    C.F.val (labelledTensor T y) < s + (2 * (Flat.Vleft y * Real.log 4) + 1) := by
  have hw := hT.mul hU.paid h0 hU.nz
  rw [add_zero] at hw
  obtain ⟨hn, hv⟩ := hw.lift C (hI.kroneckerMapEqTrace hU.int)
    (valueNeZero_9 h0 hU.nz) hp hlarge hL hc
  rw [C.F.mul T U y h0 hU.nz] at hv
  linarith [hs hn]

end Singmaster.Arithmetic
