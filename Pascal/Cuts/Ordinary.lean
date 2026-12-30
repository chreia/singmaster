module

public import Pascal.Cuts.Three
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Coefficient spaces of ordinary features

A single polynomial product supplies both global outer bounds before
translation. At one center, coefficient extraction only sees exponents
below the prescribed order, giving the smaller local dimensions.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open MvPolynomial Finset

variable {K θ A B : Type*} [Field K]

def shift (z : θ → K) : MvPolynomial θ K →+* MvPolynomial θ K :=
  eval₂Hom C (fun i => C (z i) + X i)

theorem shift_C (z : θ → K) (a : K) : shift z (C a) = C a :=
  eval₂Hom_C _ _ _

def truncate (W : Finset (θ →₀ ℕ)) (f : MvPolynomial θ K) :=
  ∑ u ∈ W, C (f.coeff u) * monomial u 1

theorem truncate_eq {W : Finset (θ →₀ ℕ)} {f : MvPolynomial θ K} (hf : f.support ⊆ W) :
    truncate W f = f := by
  unfold truncate
  simp only [C_mul_monomial,mul_one]
  refine Eq.trans (sum_subset hf ?_).symm (support_sum_monomial_coeff f)
  intro u _ hu
  have hh : f.coeff u = 0 := by simpa [MvPolynomial.mem_support_iff] using hu
  simp [hh]

theorem truncate_coeff {W : Finset (θ →₀ ℕ)} (f : MvPolynomial θ K)
    {u : θ →₀ ℕ} (hu : u ∈ W) : (truncate W f).coeff u = f.coeff u := by
  classical
  simp [truncate, coeff_monomial, hu]

theorem truncate_mul {W : Finset (θ →₀ ℕ)} (f g : MvPolynomial θ K) {q : θ →₀ ℕ}
    (hq : ∀ u ≤ q, u ∈ W) : (truncate W f * g).coeff q = (f*g).coeff q := by
  classical
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro d hd
  have hu : d.1 ≤ q := (le_self_add.trans_eq (mem_antidiagonal.mp hd))
  rw [truncate_coeff f (hq _ hu)]

theorem global_coeff (W : Finset (θ →₀ ℕ)) (P : A → MvPolynomial θ K)
    (Q : B → MvPolynomial θ K) (z : B → θ → K) (e : B → θ →₀ ℕ)
    (hs : ∀ x, (P x).support ⊆ W) :
    RankLE (fun x y => (shift (z y) (P x * Q y)).coeff (e y)) W.card := by
  rw [← Fintype.card_coe W]
  apply RankLE.of_fintype (fun x (u : W) => (P x).coeff u.val)
    (fun u y => (shift (z y) (monomial u.val 1 * Q y)).coeff (e y))
  intro x y
  rw [Finset.sum_coe_sort W (fun u => (P x).coeff u *
    (shift (z y) (monomial u 1 * Q y)).coeff (e y))]
  conv_lhs => rw [← truncate_eq (hs x), truncate, Finset.sum_mul, map_sum, coeff_sum]
  simp only [mul_assoc, map_mul, shift_C, coeff_C_mul]

theorem local_coeff (W : Finset (θ →₀ ℕ)) (P : A → MvPolynomial θ K)
    (Q : B → MvPolynomial θ K) (z : θ → K) (e : B → θ →₀ ℕ)
    (hs : ∀ y u, u ≤ e y → u ∈ W) :
    RankLE (fun x y => (shift z (P x * Q y)).coeff (e y)) W.card := by
  rw [← Fintype.card_coe W]
  apply RankLE.of_fintype (fun x (u : W) => (shift z (P x)).coeff u.val)
    (fun u y => (monomial u.val 1 * shift z (Q y)).coeff (e y))
  intro x y
  rw [Finset.sum_coe_sort W (fun u => (shift z (P x)).coeff u *
    (monomial u (1 : K) * shift z (Q y)).coeff (e y))]
  conv_lhs => rw [map_mul, ← truncate_mul _ _ (hs y), truncate, Finset.sum_mul, coeff_sum]
  simp only [mul_assoc, coeff_C_mul]


variable {Λ J L P R S : Type*}

/-- The order index can be any type mapping into the lower set of
admissible exponents. The same increment is used at all four corners. -/
def features (z : Λ → θ → K) (e : J → θ →₀ ℕ) (F : L → MvPolynomial θ K)
    (G : P → MvPolynomial θ K) (H : R → MvPolynomial θ K) (U : S → MvPolynomial θ K) :
    Features K Λ J L P R S :=
  fun l j a b c d => (shift (z l) ((F a * G b) * (H c * U d))).coeff (e j)

theorem feature_slices (z : Λ → θ → K) (e : J → θ →₀ ℕ) (F : L → MvPolynomial θ K)
    (G : P → MvPolynomial θ K) (H : R → MvPolynomial θ K) (U : S → MvPolynomial θ K)
    (W₁ W₂ W : Finset (θ →₀ ℕ))
    (h₁ : ∀ a b, (F a * G b).support ⊆ W₁)
    (h₂ : ∀ c d, (H c * U d).support ⊆ W₂)
    (he : ∀ j u, u ≤ e j → u ∈ W) :
    Slices (features z e F G H U) W₁.card W₂.card W.card := by
  constructor
  · exact global_coeff W₁ (fun x : L × P => F x.1 * G x.2)
      (fun q : Λ × J × R × S => H q.2.2.1 * U q.2.2.2)
      (fun q => z q.1) (fun q => e q.2.1) (fun _ => h₁ _ _)
  · apply (global_coeff W₂ (fun x : R × S => H x.1 * U x.2)
      (fun q : Λ × J × L × P => F q.2.2.1 * G q.2.2.2)
      (fun q => z q.1) (fun q => e q.2.1) (fun _ => h₂ _ _)).congr
    intro x q
    unfold features
    rw [mul_comm]
  · intro l
    exact local_coeff W (fun x : L × P => F x.1 * G x.2)
      (fun q : J × R × S => H q.2.1 * U q.2.2)
      (z l) (fun q => e q.1) (fun _ => he _)
  · intro l
    apply (local_coeff W (fun x : P × S => G x.1 * U x.2)
      (fun q : J × L × R => F q.2.1 * H q.2.2)
      (z l) (fun q => e q.1) (fun _ => he _)).congr
    intro x q
    unfold features
    congr 2
    ac_rfl

variable [Fintype θ] [DecidableEq θ]

def box (d : θ → ℕ) : Finset (θ →₀ ℕ) := Iic (Finsupp.equivFunOnFinite.symm d)

theorem box_card (d : θ → ℕ) :
    (box d).card = ∏ j, (d j + 1) := by
  rw [box, Finsupp.card_Iic]
  simp only [Nat.card_Iic]
  apply prod_subset (subset_univ _)
  intro j _ hj
  have hz : (Finsupp.equivFunOnFinite.symm d) j = 0 := by
    simpa only [Finsupp.mem_support_iff, not_ne_iff] using hj
  rw [hz, zero_add]

theorem support_two {d : θ → ℕ} {F G : MvPolynomial θ K}
    (hF : ∀ j, F.degreeOf j ≤ d j) (hG : ∀ j, G.degreeOf j ≤ d j) :
    (F*G).support ⊆ box (fun j => 2*d j) := by
  intro u hu
  rw [box, mem_Iic, Finsupp.le_def]
  intro j
  change u j ≤ 2*d j
  rw [two_mul]
  exact (le_degreeOf_of_mem_support j hu).trans
    ((degreeOf_mul_le j F G).trans (Nat.add_le_add (hF j) (hG j)))

theorem slices_of_degree (z : Λ → θ → K) (e : J → θ →₀ ℕ) (F : L → MvPolynomial θ K)
    (G : P → MvPolynomial θ K) (H : R → MvPolynomial θ K) (U : S → MvPolynomial θ K)
    (d : θ → ℕ) (W : Finset (θ →₀ ℕ))
    (hF : ∀ a j, (F a).degreeOf j ≤ d j) (hG : ∀ b j, (G b).degreeOf j ≤ d j)
    (hH : ∀ c j, (H c).degreeOf j ≤ d j) (hU : ∀ r j, (U r).degreeOf j ≤ d j)
    (he : ∀ j u, u ≤ e j → u ∈ W) :
    Slices (features z e F G H U) (∏ j, (2*d j + 1)) (∏ j, (2*d j + 1)) W.card := by
  have h := feature_slices z e F G H U _ _ W
    (fun a b => support_two (hF a) (hG b)) (fun c r => support_two (hH c) (hU r)) he
  rwa [box_card] at h


/-- All ordinary multi-indices of total order at most n. -/
def orders (θ : Type*) [Finite θ] (n : ℕ) : Finset (θ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le n).toFinset

omit [DecidableEq θ] in
theorem mem_orders {u : θ →₀ ℕ} {n : ℕ} :
    u ∈ orders θ n ↔ u.degree ≤ n := by simp [orders]

omit [DecidableEq θ] in
theorem lower_orders (n : ℕ) (j : ↥(orders θ n)) (u : θ →₀ ℕ) (hu : u ≤ j.val) :
    u ∈ orders θ n :=
  mem_orders.mpr ((Finsupp.degree_mono hu).trans (mem_orders.mp j.property))

theorem standard_slices (z : Λ → θ → K) (n : ℕ) (F : L → MvPolynomial θ K)
    (G : P → MvPolynomial θ K) (H : R → MvPolynomial θ K) (U : S → MvPolynomial θ K)
    (d : θ → ℕ)
    (hF : ∀ a j, (F a).degreeOf j ≤ d j) (hG : ∀ b j, (G b).degreeOf j ≤ d j)
    (hH : ∀ c j, (H c).degreeOf j ≤ d j) (hU : ∀ r j, (U r).degreeOf j ≤ d j) :
    Slices (features z (fun j : ↥(orders θ n) => j.val) F G H U)
      (∏ j, (2*d j + 1)) (∏ j, (2*d j + 1)) (orders θ n).card :=
  slices_of_degree z _ F G H U d _ hF hG hH hU (lower_orders n)

end Singmaster.Cuts

