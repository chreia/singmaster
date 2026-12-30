module

public import Pascal.Products.System
public import Pascal.Products.Height

/-!
# The ordinary four-coordinate construction on sparse pairs

The excess lengths are the lower indices divided by r and rounded down.
For each fixed helper precision v and polynomial modulus exponent p,
all sufficiently sparse pairs satisfy the rank, dimension, congruence
and height estimates simultaneously. The arithmetic threshold is
independent of the number of repetitions and the jet order.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {n m n' m' r p v t e L k u J C D a R : ℕ}

/-- One sufficient lower bound on the smaller width and both exponents. -/
def ordinaryThreshold (r p e v : ℕ) : ℕ :=
  4 + 2*r + 2*helperExponent p e v + 2^(expThreshold (2*helperExponent p e v))

theorem threshold_window (hr : 0 < r)
    (hm : ordinaryThreshold r p e v ≤ m)
    (hf : m^(ordinaryThreshold r p e v) ≤ n) : Window n m (m/r) r := by
  have h₁ : 4 ≤ m :=
    (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm))
  have h₂ : 2*r ≤ ordinaryThreshold r p e v :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  exact Window.of_far hr h₁ (by omega)
    ((Nat.pow_le_pow_right (by omega : 0 < m) h₂).trans hf)

/-- All ordinary matrices use the fixed indices determined by the two short windows. -/
def OrdinarySystem (h : Left t n m) (h' : Left t n' m')
    (r p v e L k u J C D a R : ℕ) : Prop :=
  let b := m/r
  let b' := m'/r
  let M := m+b
  let N := m'+b'
  let g := targetGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r) ℤ
  M ≤ N ∧
    OrdinaryShape (b+1) (b'+1) M N e L k u J C D (rowConstant r e L C D R) ∧
    OrdinaryTarget g M N e L k u J C D a t ∧
    ∀ (q : ℕ) (hlo : bits t ≤ q), q ≤ bits t ^ p → ∀ hc : q.Coprime t,
      OrdinaryHelper g
        (helperGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r) ℤ
          ((Nat.succ_pos _).trans_le hlo) hc) M N e L k u J C D v t q

theorem ordinary_system (h : Left t n m) (h' : Left t n' m') (hmm : m ≤ m')
    (he : 0 < e) (ha : 6*D ≤ a) (h₁ : 2*a+1 ≤ r) (h₂ : 2*e+1 ≤ r)
    (hm : ordinaryThreshold r p e v ≤ m)
    (hf : m^(ordinaryThreshold r p e v) ≤ n)
    (hf' : m'^(ordinaryThreshold r p e v) ≤ n')
    (budget : Budget L k u J C D) (hu : u ≤ R*(J+1)) :
    OrdinarySystem h h' r p v e L k u J C D a R := by
  have hr : 2 ≤ r := by omega
  have hpos : 0 < r := by omega
  have w := threshold_window hpos hm hf
  have w' := threshold_window hpos (hm.trans hmm) hf'
  have hMN : m + m/r ≤ m' + m'/r := Nat.add_le_add hmm (Nat.div_le_div_right hmm)
  refine ⟨hMN, ordinary_shape h.1.1 h'.1.1 hpos he budget hu,
    ordinary_target h h' w w' he h₁ h₂ budget ha, ?_⟩
  intro q hlo hq hc
  apply ordinary_helper h h' _ _ he hlo hc budget
  have hR : max (m + m/r) (m' + m'/r) ≤ 2*m' := by
    rw [max_eq_right hMN]
    have := Nat.div_le_self m' r
    omega
  have hl : 2^(expThreshold (2*helperExponent p e v)) ≤ m' :=
    (Nat.le_add_left _ _).trans (hm.trans hmm)
  have hb : 2*helperExponent p e v ≤ ordinaryThreshold r p e v :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact helperBase_le_of_far h' w' hr hR hq hl ((Nat.pow_le_pow_right h'.1.1 hb).trans hf')

/-- The same fixed threshold gives the data for every admissible choice of
block count, error count, block power and order on the tail of a sequence. -/
theorem eventually_ordinary {t n m n' m' : ℕ → ℕ}
    (hg : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, B ≤ m i)
    (hmm : ∀ i, m i < m' i)
    (hn : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m i ^ B < n i)
    (hn' : ∀ B : ℕ, ∃ I : ℕ, ∀ i ≥ I, m' i ^ B < n' i)
    (h : ∀ i, Left (t i) (n i) (m i)) (h' : ∀ i, Left (t i) (n' i) (m' i))
    (he : 0 < e) (ha : 6*D ≤ a) (h₁ : 2*a+1 ≤ r) (h₂ : 2*e+1 ≤ r)
    (p v C R : ℕ) :
    ∃ I : ℕ, ∀ i ≥ I, ∀ L k u J : ℕ, Budget L k u J C D → u ≤ R*(J+1) →
      OrdinarySystem (h i) (h' i) r p v e L k u J C D a R := by
  let B := ordinaryThreshold r p e v
  obtain ⟨I, hi⟩ := hg B
  obtain ⟨J, hj⟩ := hn B
  obtain ⟨K, hk⟩ := hn' B
  refine ⟨max I (max J K), ?_⟩
  intro i him L k u z budget hu
  exact ordinary_system (h i) (h' i) (hmm i).le he ha h₁ h₂ (hi i (by omega))
    (hj i (by omega)).le (hk i (by omega)).le budget hu

end Singmaster.Products
