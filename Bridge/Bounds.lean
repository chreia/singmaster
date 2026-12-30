module

public import Bridge.Arithmetic

/-!
# Integral upper bounds in the prime field

An upper bound is witnessed by a single integral lift after appending a
factor whose arithmetic height is zero. All auxiliary indices remain at the
same sites. Only the residue tensor participates in the local maps.
-/

@[expose] public section

open ArithmeticProofFramework Finset

noncomputable section
namespace Singmaster.Arithmetic

abbrev Arr {V : Type} (X : V → Type) (R : Type) := (∀ v, X v) → R

variable {V : Type} {X Y Z : V → Type} {R : Type} {p : ℕ}

def pair [Mul R] (T : Arr X R) (U : Arr Y R) : Arr (fun v => X v × Y v) R :=
  fun z => T (fun v => (z v).1) * U (fun v => (z v).2)

def power [CommMonoid R] (n : ℕ) (T : Arr X R) : Arr (fun v => Fin n → X v) R :=
  fun z => ∏ i, T (fun v => z v i)

def extend (T : Arr X ℤ) : Arr X ℚ := fun z => T z
def reduce (p : ℕ) (T : Arr X ℤ) : Arr X (ZMod p) := fun z => T z

theorem extend_int (T : Arr X ℤ) : Integral (extend T) := fun z => ⟨T z, rfl⟩

theorem extend_inj : Function.Injective (extend (X := X)) := by
  intro f g h
  exact funext fun z => Int.cast_injective (congrFun h z : (f z : ℚ) = g z)

@[simp] theorem extend_zero : extend (0 : Arr X ℤ) = 0 := by ext; simp [extend]
@[simp] theorem extend_eq_zero {T : Arr X ℤ} : extend T = 0 ↔ T = 0 := by
  rw [← extend_zero (X := X), extend_inj.eq_iff]
@[simp] theorem extend_pair (T : Arr X ℤ) (U : Arr Y ℤ) :
    extend (pair T U) = tensorKroneckerProduct (extend T) (extend U) :=
  funext fun _ => Int.cast_mul _ _
@[simp] theorem extend_power (n : ℕ) (T : Arr X ℤ) :
    extend (power n T) = tensorPower n (extend T) := funext fun _ => Int.cast_prod _ _
@[simp] theorem extend_add (T U : Arr X ℤ) :
    extend (T + U) = extend T + extend U := funext fun _ => Int.cast_add _ _

@[simp] theorem reduce_zero : reduce p (0 : Arr X ℤ) = 0 := by ext; simp [reduce]
@[simp] theorem reduce_pair (T : Arr X ℤ) (U : Arr Y ℤ) :
    reduce p (pair T U) = pair (reduce p T) (reduce p U) := funext fun _ => Int.cast_mul _ _
@[simp] theorem reduce_power (n : ℕ) (T : Arr X ℤ) :
    reduce p (power n T) = power n (reduce p T) := funext fun _ => Int.cast_prod _ _
@[simp] theorem reduce_add (T U : Arr X ℤ) :
    reduce p (T + U) = reduce p T + reduce p U := funext fun _ => Int.cast_add _ _

theorem congruent {T U : Arr X ℤ} (h : reduce p U = reduce p T) :
    ∀ x, ∃ n : ℤ, extend T x - extend U x = p * n := by
  intro x
  have h₀ : ((T x - U x : ℤ) : ZMod p) = 0 := by
    rw [Int.cast_sub, sub_eq_zero]
    exact (congrFun h x).symm
  obtain ⟨n, hn⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₀
  exact ⟨n, by simpa [extend] using congrArg (Int.cast (R := ℚ)) hn⟩

structure Stage (V : Type) where
  C : LiouvilleFlatCertificate
  y : V → EuclideanPlane
  ord : V → ℕ
  inj : Function.Injective ord

namespace Stage

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    [∀ v, Fintype (Z v)] (s : Stage V)

def cost (T : Arr X ℤ) : ℝ := s.C.F.val (labelledTensor (extend T) s.y)

def Aux (D : Arr Z ℤ) : Prop := Free (extend D) s.y s.ord

def Upper (B : Arr X (ZMod p)) (a : ℝ) : Prop :=
  ∃ (W : V → Type) (_ : ∀ v, Fintype (W v)) (D : Arr W ℤ)
    (L : Arr (fun v => X v × W v) ℤ), s.Aux D ∧
    reduce p L = pair B (reduce p D) ∧ (L ≠ 0 → s.cost L ≤ a + s.cost D)

variable {s} {T : Arr X ℤ} {U : Arr Y ℤ} {D : Arr Z ℤ} {a b : ℝ} {B : Arr X (ZMod p)}

theorem cost_pair (ht : T ≠ 0) (hu : U ≠ 0) : s.cost (pair T U) = s.cost T + s.cost U := by
  unfold cost
  rw [extend_pair, s.C.F.mul _ _ _ (by simpa) (by simpa)]

theorem cost_power (n : ℕ) (T : Arr X ℤ) : s.cost (power n T) = n * s.cost T := by
  unfold cost
  rw [extend_power, s.C.F.pow]

theorem Aux.ne_zero (h : s.Aux D) : D ≠ 0 := fun hz => h.nz (by rw [hz, extend_zero])

theorem Aux.pair {E : Arr Y ℤ} (hd : s.Aux D) (he : s.Aux E) :
    s.Aux (Arithmetic.pair D E) := by
  unfold Aux
  rw [extend_pair]
  exact Free.mul hd he

theorem Upper.mono (hb : s.Upper B a) (h : a ≤ b) : s.Upper B b := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  exact ⟨W, hW, E, L, he, hc, fun hL => (hs hL).trans (by gcongr)⟩

theorem Upper.lower [Nonempty V] (hb : s.Upper (reduce p T) a)
    (ht : T ≠ 0) {h : ℝ} (hh : Priced (extend T) s.y s.ord h) (hp : p.Prime)
    (hlarge : 2 * h < Real.log p) :
    s.cost T < a + (2 * (Flat.Vleft s.y * Real.log 4) + 1) := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  rw [← reduce_pair] at hc
  have hcong := congruent hc
  rw [extend_pair] at hcong
  exact hh.cancel s.C (extend_int T) (by simpa) he hp hlarge (extend_int L) hcong
    (fun hl => hs (by simpa using hl))

def diag (M : Type) [DecidableEq M] (S : Finset V) : Arr (fun _ : V => M) ℤ :=
  fun z => if ∀ u ∈ S, ∀ v ∈ S, z u = z v then 1 else 0

@[simp] theorem extend_diag (M : Type) [DecidableEq M] (S : Finset V) :
    extend (diag M S) = equalityTensor (A := M) S := by
  funext z
  simp [extend, diag, equalityTensor]

theorem aux_diag (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] {S : Finset V}
    (hS : S.Nonempty) : s.Aux (diag M S) := by
  unfold Aux
  rw [extend_diag]
  exact Free.diag M hS s.y s.inj

theorem upper_of_lift [Nonempty V] (hred : reduce p T = B) (hs : T ≠ 0 → s.cost T ≤ a) :
    s.Upper B a := by
  have he : s.Aux (diag Unit univ) := aux_diag Unit univ_nonempty
  refine ⟨_, _, diag Unit univ, pair T _, he, by rw [reduce_pair, hred], ?_⟩
  intro hn
  have ht : T ≠ 0 := fun h => hn (by ext; simp [h, Arithmetic.pair])
  rw [cost_pair ht he.ne_zero]
  exact add_le_add_left (hs ht) _

theorem upper_reduce [Nonempty V] : s.Upper (reduce p T) (s.cost T) :=
  upper_of_lift rfl fun _ => le_rfl

theorem upper_zero [Nonempty V] : s.Upper (0 : Arr X (ZMod p)) a :=
  upper_of_lift (T := 0) reduce_zero (fun h => (h rfl).elim)

theorem upper_exists [Nonempty V] [NeZero p] (B : Arr X (ZMod p)) :
    ∃ a, s.Upper B a := by
  let T : Arr X ℤ := fun z => (B z).val
  exact ⟨s.cost T, upper_of_lift (T := T) (by funext z; simp [reduce, T]) fun _ => le_rfl⟩

/-- Reorder the factors within each site. -/
def relabel (e : ∀ v, X v ≃ Y v) (T : Arr Y R) : Arr X R := fun x => T fun v => e v (x v)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
theorem relabel_ne [Zero R] {T : Arr Y R} (e : ∀ v, X v ≃ Y v) (ht : relabel e T ≠ 0) :
    T ≠ 0 := by rintro rfl; exact ht rfl

theorem cost_relabel (e : ∀ v, X v ≃ Y v) (T : Arr Y ℤ) :
    s.cost (relabel e T) = s.cost T :=
  s.C.F.toTensorValuation.congr (ProtectedCondition.of_isomorphic (T := extend T) e (fun _ => rfl)) s.y

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
theorem factors_ne [MulZeroClass R] {T : Arr X R} {U : Arr Y R} (h : pair T U ≠ 0) :
    T ≠ 0 ∧ U ≠ 0 :=
  ⟨fun ht => h (by ext; simp [ht, pair]), fun hu => h (by ext; simp [hu, pair])⟩

theorem Upper.product {B' : Arr Y (ZMod p)} (hb : s.Upper B a) (hb' : s.Upper B' b) :
    s.Upper (pair B B') (a + b) := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  obtain ⟨W', hW', E', L', he', hc', hs'⟩ := hb'
  let e (v : V) := Equiv.prodProdProdComm (X v) (Y v) (W v) (W' v)
  refine ⟨_, _, pair E E', relabel e (pair L L'), he.pair he', ?_, ?_⟩
  · change relabel e (reduce p (pair L L')) = _
    rw [reduce_pair, hc, hc', reduce_pair]
    exact funext fun _ => mul_mul_mul_comm _ _ _ _
  · intro hn
    obtain ⟨hl, hl'⟩ := factors_ne (relabel_ne e hn)
    rw [cost_relabel, cost_pair hl hl', cost_pair he.ne_zero he'.ne_zero]
    linarith [hs hl, hs' hl']

theorem Upper.remove (hd : s.Aux D) (hb : s.Upper (pair B (reduce p D)) a) :
    s.Upper B (a - s.cost D) := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  let e (v : V) := (Equiv.prodAssoc (X v) (Z v) (W v)).symm
  refine ⟨_, _, pair D E, relabel e L, hd.pair he, ?_, ?_⟩
  · change relabel e (reduce p L) = _
    rw [hc, reduce_pair]
    exact funext fun _ => mul_assoc _ _ _
  · intro hn
    rw [cost_relabel, cost_pair hd.ne_zero he.ne_zero]
    linarith [hs (relabel_ne e hn)]

theorem Upper.pow (hb : s.Upper B a) {n : ℕ} (hn : n ≠ 0) :
    s.Upper (power n B) (n * a) := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  let e (v : V) : (Fin n → X v) × (Fin n → W v) ≃ (Fin n → X v × W v) := {
    toFun := fun z i => (z.1 i, z.2 i)
    invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
    left_inv := by intro z; rfl
    right_inv := by intro z; rfl }
  refine ⟨fun v => Fin n → W v, inferInstance, power n E, relabel e (power n L), ?_, ?_, ?_⟩
  · unfold Aux
    rw [extend_power]
    exact Free.pow he n
  · change relabel e (reduce p (power n L)) = _
    rw [reduce_power, hc, reduce_power]
    funext z
    simp [relabel, power, pair, e, Finset.prod_mul_distrib]
  · intro hne
    have hl : L ≠ 0 := by
      rintro rfl
      apply relabel_ne e hne
      funext z
      simp [power, hn]
    rw [cost_relabel, cost_power, cost_power, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hs hl) (by positivity)

theorem Upper.common {B' : Arr X (ZMod p)} (hb : s.Upper B a) (hb' : s.Upper B' b) :
    ∃ (W : V → Type) (_ : ∀ v, Fintype (W v)) (D : Arr W ℤ)
      (L L' : Arr (fun v => X v × W v) ℤ), s.Aux D ∧
      reduce p L = pair B (reduce p D) ∧ (L ≠ 0 → s.cost L ≤ a + s.cost D) ∧
      reduce p L' = pair B' (reduce p D) ∧ (L' ≠ 0 → s.cost L' ≤ b + s.cost D) := by
  obtain ⟨W, hW, E, L, he, hc, hs⟩ := hb
  obtain ⟨W', hW', E', L', he', hc', hs'⟩ := hb'
  let e (v : V) := (Equiv.prodAssoc (X v) (W v) (W' v)).symm
  let e' (v : V) := ((Equiv.refl (X v)).prodCongr (Equiv.prodComm (W v) (W' v))).trans
    (Equiv.prodAssoc (X v) (W' v) (W v)).symm
  refine ⟨_, _, pair E E', relabel e (pair L E'), relabel e' (pair L' E),
    he.pair he', ?_, ?_, ?_, ?_⟩
  · change relabel e (reduce p (pair L E')) = _
    rw [reduce_pair, hc, reduce_pair]
    exact funext fun _ => mul_assoc _ _ _
  · intro hn
    have hl := (factors_ne (relabel_ne e hn)).1
    rw [cost_relabel, cost_pair hl he'.ne_zero, cost_pair he.ne_zero he'.ne_zero]
    linarith [hs hl]
  · change relabel e' (reduce p (pair L' E)) = _
    rw [reduce_pair, hc', reduce_pair]
    funext z
    simp only [relabel, pair, e', Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.prodAssoc_symm_apply, mul_assoc]
    congr 1
    exact mul_comm _ _
  · intro hn
    have hl := (factors_ne (relabel_ne e' hn)).1
    rw [cost_relabel, cost_pair hl he.ne_zero, cost_pair he.ne_zero he'.ne_zero]
    linarith [hs' hl]

variable [Nonempty V] {G c : ℝ}

theorem Upper.add_exp {B' : Arr X (ZMod p)} (hb : s.Upper B a) (hb' : s.Upper B' b)
    (hg : Flat.Vleft s.y ≤ G) (hG : 0 < G)
    (hc : Real.exp (a/G) + Real.exp (b/G) ≤ Real.exp (c/G)) :
    s.Upper (B + B') c := by
  obtain ⟨W, hW, E, L, L', he, hl, hs, hl', hs'⟩ := hb.common hb'
  refine ⟨W, hW, E, L + L', he, ?_, ?_⟩
  · rw [reduce_add, hl, hl']
    exact funext fun _ => (add_mul _ _ _).symm
  · intro hn
    have heq {x y : ℝ} : Real.exp (x/G) ≤ Real.exp (y/G) ↔ x ≤ y := by
      rw [Real.exp_le_exp, div_le_div_iff_of_pos_right hG]
    by_cases hz : L = 0
    · rw [hz, zero_add] at hn ⊢
      have hbc : b ≤ c := heq.mp (le_trans (le_add_of_nonneg_left (Real.exp_pos _).le) hc)
      exact (hs' hn).trans (by gcongr)
    by_cases hz' : L' = 0
    · rw [hz', add_zero] at hn ⊢
      have hac : a ≤ c := heq.mp (le_trans (le_add_of_nonneg_right (Real.exp_pos _).le) hc)
      exact (hs hn).trans (by gcongr)
    have hv := s.C.F.toTensorValuation.expBound_68 (extend L) (extend L') s.y
      (s.C.F.vleftIdentity s.y ▸ hg : s.C.F.g s.y ≤ G) hG (by simpa) (by simpa)
    rw [← extend_add] at hv
    apply heq.mp
    refine hv.trans ((add_le_add (heq.mpr (hs hz)) (heq.mpr (hs' hz'))).trans ?_)
    simp only [add_div, Real.exp_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le

private theorem exp_log_count (x : ℝ) {n : ℝ} (hn : 0 < n) (hG : 0 < G) :
    Real.exp ((x + G * Real.log n) / G) = Real.exp (x/G) * n := by
  rw [add_div, mul_div_cancel_left₀ _ hG.ne', Real.exp_add, Real.exp_log hn]

theorem Upper.add {B' : Arr X (ZMod p)} (hb : s.Upper B a) (hb' : s.Upper B' b)
    (hg : Flat.Vleft s.y ≤ G) (hG : 0 < G) :
    s.Upper (B + B') (max a b + G * Real.log 2) := by
  apply hb.add_exp hb' hg hG
  rw [exp_log_count _ (by norm_num) hG, mul_two]
  exact add_le_add (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left _ _) hG.le))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right _ _) hG.le))

theorem upper_sum {ι : Type*} (I : Finset ι) (T : ι → Arr X (ZMod p))
    (hall : ∀ i ∈ I, s.Upper (T i) a) (hg : Flat.Vleft s.y ≤ G) (hG : 0 < G) :
    s.Upper (∑ i ∈ I, T i) (a + G * Real.log I.card) := by
  classical
  rcases I.eq_empty_or_nonempty with hI | hI
  · rw [hI, sum_empty]
    exact upper_zero
  induction hI using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hall i (mem_singleton_self i)
  | cons i S hi hS ih =>
    rw [sum_cons, card_cons, Nat.cast_add, Nat.cast_one]
    apply (hall i (mem_cons_self _ _)).add_exp (ih (fun j hj => hall j (mem_cons_of_mem hj))) hg hG
    have hp : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    rw [exp_log_count _ hp hG, exp_log_count _ (by positivity) hG, mul_add, mul_one, add_comm]

/-- At any fixed accuracy, one sufficiently large prime recovers a lower
bound on *every* upper estimate of the reduction. Auxiliary dimensions can
be chosen after that prime. -/
theorem large_prime {h ε : ℝ} (ht : T ≠ 0) (hh : Priced (extend T) s.y s.ord h) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ {p : ℕ}, p.Prime → R < Real.log p →
      ∀ a : ℝ, s.Upper (reduce p T) a → s.cost T < a + ε := by
  set w := 2 * (Flat.Vleft s.y * Real.log 4) + 1
  obtain ⟨n, hn⟩ := exists_nat_gt (max (w / ε) 0)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
  have hne : n ≠ 0 := by exact_mod_cast hn'.ne'
  have hw : w < n * ε := (div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_left _ _) hn)
  refine ⟨2 * (n * h), fun {p} hp hlarge a ha => ?_⟩
  have hpt : power n T ≠ 0 := by
    intro hz
    have hh' := valueNeZero_8 (T := extend T) (by simpa) n
    exact hh' (by rw [← extend_power, hz, extend_zero])
  have hb : s.Upper (reduce p (power n T)) (n * a) := by
    rw [reduce_power]; exact ha.pow hne
  have hv := hb.lower hpt (h := n * h) (by rw [extend_power]; exact hh.pow (by simpa) n) hp hlarge
  rw [cost_power] at hv
  apply lt_of_mul_lt_mul_left _ hn'.le
  rw [mul_add]
  exact hv.trans (add_lt_add_right hw _)

/-- If there are arbitrarily large prime-field witnesses at the same bound,
the original integral array satisfies that bound. -/
theorem of_unbounded (ht : T ≠ 0)
    (hu : ∀ R : ℝ, ∃ p : ℕ, p.Prime ∧ R < Real.log p ∧ s.Upper (reduce p T) a) :
    s.cost T ≤ a := by
  classical
  by_contra! hv
  obtain ⟨z, _⟩ := Function.ne_iff.mp ht
  have (v : V) : Nonempty (X v) := ⟨z v⟩
  let f (x : ∀ v, X v) := |(extend T x : ℝ)|
  let M := ∑ x, f x
  have hm (x : ∀ v, X v) : f x ≤ Real.exp M := by
    have h := Finset.single_le_sum (f := f) (fun x _ => abs_nonneg _) (mem_univ x)
    exact h.trans (by linarith [Real.add_one_le_exp M] : M ≤ Real.exp M)
  obtain ⟨R, hR⟩ := large_prime (s := s) ht (ordinary _ s.y s.ord hm) (sub_pos.mpr hv)
  obtain ⟨p, hp, hlarge, hupper⟩ := hu R
  linarith [hR hp hlarge a hupper]

end Stage
end Singmaster.Arithmetic
