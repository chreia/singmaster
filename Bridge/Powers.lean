module

public import Bridge.Endpoints

/-!
# Powers of a finite sum

A word reads the coordinates belonging to each letter as one power. Thus
the fixed error is charged at most once for each letter. This permits an
error linear in the logarithm of the maximum exponent.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V C : Type} {X Y : V → Type} {p : ℕ} [NeZero p]
    [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {s : Stage V} {x a b E W : ℝ} {k : ℕ}

theorem upper_const : s.Upper (1 : Arr X (ZMod p)) 0 :=
  (s.upper_one p (Classical.arbitrary V)).select fun v (_ : X v) => ()

omit [Nonempty V] in
theorem Upper.hadamard {T U : Arr X (ZMod p)} (ht : s.Upper T a) (hu : s.Upper U b) :
    s.Upper (T * U) (a + b) :=
  (ht.product hu).select fun v (z : X v) => (z,z)

theorem upper_prod (I : Finset C) (B : C → Arr X (ZMod p)) (A : C → ℝ)
    (h : ∀ i ∈ I, s.Upper (B i) (A i)) :
    s.Upper (∏ i ∈ I, B i) (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact upper_const
  | @insert i I hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).hadamard
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem subpower {D : Type} [Fintype D] (f : D ↪ Fin k) {B : Arr X (ZMod p)}
    (hE : 0 ≤ E)
    (h : ∀ j : ℕ, 0 < j → j ≤ k → s.Upper (power j B) (j*x + E)) :
    s.Upper (X := fun v => Fin k → X v)
      (fun z => ∏ i : D, B (fun v => z v (f i))) (Fintype.card D*x + E) := by
  have hc : Fintype.card D ≤ k := by simpa using Fintype.card_le_of_injective f f.injective
  rcases (Fintype.card D).eq_zero_or_pos with hz | hp
  · have : IsEmpty D := Fintype.card_eq_zero_iff.mp hz
    rw [hz, Nat.cast_zero, zero_mul, zero_add]
    simpa only [Fintype.prod_empty, Pi.one_def] using
      (upper_const (s := s) (p := p) (X := fun v => Fin k → X v)).mono hE
  let e := (Fintype.equivFin D).symm
  have hb := (h _ hp hc).select fun v (u : Fin k → X v) i => u (f (e i))
  convert hb using 1
  funext z
  exact (Equiv.prod_comp e fun i => B (fun v => z v (f i))).symm

variable [Fintype C]

def word (w : Fin k → C) (B : C → Arr X (ZMod p)) :
    Arr (fun v => Fin k → X v) (ZMod p) :=
  fun z => ∏ i, B (w i) (fun v => z v i)

theorem upper_word (w : Fin k → C) {B : C → Arr X (ZMod p)}
    (hE : 0 ≤ E)
    (h : ∀ i, ∀ j : ℕ, 0 < j → j ≤ k → s.Upper (power j (B i)) (j*x + E)) :
    s.Upper (word w B) (k*x + Fintype.card C * E) := by
  classical
  let D (i : C) := {j // w j = i}
  let piece (i : C) : Arr (fun v => Fin k → X v) (ZMod p) :=
    fun z => ∏ j : D i, B (w j) (fun v => z v j)
  have heq : word w B = ∏ i, piece i := by
    funext z
    unfold Arr
    rw [Finset.prod_apply]
    exact (Fintype.prod_fiberwise w fun j => B (w j) (fun v => z v j)).symm
  have hsum : (∑ i, (Fintype.card (D i) : ℝ)) = k := by
    simpa [D] using Fintype.sum_fiberwise w (fun _ => (1 : ℝ))
  have ha : (∑ i, ((Fintype.card (D i) : ℝ)*x + E)) = k*x + Fintype.card C * E := by
    rw [sum_add_distrib, ← sum_mul, hsum, sum_const, card_univ, nsmul_eq_mul]
  rw [heq, ← ha]
  apply upper_prod
  intro i _
  let f : D i ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
  convert subpower f hE (h i) using 1
  funext z
  apply prod_congr rfl
  intro j _
  rw [j.property]
  rfl

theorem upper_power_sum {B : C → Arr X (ZMod p)}
    (hg : Flat.Vleft s.y ≤ W) (hW : 0 < W) (hE : 0 ≤ E)
    (h : ∀ i, ∀ j : ℕ, 0 < j → j ≤ k → s.Upper (power j (B i)) (j*x + E)) :
    s.Upper (power k (∑ i, B i))
      (k * (x + W * Real.log (Fintype.card C)) + Fintype.card C * E) := by
  classical
  have he : power k (∑ i, B i) = ∑ w : Fin k → C, word w B := by
    funext z
    unfold Arr power
    simp only [Finset.sum_apply, word]
    exact Fintype.prod_sum (κ := fun _ => C) fun i j => B j (fun v => z v i)
  rw [he]
  apply (upper_sum univ (fun w => word w B) (fun w _ => upper_word w hE h) hg hW).mono
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  exact le_of_eq (by ring)

omit [Nonempty V] in
theorem Upper.power_pair {B : Arr X (ZMod p)} {D : Arr Y (ZMod p)}
    (h : s.Upper (power k (pair B D)) x) :
    s.Upper (pair (power k B) (power k D)) x := by
  have hu := h.select fun v (z : (Fin k → X v) × (Fin k → Y v)) i => (z.1 i,z.2 i)
  simp only [power, pair, prod_mul_distrib] at hu
  exact hu

omit [Nonempty V] in
theorem Aux.pow {D : Arr Y ℤ} (hd : s.Aux D) (n : ℕ) : s.Aux (power n D) := by
  unfold Aux
  rw [extend_power]
  exact Free.pow hd n

/-- All letters share an auxiliary factor, which cancels before the
comparison with the integral array. -/
theorem simulation {T : Arr X ℤ} {D : Arr Y ℤ}
    {B : C → Arr (fun v => X v × Y v) (ZMod p)}
    (hg : Flat.Vleft s.y ≤ W) (hW : 0 < W) (hE : 0 ≤ E)
    (hd : s.Aux D)
    (he : pair (reduce p T) (reduce p D) = ∑ i, B i)
    (h : ∀ i, ∀ j : ℕ, 0 < j → j ≤ k →
      s.Upper (power j (B i)) (j*(x+s.cost D) + E)) :
    s.Upper (reduce p (power k T))
      (k * (x + W * Real.log (Fintype.card C)) + Fintype.card C * E) := by
  have hs := upper_power_sum hg hW hE h
  rw [← he] at hs
  have hp := hs.power_pair
  rw [← reduce_power, ← reduce_power] at hp
  apply (Upper.remove (hd.pow k) hp).mono
  rw [cost_power]
  exact le_of_eq (by ring)

private theorem small_linear {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ n : ℕ, K * (1+n) < 2^n * ε := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2*K/ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨m+m, ?_⟩
  have h2 : (1 : ℝ) + m ≤ 2^m := by
    exact_mod_cast (by have := Nat.lt_two_pow_self (n := m); omega : 1 + m ≤ 2^m)
  rw [pow_add, Nat.cast_add]
  calc
    _ ≤ K * (2*2^m) := mul_le_mul_of_nonneg_left (by linarith) hK
    _ = 2^m * (2*K) := by ring
    _ < 2^m * (2^m * ε) := mul_lt_mul_of_pos_left ((div_lt_iff₀ hε).mp hm) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem Frame.error_linear {U : ℝ} (hw : 0 ≤ W) (hu : 0 ≤ U) (n : ℕ) :
    error W U n ≤ (11 * W + 6 * W * U) * (1 + n) := by
  unfold error
  linarith [show 0 ≤ 2 * W * n + 6 * W * U * n by positivity]

/-- The prime and all auxiliary indices may be chosen after the exponent.
The loss depends only on the number of summands and the ambient width. -/
theorem test {T : Arr X ℤ} {K : ℝ} (C : Type) [Fintype C]
    (ht : T ≠ 0) (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W) (hk : 0 ≤ K)
    (h : ∀ n : ℕ, ∀ R : ℝ, ∃ p : ℕ, p.Prime ∧ R < Real.log p ∧
        ∃ (Z : V → Type) (_ : ∀ v, Fintype (Z v)) (D : Arr Z ℤ)
          (B : C → Arr (fun v => X v × Z v) (ZMod p)), s.Aux D ∧
          pair (reduce p T) (reduce p D) = ∑ i, B i ∧
          ∀ i, ∀ j : ℕ, 0 < j → j ≤ 2^n →
            s.Upper (power j (B i)) (j*(x+s.cost D) + K*(1+n))) :
    s.cost T ≤ x + W * Real.log (Fintype.card C) := by
  by_contra! hc
  obtain ⟨n, hn⟩ := small_linear
    (K := Fintype.card C * K) (by positivity) (sub_pos.mpr hc)
  have ht' : power (2^n) T ≠ 0 := by
    intro hz
    exact valueNeZero_8 (T := extend T) (by simpa) (2^n) (by rw [← extend_power, hz, extend_zero])
  have hbig : s.cost (power (2^n) T) ≤
      ((2^n : ℕ) : ℝ) * (x + W * Real.log (Fintype.card C)) + Fintype.card C * (K*(1+n)) := by
    apply of_unbounded ht'
    intro R
    obtain ⟨q,hq,hR,Z,hZ,D,B,hd,he,hs⟩ := h n R
    have : NeZero q := ⟨hq.ne_zero⟩
    exact ⟨q,hq,hR,simulation hg hw (by positivity) hd he hs⟩
  rw [cost_power, Nat.cast_pow, Nat.cast_ofNat] at hbig
  linarith

end Singmaster.Arithmetic.Stage
