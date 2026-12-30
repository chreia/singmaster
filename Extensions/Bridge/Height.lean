module

public import Bridge.Compare

/-!
# Entry and dimension costs in the arithmetic word

Every label is an index of the array, so stacking has no entry cost.
Words have exactly one target factor in each nonzero entry.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic

variable {V I : Type} {X : V → Type} {m : ℕ} {a b c : ℝ}

def Small (T : Arr X ℤ) (a : ℝ) : Prop := ∀ z, |(T z : ℝ)| ≤ Real.exp a

theorem Small.mono {T : Arr X ℤ} (ha : Small T a) (h : a ≤ b) : Small T b :=
  fun z => (ha z).trans (Real.exp_le_exp.mpr h)

theorem Small.pad {T : Arr X ℤ} (ha : Small T a) (I : Type) : Small (Arithmetic.pad I T) a :=
  fun _ => ha _

theorem small_stack {A : I → Arr X ℤ} (u : V) (ha : ∀ i, Small (A i) a) :
    Small (stack u A) a := fun z => ha (z u).2 _

theorem Small.pattern {C U : Arr X ℤ} (hc : Small C a) (hu : Small U b) (i : Fin m) :
    Small (Arithmetic.pattern C U i) (a + (m-1 : ℕ) * b) := by
  intro z
  rw [pattern_split,Int.cast_mul,abs_mul,Int.cast_prod,Finset.abs_prod,Real.exp_add]
  apply mul_le_mul (hc _) _ (by positivity) (Real.exp_pos _).le
  apply (Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hu (fun v => z v j))).trans
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Real.exp_nat_mul]

theorem Small.marked {C U : Arr X ℤ} (hc : Small C a) (hu : Small U b) (m : ℕ) (u : V) :
    Small (Arithmetic.marked m u C U) (a + (m-1 : ℕ) * b) :=
  small_stack u fun i => hc.pattern hu i

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

def volume (X : V → Type) [∀ v, Fintype (X v)] := ∑ v, Real.log (Fintype.card (X v))

omit [DecidableEq V] in
theorem volume_words [∀ v, Nonempty (X v)] [Fintype I] [Nonempty I] (hm : 0 < m) :
    volume (Tagged m (fun v => X v × I)) =
      m * volume X + Fintype.card V *
        ((m:ℝ) * Real.log (Fintype.card I) + Real.log m) := by
  classical
  unfold volume Tagged
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
  have h (v : V) : Real.log (((Fintype.card (X v) : ℝ) * Fintype.card I)^m * m) =
      m * Real.log (Fintype.card (X v)) + (m * Real.log (Fintype.card I) + Real.log m) := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_mul (by positivity) (by positivity)]
    ring
  simp_rw [h]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]

def wordExpense (X : V → Type) [∀ v, Fintype (X v)] (m : ℕ) (a b : ℝ) :=
  a + m*b + (m*volume X + Fintype.card V * (m * (2 * Real.log m) + Real.log m))

namespace Stage

variable [Nonempty V] {s : Stage V} {C Δ : Arr X ℤ} {P J : Finset ℕ} {g : ℕ} {W κ : ℝ}

theorem priced_marked [∀ v, Nonempty (X v)] (s : Stage V) (u : V) {A : ℕ → Arr X ℤ}
    (hc : Small C a) (ha : ∀ i ∈ J, Small (A i) b)
    (hm : 0 < m) (hb : 0 ≤ b) (hj : J.Nonempty) (hj' : J.card ≤ m^2) :
    ∃ h ≤ wordExpense X m a b,
      Priced (extend (marked m u (pad J C) (stacked u A J))) s.y s.ord h := by
  have : Nonempty J := hj.to_subtype
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let Y := Tagged m (fun v => X v × J)
  have hU : Small (stacked u A J) b := small_stack u fun i : J => ha i i.property
  have he := (hc.pad J).marked hU m u
  refine ⟨a+(m-1:ℕ)*b + volume Y, ?_, ordinary _ s.y s.ord ?_⟩
  · unfold Y wordExpense
    rw [volume_words hm,Fintype.card_coe]
    have hlog : Real.log J.card ≤ 2 * Real.log m := by
      have h := Real.log_le_log (Nat.cast_pos.mpr hj.card_pos)
        (Nat.cast_le (α := ℝ) |>.mpr hj')
      simpa [Real.log_pow] using h
    gcongr
    omega
  · intro z
    simpa [extend] using he z

/-- The helper selection and the comparisons are simultaneous. No prior
choice of a full-rank helper occurs in the hypotheses. -/
theorem exists_marked (u : V) (A : ℕ → Arr X ℤ)
    (hw : Flat.Vleft s.y ≤ W) (hw' : 0 < W) (hm : 0 < m)
    (hp : ∀ q ∈ P, Nat.Prime q) (hp' : P.Nonempty) (hg : 0 < g)
    (hc : C ≠ 0) (hu : ∀ q ∈ P, A q ≠ 0)
    (he : ∀ q ∈ P, reduce q (A q) = reduce q Δ) (hd : reduce g Δ = reduce g C)
    (hΔ : Small Δ a) (hA : ∀ q ∈ P, Small (A q) b) (hb : 0 ≤ b) (hC : Small C c)
    (hl : 2*wordExpense X m a b < ∑ q ∈ P, Real.log q)
    (hk : κ ∈ Set.Ioo (0:ℝ) 1) (hl' : wordExpense X m c b < (1-κ) * Real.log g) :
    ∃ J : Finset ℕ, J ⊆ P ∧ J.Nonempty ∧ J.card ≤ m^2 ∧ stacked u A J ≠ 0 ∧
    s.cost (marked m u (pad J C) (stacked u A J)) ≤
      m * s.cost (stacked u A J) + charge W κ := by
  obtain ⟨z,_⟩ := Function.ne_iff.mp hc
  have (v : V) : Nonempty (X v) := ⟨z v⟩
  obtain ⟨J,hsub,hn,hcard,hs⟩ := select_helpers u A P hp' hw hw' hm
  have hA' : ∀ q ∈ J, Small (A q) b := fun q hq => hA _ (hsub hq)
  have hU : stacked u A J ≠ 0 := by
    obtain ⟨i,hi⟩ := hn
    exact stack_ne u (i := (⟨i,hi⟩ : J)) (hu i (hsub hi))
  obtain ⟨d,hd',hd''⟩ := s.priced_marked u hΔ hA' hm hb hn hcard
  obtain ⟨e,he',he''⟩ := s.priced_marked u hC hA' hm hb hn hcard
  exact ⟨J,hsub,hn,hcard,hU,bounded_marked u A hw hw' hm hp hg hc hU he hd hs hn hd'' he''
    (by linarith) hk (he'.trans_lt hl')⟩

end Stage
end Singmaster.Arithmetic
