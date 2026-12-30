module

public import Bridge.Word

/-!
# Two finite arithmetic comparisons

The first comparison uses precision one at every simulation prime.
The second uses the full prime power factorization of one modulus.
-/

@[expose] public section
open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {X : V → Type} [∀ v, Fintype (X v)] {s : Stage V}
    {W κ h a : ℝ} {T U : Arr X ℤ} {g m : ℕ}

def overhead (W κ : ℝ) := (W * Real.log 4 + 1) / κ

omit [DecidableEq V] [Nonempty V] in
private theorem overhead_gt (hg : Flat.Vleft s.y ≤ W) (hk : 0 < κ) :
    Flat.Vleft s.y * Real.log 4 < κ * overhead W κ := by
  rw [overhead, mul_div_cancel₀ _ hk.ne']
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hg (Real.log_nonneg (by norm_num)))
    (lt_add_one _)

theorem from_simulations (hg : Flat.Vleft s.y ≤ W)
    (ht : T ≠ 0) (hh : Priced (extend T) s.y s.ord h)
    (P : Finset ℕ) (hp : ∀ q ∈ P, q.Prime) (hl : 2*h < ∑ q ∈ P, Real.log q)
    (A : ℕ → Arr X ℤ) (hc : ∀ q ∈ P, reduce q (A q) = reduce q T)
    (ha : ∀ q ∈ P, s.cost (A q) ≤ a) :
    s.cost T ≤ a + overhead W (1/2) := by
  by_contra! hv
  have hc' := hh.comparison s.C (extend_int T) (by simpa) P hp (fun q => extend (A q))
    (fun _ => 1) (η := overhead W (1/2)) (κ := 1/2)
    (fun q hq => ⟨extend_int _, by simpa using congruent (hc q hq), fun _ => by
      change s.cost (A q) ≤ s.cost T - _
      linarith [ha q hq]⟩) (by constructor <;> norm_num) (overhead_gt hg (by norm_num))
  simp only [Nat.cast_one, one_mul] at hc'
  linarith

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem log_factorization (hg : 0 < g) :
    (∑ q ∈ g.primeFactors, (g.factorization q : ℝ) * Real.log q) = Real.log g := by
  have hd : ∀ q ∈ g.primeFactors, (q:ℝ) ^ g.factorization q ≠ 0 := by
    intro q hq
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero)
  have hl := Real.log_prod hd
  simp only [Real.log_pow] at hl
  rw [← hl]
  exact congrArg Real.log (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hg.ne').symm)

theorem from_modulus (hw : Flat.Vleft s.y ≤ W)
    (ht : T ≠ 0) (hh : Priced (extend T) s.y s.ord h)
    (hg : 0 < g) (hc : reduce g U = reduce g T) (hk : κ ∈ Set.Ioo (0:ℝ) 1)
    (hl : h < (1-κ) * Real.log g) :
    s.cost T ≤ s.cost U + overhead W κ := by
  by_contra! hv
  have hc' := hh.comparison s.C (extend_int T) (by simpa) g.primeFactors
    (fun _ hq => Nat.prime_of_mem_primeFactors hq) (fun _ => extend U)
    (fun q => g.factorization q) (η := overhead W κ) (κ := κ)
    (fun q hq => ⟨extend_int _, ?_, fun _ => by
      change s.cost U ≤ s.cost T - _
      linarith⟩) hk (overhead_gt hw hk.1)
  · rw [log_factorization hg] at hc'
    exact hl.not_ge hc'
  · have hd : q ^ g.factorization q ∣ g := by
      exact (Finset.dvd_prod_of_mem (fun q => q ^ g.factorization q) hq).trans
        (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hg.ne').symm)
    obtain ⟨b,hb⟩ := hd
    intro z
    obtain ⟨c,hz⟩ := congruent hc z
    refine ⟨(b:ℤ)*c, ?_⟩
    rw [hz]
    conv_lhs => rw [hb]
    push_cast
    ring

def charge (W κ : ℝ) := 2*W + overhead W (1/2) + overhead W κ

theorem charge_nonneg (hw : 0 < W) (hk : 0 < κ) : 0 ≤ charge W κ := by
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold charge overhead
  positivity

theorem bounded_marked {C Δ : Arr X ℤ} {P J : Finset ℕ} {h' : ℝ}
    (u : V) (A : ℕ → Arr X ℤ)
    (hw : Flat.Vleft s.y ≤ W) (hw' : 0 < W) (hm : 0 < m)
    (hp : ∀ q ∈ P, q.Prime) (hg : 0 < g)
    (hc : C ≠ 0) (hu : stacked u A J ≠ 0)
    (he : ∀ q ∈ P, reduce q (A q) = reduce q Δ) (hd : reduce g Δ = reduce g C)
    (hs : ∀ q ∈ P, s.cost (stacked u A (insert q J)) ≤ s.cost (stacked u A J) + 2*W/m)
    (hn : J.Nonempty)
    (hΔ : Priced (extend (marked m u (pad J Δ) (stacked u A J))) s.y s.ord h)
    (hC : Priced (extend (marked m u (pad J C) (stacked u A J))) s.y s.ord h')
    (hl : 2*h < ∑ q ∈ P, Real.log q)
    (hk : κ ∈ Set.Ioo (0:ℝ) 1) (hl' : h' < (1-κ) * Real.log g) :
    s.cost (marked m u (pad J C) (stacked u A J)) ≤
      m * s.cost (stacked u A J) + charge W κ := by
  have : Nonempty J := hn.to_subtype
  let Y (B : Arr X ℤ) := marked m u (pad J B) (stacked u A J)
  have eq (B D : Arr X ℤ) (q : ℕ) (hq : reduce q B = reduce q D) :
      reduce q (Y B) = reduce q (Y D) := by
    have hh : reduce q (pad J B) = reduce q (pad J D) := by
      change pad J (reduce q B) = pad J (reduce q D)
      rw [hq]
    unfold Y
    rw [reduce_marked,reduce_marked,hh]
  have hsim : s.cost (Y Δ) ≤ m*s.cost (stacked u A J) + 2*W + overhead W (1/2) := by
    by_cases hzero : Y Δ = 0
    · rw [hzero,cost_zero]
      have := s.cost_nonneg (stacked u A J)
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      unfold overhead
      positivity
    apply from_simulations hw hzero hΔ P hp hl (fun q => Y (A q))
      (fun q hq => eq _ _ q (he q hq))
    intro q hq
    apply (s.helper_marked u A J q m).trans
    apply (mul_le_mul_of_nonneg_left (hs q hq) (Nat.cast_nonneg m)).trans
    rw [mul_add,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  have hmod : s.cost (Y C) ≤ s.cost (Y Δ) + overhead W κ :=
    from_modulus hw (marked_ne u hm (pad_ne hc) hu) hC hg (eq _ _ g hd) hk hl'
  unfold charge
  change s.cost (Y C) ≤ _
  linarith

end Singmaster.Arithmetic.Stage
