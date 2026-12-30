module

public import Pascal.Rectangle.Samples
public import Pascal.Products.Columns
public import Pascal.Cuts.Ordinary

/-!
# Ordinary columns and their jet polynomials

Independence of the full columns gives arbitrary prescribed Taylor jets
by linear combinations of rows. This applies equally to actual probe rows
and to the ideal replacement by a column basis.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products

variable {K Λ L ι : Type*} [Field K] {J n m : ℕ}

abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial (Fin 4) K
abbrev Cols (K Λ L : Type*) (J : ℕ) := Λ × Jet J → L → K

def Thin (n : ℕ) (F : Poly K) : Prop := ∀ u ∈ F.support, u.degree ≤ n

theorem Thin.mul {F G : Poly K} (hF : Thin n F) (hG : Thin m G) : Thin (n+m) (F*G) := by
  intro u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp (support_mul F G hu)
  rw [map_add]
  exact Nat.add_le_add (hF v hv) (hG w hw)

theorem Thin.mono {F : Poly K} (hF : Thin n F) (hn : n ≤ m) : Thin m F :=
  fun u hu => (hF u hu).trans hn

def series (a : Jet J → K) : Poly K := ∑ i, monomial i.val (a i)

theorem thin_series (a : Jet J → K) : Thin J (series a) := by
  intro u hu
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hu)
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hi)
  exact i.property

theorem coeff_series (a : Jet J → K) (i : Jet J) :
    (series a).coeff i.val = a i := by
  simp only [series, coeff_sum, coeff_monomial, Subtype.val_inj, Fintype.sum_ite_eq']

theorem series_eq {F : Poly K} (hF : Thin J F) :
    series (fun i : Jet J => F.coeff i.val) = F := by
  have hm : F.support ⊆ Cuts.orders (Fin 4) J :=
    fun u hu => Cuts.mem_orders.mpr (hF u hu)
  have h := Cuts.truncate_eq hm
  rw [Cuts.truncate, Finset.sum_subtype _ (p := fun u : Exp4 => u.degree ≤ J)
    (fun _ => Cuts.mem_orders)] at h
  simpa only [C_mul_monomial, mul_one, series] using h

theorem Thin.eval_eq {F : Poly K} (hF : Thin J F) (z : Fin 4 → K) :
    eval z F = ∑ i : Jet J, moment z i.val * F.coeff i.val := by
  conv_lhs => rw [← series_eq hF, series, map_sum]
  simp only [moment, eval_monomial, one_mul, mul_comm]

theorem prescribe [Fintype L] {E : ι → L → K} (h : LinearIndependent K E) (v : ι → K) :
    ∃ p : L → K, ∀ i, ∑ a, p a * E i a = v i := by
  obtain ⟨φ,hφ⟩ := ((Finsupp.linearCombination K v).comp h.repr).exists_extend
  refine ⟨fun a => φ (Pi.basisFun K L a), ?_⟩
  intro i
  let w : Submodule.span K (Set.range E) := ⟨E i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hi : φ (E i) = Finsupp.linearCombination K v (h.repr w) :=
    LinearMap.congr_fun hφ w
  rw [h.repr_eq_single i w rfl, Finsupp.linearCombination_single, one_smul, expand_linear] at hi
  simpa only [mul_comm] using hi

def bundle (E : Cols K Λ L J) (l : Λ) (a : L) : Poly K :=
  series fun i => E (l,i) a

def selected [Fintype L] (E : Cols K Λ L J) (l : Λ) (p : L → K) : Poly K :=
  ∑ a, C (p a) * bundle E l a

theorem selector [Fintype L] {E : Cols K Λ L J} (h : LinearIndependent K E)
    (f : Λ → Poly K) : ∃ p : L → K, ∀ l, Agree J (selected E l p) (f l) := by
  obtain ⟨p,hp⟩ := prescribe h (fun i => (f i.1).coeff i.2.val)
  refine ⟨p, fun l u hu => ?_⟩
  let i : Jet J := ⟨u,hu⟩
  change (selected E l p).coeff i.val = _
  simp only [selected, coeff_sum, coeff_C_mul, bundle, coeff_series]
  exact hp (l,i)

end Singmaster.Rectangle

