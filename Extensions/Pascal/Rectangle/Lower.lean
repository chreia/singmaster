module

public import Pascal.Rectangle.Contraction

/-!
# Extracting a diagonal shared by the center tag and four corners

The same basis of evaluations is used at each corner. Four polynomials
of total degree at most J/4 multiply without any truncation through J.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open MvPolynomial Products

variable {K Λ L P R U : Type*} [Field K] {J n : ℕ}

abbrev Tests (K : Type*) [Field K] (n : ℕ) := Samples K (fun i : Jet n => i.val)

namespace Tests

variable (B : Tests K n)

def query (i : Jet n) : Poly K := series (B.weight i)

theorem query_eval (i j : Jet n) :
    eval (B.point i) (B.query j) = if i = j then 1 else 0 := by
  rw [query, (thin_series _).eval_eq]
  simpa only [coeff_series, mul_comm] using B.diagonal j i

variable [DecidableEq Λ]

def labelled (q : Λ × Jet n) (l : Λ) : Poly K :=
  if l = q.1 then B.query q.2 else 0

theorem labelled_thin (q : Λ × Jet n) (l : Λ) : Thin n (B.labelled q l) := by
  unfold labelled
  split
  · exact thin_series _
  · simp [Thin]

theorem labelled_eval (q : Λ × Jet n) (l : Λ) (i : Jet n) :
    eval (B.point i) (B.labelled q l) = if (l,i) = q then 1 else 0 := by
  rcases q with ⟨a,j⟩
  by_cases h : l = a <;> simp [labelled, h, query_eval]

theorem select [Fintype L] {F : Cols K Λ L J} (hF : LinearIndependent K F) :
    ∃ p : Λ × Jet n → L → K, ∀ a l, Agree J (selected F l (p a)) (B.labelled a l) := by
  choose p hp using fun a : Λ × Jet n => selector hF (B.labelled a)
  exact ⟨p,hp⟩

def middle (q : Λ × Jet n) (l : Λ) (j : Jet J) : K :=
  if l = q.1 then moment (B.point q.2) j.val else 0

variable [Fintype L] [Fintype P] [Fintype R] [Fintype U]
  {F : Cols K Λ L J} {G : Cols K Λ P J} {H : Cols K Λ R J} {T : Cols K Λ U J}

theorem test_at (hn : 4*n ≤ J) (l : Λ) (i : Jet n) (a b c d : Λ × Jet n)
    {p : L → K} {q : P → K} {r : R → K} {s : U → K}
    (ha : Agree J (selected F l p) (B.labelled a l))
    (hb : Agree J (selected G l q) (B.labelled b l))
    (hc : Agree J (selected H l r) (B.labelled c l))
    (hd : Agree J (selected T l s) (B.labelled d l)) :
    (∑ j : Jet J, moment (B.point i) j.val * contract (convolution F G H T) p q r s l j) =
      if (l,i) = a ∧ (l,i) = b ∧ (l,i) = c ∧ (l,i) = d then 1 else 0 := by
  have hx := (ha.mul hb).mul (hc.mul hd)
  have hm := ((B.labelled_thin a l).mul (B.labelled_thin b l)).mul
    ((B.labelled_thin c l).mul (B.labelled_thin d l))
  have he := (hm.mono (show n+n+(n+n) ≤ J by omega)).eval_eq (B.point i)
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [contract_coeff, hx j.val j.property]
  · rw [map_mul, map_mul, map_mul, labelled_eval, labelled_eval, labelled_eval, labelled_eval]
    by_cases hd' : (l,i) = d
    · subst d
      by_cases hc' : (l,i) = c
      · subst c
        by_cases hb' : (l,i) = b <;> simp [hb']
      · simp [hc']
    · simp [hd']

include B in
theorem readable [Fintype Λ] (hn : 4*n ≤ J)
    (hF : LinearIndependent K F) (hG : LinearIndependent K G)
    (hH : LinearIndependent K H) (hT : LinearIndependent K T) :
    Nonempty (Readable (convolution F G H T) (Jet n)) := by
  obtain ⟨p,hp⟩ := B.select hF
  obtain ⟨q,hq⟩ := B.select hG
  obtain ⟨r,hr⟩ := B.select hH
  obtain ⟨s,hs⟩ := B.select hT
  refine ⟨⟨p,q,r,s,B.middle,?_⟩⟩
  rintro v ⟨l,i⟩ a b c d
  rw [Finset.sum_eq_single l]
  · simp only [middle, ite_true, mul_assoc, ← Finset.mul_sum]
    rw [B.test_at hn l i a b c d (hp a l) (hq b l) (hr c l) (hs d l)]
    simp
  · exact fun j _ hj => by simp [middle,hj]
  · simp

end Tests

theorem readable_of_independent [Infinite K] [Fintype Λ] [DecidableEq Λ]
    [Fintype L] [Fintype P] [Fintype R] [Fintype U]
    {F : Cols K Λ L J} {G : Cols K Λ P J} {H : Cols K Λ R J} {T : Cols K Λ U J}
    (hF : LinearIndependent K F) (hG : LinearIndependent K G)
    (hH : LinearIndependent K H) (hT : LinearIndependent K T) :
    Nonempty (Readable (convolution F G H T) (Jet (J/4))) := by
  obtain ⟨B⟩ := samples_exist K (e := fun i : Jet (J/4) => i.val) Subtype.val_injective
  exact Tests.readable B (by omega) hF hG hH hT

end Singmaster.Rectangle

