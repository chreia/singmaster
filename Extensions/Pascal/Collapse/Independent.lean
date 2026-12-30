module

public import Pascal.Collapse.RootTests

/-!
# Independence of the auxiliary columns

In a nontrivial relation remove the smallest power of the first base row.
At a root only that layer survives. Take the largest test degree present
in the layer. Its coefficient at each root is a common nonzero scalar
times the value of a polynomial in the first coordinate of degree below h.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Polynomial

variable {K : Type*} [Field K] {p h : ℕ}
variable {L N : W p (Poly K)} {t : W p K} {u : K}

private theorem first_layer (hL : L.lo ≠ 0) (ht : Good h L N t u)
    (a : Vectors p h → K) (S : Finset (Vectors p h)) (d : ℕ)
    (hmin : ∀ i ∈ S, d ≤ (label i).a)
    (rel : ∑ i ∈ S, L.lo ^ (label i).a * tail L N (label i) (a i) = 0) :
    ∑ i ∈ S.filter (fun i => (label i).a = d), site (gap p h) t (tail L N (label i) (a i)) = 0 := by
  have hdiv : ∑ i ∈ S, L.lo ^ ((label i).a-d) * tail L N (label i) (a i) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero d hL)
    rw [mul_zero, Finset.mul_sum, ← rel]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (hmin i hi)]
  have hspec := congrArg (site (gap p h) t) hdiv
  rw [map_sum, map_zero] at hspec
  rw [← hspec, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_mul, map_pow, ht.vanish]
  split
  next he => rw [he, Nat.sub_self, pow_zero, one_mul]
  next he => rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne (hmin i hi) (Ne.symm he))).ne',
    zero_mul]

private theorem last_layer (hp : 0 < p) (ht : Good h L N t u)
    (a : Vectors p h → K) (S : Finset (Vectors p h)) (b : Vectors p h)
    (ha : ∀ i ∈ S, (label i).a = (label b).a)
    (hmax : ∀ i ∈ S, (label i).frequency ≤ (label b).frequency)
    (rel : ∑ i ∈ S, site (gap p h) t (tail L N (label i) (a i)) = 0) :
    ∑ i ∈ S.filter (fun i => (label i).frequency = (label b).frequency),
      a i * t.lo ^ (label i).i = 0 := by
  have hc := congrArg (fun F : K[X] => F.coeff (label b).frequency) rel
  simp only [finsetSum_coeff, coeff_zero] at hc
  apply mul_right_cancel₀ (pow_ne_zero (label b).k (neg_ne_zero.mpr ht.nz))
  rw [zero_mul, ← hc, Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hu := ht.term hp (label i) (a i)
  split
  next he =>
    have he' := hu.coeff
    rw [he, (Label.key (ha i hi) he).1] at he'
    exact he'.symm
  next he =>
    exact (coeff_eq_zero_of_natDegree_lt (hu.degree.trans_lt (lt_of_le_of_ne (hmax i hi) he))).symm

private theorem first_exponent (a : Vectors p h → K) (S : Finset (Vectors p h))
    (b : Vectors p h) (hb : b ∈ S)
    (hkeys : ∀ i ∈ S, (label i).a = (label b).a ∧ (label i).frequency = (label b).frequency)
    (r : Fin h → K) (hr : Function.Injective r)
    (hv : ∀ j, ∑ i ∈ S, a i * (r j) ^ (label i).i = 0) : a b = 0 := by
  let F : K[X] := ∑ i ∈ S, C (a i) * X ^ (label i).i
  have he : ∀ j, F.eval (r j) = 0 := by
    intro j
    simpa only [F, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X] using hv j
  have hd : F.natDegree < Fintype.card (Fin h) := by
    rw [Fintype.card_fin]
    have hh := (label b).hi
    apply lt_of_le_of_lt (b := h-1) _ (by omega)
    apply natDegree_sum_le_of_forall_le
    intro i _
    have hx := (label i).hi
    exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
  have hzero := eq_zero_of_natDegree_lt_card_of_eval_eq_zero F hr he hd
  have hc := congrArg (fun f : K[X] => f.coeff (label b).i) hzero
  simp only [F, finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem b hb, coeff_X_pow_self, mul_one] at hc
  · exact hc
  · intro i hi hi'
    obtain ⟨ha,hf⟩ := hkeys i hi
    have hne : (label b).i ≠ (label i).i :=
      fun e => hi' (label_injective ((Label.key ha hf).2 e.symm))
    rw [coeff_X_pow, ite_eq_right hne, mul_zero]

theorem assemble_injective (hp : 0 < p) (hL : L.lo ≠ 0)
    (r : Fin h → W p K) (hr : Function.Injective (fun j => (r j).lo))
    (hg : ∀ j, ∃ u, Good h L N (r j) u) : Function.Injective (assemble h L N) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro a he
  by_contra hne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  let S := Finset.univ.filter (fun i => a i ≠ 0)
  have hj' : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
  have rel : ∑ i ∈ S, L.lo ^ (label i).a * tail L N (label i) (a i) = 0 := by
    rw [← he, assemble_apply]
    refine Finset.sum_subset (Finset.subset_univ _) fun i hi hni => ?_
    have hz : a i = 0 := by simpa [S] using hni
    rw [hz, tail_zero, mul_zero]
  obtain ⟨j₀,h₀,hmin⟩ := Finset.exists_min_image S (fun i => (label i).a) ⟨j,hj'⟩
  let B := S.filter (fun i => (label i).a = (label j₀).a)
  have hB : j₀ ∈ B := Finset.mem_filter.mpr ⟨h₀,rfl⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image B (fun i => (label i).frequency) ⟨j₀,hB⟩
  have ha : ∀ i ∈ B, (label i).a = (label b).a := fun i hi =>
    (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hb).2.symm
  apply (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  apply first_exponent a (B.filter (fun i => (label i).frequency = (label b).frequency))
    b (Finset.mem_filter.mpr ⟨hb,rfl⟩) (fun i hi =>
      ⟨ha i (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩) _ hr
  intro j
  obtain ⟨u,hu⟩ := hg j
  exact last_layer hp hu a B b ha hmax (first_layer hL hu a S _ hmin rel)

theorem big_injective {M A B c l : ℕ} [Fact p.Prime]
    (hM : A+B=M) (hp : M+3*l < p) :
    Function.Injective (assemble (M+3*l) (bigP p M l) (bigQ (K := ZMod p) p A B c l)) :=
  assemble_injective (Fact.out : p.Prime).pos (bigP_ne p M l) _ (basePoint_inj hp)
    (root_tests hM hp)

end Singmaster.Collapse
