module

public import Pascal.Cuts.Expand

/-!
# Cancellation under a pure-packet decoder

A common projection takes each section to the identity. Consequently it
kills every nonempty discrepancy product. The clean part decodes to the
transport coefficient times the specified output basis vector.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

variable {K Λ σ X Y I V A N : Type*} [Field K] [Fintype σ]

def pure (a : σ → V → K) (v : σ → V) : K := ∏ b, a b (v b)

namespace Bank

variable (T : Bank K Λ σ X Y I V A N) [Fintype I] [DecidableEq I]

omit [Fintype σ] in
theorem good_mem (l : Λ) (b : σ) (x : X) (i : I) (y : Y) :
    T.good l b x i y ∈ (combine (T.G l b (T.output y))).range := by
  refine ⟨(T.transport l b y x) • Pi.single i 1, ?_⟩
  ext v
  simp [combine_apply, Pi.single_apply, good, mul_comm]

variable (proj : (V → K) →ₗ[K] (I → K))
  (hF : ∀ α i, proj (fun v => T.F α v i) = Pi.single i 1)
  (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y)
  (hG : ∀ b ν i, proj (fun v => T.G l b ν v i) = Pi.single i 1)

include hG in
omit [Fintype σ] [Fintype I] in
theorem good_project (b : σ) :
    proj (T.good l b (x b) (i b) (y b)) =
      T.transport l b (y b) (x b) • Pi.single (i b) 1 := by
  change proj (T.transport l b (y b) (x b) •
    (fun v => T.G l b (T.output (y b)) v (i b))) = _
  rw [map_smul,hG]

include hF hG in
omit [Fintype σ] [Fintype I] in
theorem diff_project (b : σ) : proj (T.diff l b (x b) (i b) (y b)) = 0 := by
  change proj (T.transport l b (y b) (x b) • (fun v => T.F (T.input (x b)) v (i b)) -
    T.good l b (x b) (i b) (y b)) = _
  rw [map_sub, map_smul, hF, T.good_project proj l x i y hG, sub_self]

variable [DecidableEq σ]

include hG in
omit [Fintype I] [DecidableEq σ] in
theorem clean_project :
    pure (fun b => proj (T.good l b (x b) (i b) (y b))) =
      (∏ b, T.transport l b (y b) (x b)) • Pi.single i 1 := by
  ext j
  simp only [pure, T.good_project proj l x i y hG, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [funext_iff]

include hF hG in
theorem decode_pure {W : Type*} [AddCommGroup W] [Module K W] (t : ℕ)
    (D : ((σ → V) → K) →ₗ[K] W) (Q : ((σ → I) → K) →ₗ[K] W)
    (hdec : ∀ (S : Finset σ), S.card ≤ t → ∀ (v : σ → V → K),
      (∀ b ∉ S, v b ∈ (combine (T.G l b (T.output (y b)))).range) →
      D (pure v) = Q (pure (fun b => proj (v b)))) :
    D (T.source l x i y) - (∏ b, T.transport l b (y b) (x b)) • Q (Pi.single i 1) =
      D (T.error t l x i y) := by
  have hc := hdec ∅ (by simp) (fun b => T.good l b (x b) (i b) (y b))
    (fun b _ => T.good_mem l b (x b) (i b) (y b))
  rw [T.clean_project proj l x i y hG, map_smul] at hc
  rw [← hc]
  apply T.decode l x i y t D
  intro S hS hn
  let v (b : σ) := T.entry l b (decide (b ∈ S)) (x b) (i b) (y b)
  have hm (b : σ) (hb : b ∉ S) : v b ∈ (combine (T.G l b (T.output (y b)))).range := by
    have he : v b = T.good l b (x b) (i b) (y b) := by ext; simp [v,entry,hb]
    rw [he]
    exact T.good_mem l b (x b) (i b) (y b)
  change D (pure v) = _
  rw [hdec S hS v hm]
  obtain ⟨b,hb⟩ := hn
  have hz : pure (fun b => proj (v b)) = 0 := by
    funext j
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    have he : v b = T.diff l b (x b) (i b) (y b) := by ext; simp [v,entry,hb]
    change proj (v b) (j b) = 0
    rw [he, T.diff_project proj hF l x i y hG]
    rfl
  rw [hz, map_zero]

end Bank
end Singmaster.Cuts

