module

public import Pascal.Cuts.Pure
public import Pascal.Cuts.Ordinary

/-!
# Decoding with a shared ordinary Taylor increment

The coefficient extracted from the probe can have lower order than
the tag on the middle vertex. Keeping this order visible in the sum
lets one use the pure-packet decoder separately on each probe column.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open MvPolynomial Finset

variable {K θ V S : Type*} [Field K]

def attach (V : Type*) (u : S → K) : (V → K) →ₗ[K] (V → S → K) where
  toFun v x s := u s * v x
  map_add' v w := by ext; simp [mul_add]
  map_smul' k v := by ext; simp [mul_left_comm]

def column (z : θ → K) (U : S → MvPolynomial θ K) (e : θ →₀ ℕ) (s : S) : K :=
  (shift z (U s)).coeff e

theorem attach_expand [DecidableEq θ] (z : θ → K)
    (P : MvPolynomial θ K) (U : S → MvPolynomial θ K) (e : θ →₀ ℕ) (v : V → K) :
    attach V (column z (fun s => P * U s) e) v =
      ∑ q ∈ antidiagonal e, (shift z P).coeff q.1 • attach V (column z U q.2) v := by
  ext x s
  simp only [attach, column, LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeff_mul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]


namespace Bank

variable {Λ σ X Y I A N : Type*} [Fintype σ] [DecidableEq σ] [Fintype I] [DecidableEq I]
  [DecidableEq θ] (T : Bank K Λ σ X Y I V A N)
  (proj : (V → K) →ₗ[K] (I → K))
  (hF : ∀ α i, proj (fun v => T.F α v i) = Pi.single i 1)
  (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y)
  (hG : ∀ b ν i, proj (fun v => T.G l b ν v i) = Pi.single i 1)

include hF hG in
theorem decode_column {W : Type*} [AddCommGroup W] [Module K W] (t : ℕ)
    (z : θ → K) (P : MvPolynomial θ K) (U : S → MvPolynomial θ K) (e : θ →₀ ℕ)
    (D : ((σ → V) → S → K) →ₗ[K] W) (Q : (θ →₀ ℕ) → ((σ → I) → K) →ₗ[K] W)
    (hdec : ∀ u ≤ e, ∀ (B : Finset σ), B.card ≤ t → ∀ (v : σ → V → K),
      (∀ b ∉ B, v b ∈ (combine (T.G l b (T.output (y b)))).range) →
      D (attach (σ → V) (column z U u) (pure v)) = Q u (pure (fun b => proj (v b)))) :
    D (attach (σ → V) (column z (fun s => P * U s) e) (T.source l x i y)) -
        (∑ q ∈ antidiagonal e, (shift z P).coeff q.1 •
          ((∏ b, T.transport l b (y b) (x b)) • Q q.2 (Pi.single i 1))) =
      D (attach (σ → V) (column z (fun s => P * U s) e) (T.error t l x i y)) := by
  rw [attach_expand, attach_expand, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q hq
  have hu : q.2 ≤ e := le_add_self.trans_eq (mem_antidiagonal.mp hq)
  rw [map_smul, map_smul, ← smul_sub]
  exact congrArg ((shift z P).coeff q.1 • ·)
    (T.decode_pure proj hF l x i y hG t
      (D.comp (attach (σ → V) (column z U q.2))) (Q q.2) (hdec _ hu))

end Bank

end Singmaster.Cuts

