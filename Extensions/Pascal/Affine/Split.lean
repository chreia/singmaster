module

public import Pascal.Affine.Inverse

/-!
# Splitting common factors according to whether they meet the grid
-/

@[expose] public section

noncomputable section
namespace Singmaster.Affine

open MvPolynomial
open Singmaster.Grid (atPoint)

variable {K : Type*} [Field K] {ι τ : Type*} {m n a b : ℕ}
  {T : Finset τ} {φ : τ → K × K} {F : ι → Poly K}

def good (T : Finset τ) (φ : τ → K × K) (f : Poly K) : Prop :=
  ∀ t ∈ T, atPoint (φ t).1 (φ t).2 f ≠ 0

/-- An irreducible common factor meeting the grid misses every target. -/
def separated (m n : ℕ) (T : Finset τ) (φ : τ → K × K) (F : ι → Poly K) : Prop :=
  ∀ q : Poly K, Irreducible q → (∀ i, q ∣ F i) → ¬ misses m n q → good T φ q

theorem split_factors (h₀ : ∃ i, F i ≠ 0) (hsep : separated m n T φ F) :
    ∃ (U V : Poly K) (B : ι → Poly K),
      (∀ i, F i = U*V*B i) ∧ good T φ U ∧ misses m n V ∧
      (∀ q : Poly K, (∀ i, q ∣ B i) → IsUnit q) := by
  classical
  obtain ⟨i₀,hi⟩ := h₀
  suffices h : ∀ l : ℕ, ∀ F : ι → Poly K, F i₀ ≠ 0 →
      (F i₀).degreeOf 0 + (F i₀).degreeOf 1 ≤ l → separated m n T φ F →
      ∃ (U V : Poly K) (B : ι → Poly K),
        (∀ i, F i = U*V*B i) ∧ good T φ U ∧ misses m n V ∧
        (∀ q : Poly K, (∀ i, q ∣ B i) → IsUnit q) from h _ F hi le_rfl hsep
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro G hG hdeg hs
    by_cases hc : ∀ q : Poly K, (∀ i, q ∣ G i) → IsUnit q
    · exact ⟨1,1,G,by simp,by simp [good],by simp [misses],hc⟩
    push Not at hc
    obtain ⟨p,hp,hpn⟩ := hc
    have hp₀ : p ≠ 0 := by
      intro he
      have hm := hp i₀
      rw [he,zero_dvd_iff] at hm
      exact hG hm
    obtain ⟨q,hq,hqp⟩ := WfDvdMonoid.exists_irreducible_factor hpn hp₀
    have hd (i : ι) : q ∣ G i := hqp.trans (hp i)
    choose H hH using hd
    have hH₀ : H i₀ ≠ 0 := by
      intro hh
      exact hG (by rw [hH i₀,hh,mul_zero])
    have hlt : (H i₀).degreeOf 0 + (H i₀).degreeOf 1 < l := by
      rw [hH i₀,degreeOf_mul_eq hq.ne_zero hH₀,degreeOf_mul_eq hq.ne_zero hH₀] at hdeg
      have hd' := irreducible_degree hq
      omega
    have hs' : separated m n T φ H := by
      intro r hr hdiv
      apply hs r hr
      intro i
      rw [hH i]
      exact dvd_mul_of_dvd_right (hdiv i) _
    obtain ⟨U,V,B,he,hU,hV,hB⟩ := ih _ hlt H hH₀ le_rfl hs'
    by_cases hq' : misses m n q
    · refine ⟨U,q*V,B,?_,hU,?_,hB⟩
      · intro i
        rw [hH i, he i]
        ac_rfl
      · intro x hx y hy
        rw [map_mul]
        exact mul_ne_zero (hq' x hx y hy) (hV x hx y hy)
    · refine ⟨q*U,V,B,?_,?_,hV,hB⟩
      · intro i
        rw [hH i, he i]
        ac_rfl
      · intro t ht
        rw [map_mul]
        exact mul_ne_zero (hs q hq (fun i => hqp.trans (hp i)) hq' t ht) (hU t ht)

end Singmaster.Affine

