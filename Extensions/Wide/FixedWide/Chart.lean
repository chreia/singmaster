module

public import Wide.FixedWide.Factor
public import Pascal.Contact.Jets

/-!
# Local coordinates at a mark

After multiplication by the first mark polynomial to the p-th power, the
second positive slot can be recovered from the determinant without division.
-/

@[expose] public section

namespace Singmaster.FixedWide

open Singmaster.Contact Singmaster.Contact.Slot MvPolynomial

variable {p m h k : ℕ} {K R : Type*} [CommRing K] [CommRing R]

noncomputable def remRoots (a : Fin h → K) (j : Fin h) : Poly K :=
  ∏ i ∈ Finset.univ.erase j, (C (a j) + X x - C (a i))

noncomputable def chart (p : ℕ) (a : Fin h → K) (j : Fin h) (b : Point K) :
    Poly K →+* Poly K :=
  eval₂Hom C (point (C (b x) + X x) (C (b y) + X y)
    (C (b z) + X z + carry p (C (b x)) (X x))
    (remRoots a j ^ p *
      (X x ^ p * (C (b w) + carry p (C (b y)) (X y)) + (X w + X y ^ p * X z))))

def chartBack (p : ℕ) (v : Point R) : Point R :=
  point (v x) (v y) (v z) (v x ^ p * v w - v y ^ p * v z)

theorem roots_identity (p : ℕ) (a : Fin h → K) (j : Fin h) (b : Point K)
    (hb : b x = a j) (φ : K →+* R) (v : Point R) :
    eval₂Hom φ (add p (φ ∘ b) v) (roots a) =
      eval₂Hom φ (chartBack p v) (remRoots a j) * v x := by
  simp only [roots, remRoots, map_prod, map_sub, map_add, eval₂Hom_C, eval₂Hom_X',
    chartBack, add, point, Function.comp_apply, hb]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp

theorem chart_eval (p : ℕ) (a : Fin h → K) (j : Fin h) (b : Point K)
    (hb : b x = a j) (φ : K →+* R) (v : Point R) (f : Poly K) :
    eval₂Hom φ (chartBack p v) (chart p a j b f) =
    eval₂Hom φ (add p (φ ∘ b) v) (twist p a f) := by
  have he : (eval₂Hom φ (chartBack p v)).comp (chart p a j b) =
      (eval₂Hom φ (add p (φ ∘ b) v)).comp (twist p a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [chart, twist]
    · intro i
      cases i <;> simp only [RingHom.comp_apply, chart, twist, eval₂Hom_X', point, map_add,
        map_carry, eval₂Hom_C, map_mul, map_pow, roots_identity p a j b hb φ v]
      all_goals simp only [chartBack, add, point, Function.comp_apply]
      rw [mul_pow]
      ring
  exact DFunLike.congr_fun he f

private theorem cap_chart_w (p : ℕ) (a : Fin h → K) (j : Fin h) (b : Point K)
    (θ : Point ℕ) (hx : θ x = 0) (hy : θ y = 0) (hz : θ z ≤ 1) (hw : θ w ≤ 1) :
    Cap θ 1 (remRoots a j ^ p *
      (X x ^ p * (C (b w) + carry p (C (b y)) (X y)) + (X w + X y ^ p * X z))) := by
  have hr : Cap θ 0 (remRoots a j ^ p) := by
    simpa only [remRoots, hx, zero_mul] using
      (cap_linear_prod a (Finset.univ.erase j) θ (a j)).power p
  have hc : Cap θ 0 (C (b w) + carry p (C (b y)) (X y)) := by
    exact (Cap.const θ (b w)).plus ((Cap.carry_bound p θ (b y) y).mono (by simp [hy]))
  apply hr.times (b := 1)
  apply Cap.plus
  · exact (((Cap.var_bound θ x).power p).times hc).mono (by simp [hx])
  · exact ((Cap.var_bound θ w).mono hw).plus
      ((((Cap.var_bound θ y).power p).times (Cap.var_bound θ z)).mono (by simp [hy,hz]))

theorem cap_chart (p : ℕ) (a : Fin h → K) (j : Fin h) (b : Point K)
    {d : ℕ} {θ : Point ℕ} (hx : θ x = 0) (hy : θ y = 0) (hz : θ z ≤ 1) (hw : θ w ≤ 1)
    {f : Poly K} (hf : Cap (point 0 0 (θ z) 1) d f) :
    Cap θ d (chart p a j b f) := by
  apply cap_subst hf
  intro i
  cases i with
  | x => exact (Cap.const θ _).plus ((Cap.var_bound θ x).mono hx.le)
  | y => exact (Cap.const θ _).plus ((Cap.var_bound θ y).mono hy.le)
  | z =>
    apply Cap.plus
    · exact ((Cap.const θ _).mono (Nat.zero_le _)).plus (Cap.var_bound θ z)
    · exact (Cap.carry_bound p θ (b x) x).mono (by simp [hx])
  | w => exact cap_chart_w p a j b θ hx hy hz hw

set_option maxRecDepth 4096 in
theorem chart_small (a : Fin h → K) (j : Fin h) (b : Point K) (c : Input p h k → K)
    (e : Exponent) (he : e ∈ (chart p a j b (encode inputExp c)).support) :
    e z < 3400 ∧ e w < 200 := by
  have h₁ : Cap (point 0 0 1 0) 3399 (chart p a j b (encode inputExp c)) := by
    apply cap_chart p a j b rfl rfl le_rfl (by decide)
    intro s hs
    obtain ⟨hsz,hsw⟩ := short_exp c s hs
    simp only [cost, point, zero_mul, one_mul, zero_add]
    omega
  have h₂ : Cap (point 0 0 0 1) 199 (chart p a j b (encode inputExp c)) := by
    apply cap_chart p a j b rfl rfl (by decide) le_rfl
    intro s hs
    simpa [cost, point] using Nat.le_of_lt_succ (short_exp c s hs).2
  simpa [cost, point, Nat.lt_succ_iff] using And.intro (h₁ e he) (h₂ e he)

end Singmaster.FixedWide
