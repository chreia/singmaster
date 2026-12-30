module

public import Pascal.Products.Estimates

/-!
# Heights of the helper matrices

For common modulus q and maximum window length R, the common coordinate
bound is (R + q² + 1)^(R e). The repeated ordinary matrix exponents are
linear in the total block length.
-/

@[expose] public section

namespace Singmaster.Products

open Singmaster.Majority

variable {A B : Type*} {t M N L k u J C D e q S H x d : ℕ}

def helperBase (R q e : ℕ) : ℕ := (R + q^2 + 1)^(R*e)

theorem helperBase_pos (R q e : ℕ) : 0 < helperBase R q e :=
  Nat.pow_pos (Nat.succ_pos _)

theorem Center.helper_bounds (c : Center t M) (hM : 0 < M) (hMN : M ≤ N)
    (hq : 0 < q) (hcop : q.Coprime t) (he : 0 < e) :
    let f := c.lift hM hq hcop
    (f.x+1)^M ≤ helperBase N q e ∧ (f.v+1)^e ≤ helperBase N q e := by
  let f := c.lift hM hq hcop
  have hu : f.x ≤ M+q^2 := (c.lift_spec hM hq hcop).2.1
  have hx : f.x + 1 ≤ N+q^2+1 := by omega
  have hv : f.v + 1 ≤ (f.x+1)^M :=
    Nat.succ_le_of_lt (lt_of_le_of_lt f.v_le (Nat.pow_lt_pow_left (Nat.lt_succ_self _) hM.ne'))
  have hp : (f.x+1)^M ≤ (N+q^2+1)^N :=
    (Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hMN)
  refine ⟨hp.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right _ he)),
    ?_⟩
  rw [helperBase, pow_mul]
  exact Nat.pow_le_pow_left (hv.trans hp) _

theorem helper_coordinates (c : A → Center t M) (f : B → Center t N)
    (hM : 0 < M) (hN : 0 < N) (hq : 0 < q) (hcop : q.Coprime t) (he : 0 < e)
    (i : A × B) :
    CoordinateBound (weights4 M N e) (scale4 M N e) (helperBase (max M N) q e)
      ((Center.grid ℕ (fun a => (c a).lift hM hq hcop)
        (fun b => (f b).lift hN hq hcop)).point i) := by
  obtain ⟨hx, hv⟩ := (c i.1).helper_bounds hM (le_max_left M N) hq hcop he
  obtain ⟨hy, hw⟩ := (f i.2).helper_bounds hN (le_max_right M N) hq hcop he
  rw [← Nat.mul_one (scale4 M N e)]
  apply coordinateBound_four <;> rw [Nat.mul_one]
  · exact hx
  · exact hy
  · exact hv
  · exact hw

theorem clear_scale (hS : 0 < S) (hH : 0 < H) {p : ℕ}
    (hx : x^S ≤ H^d) (hd : d ≤ p*S) : x ≤ H^p := by
  apply (Nat.pow_le_pow_iff_left hS.ne').mp
  rw [← pow_mul]
  exact hx.trans (Nat.pow_le_pow_right hH hd)

theorem firstCut_upper (L u D S : ℕ) : firstCut L u D S ≤ D*(L*u)*S := by
  have h₀ := Nat.div_mul_le_self ((2*D-1)*(L*u)*S) 2
  have h₁ := Nat.mul_le_mul_right S (Nat.mul_le_mul_right (L*u) (Nat.sub_le (2*D) 1))
  unfold firstCut
  linarith only [h₀, h₁]

/-- Simultaneous bounds on all three ordinary matrices at a helper. -/
structure Grid.HelperEstimates [Fintype A] [Fintype B] (g : Grid A B ℤ)
    (M N e L k u J C D H : ℕ) : Prop where
  small : ∀ (i : (A × B) × Jet J) p,
    (g.columns J 1 (Row (Fintype.card A) (Fintype.card B) J) i p).natAbs ≤ H^(3*(J+1))
  first : ∀ (i : (A × B) × Jet J) p,
    (g.firstEntry M N e L u C D i p).natAbs ≤ H^(D*(L*u))
  second : ∀ (i : (A × B) × Jet J) p,
    (g.secondEntry M N e L k u C D i p).natAbs ≤ H^((D+C+2)*(L*u))

theorem Center.helper_estimates [Fintype A] [Fintype B]
    (c : A → Center t M) (f : B → Center t N)
    (hM : 0 < M) (hN : 0 < N) (he : 0 < e) (hH : 0 < H)
    (hA : Fintype.card A ≤ M) (hB : Fintype.card B ≤ N)
    (hz : ∀ i, CoordinateBound (weights4 M N e) (scale4 M N e) H ((grid ℕ c f).point i)) :
    (grid ℤ c f).HelperEstimates M N e L k u J C D H := by
  have hS := scale4_pos hM hN he
  refine ⟨?_, ?_, ?_⟩
  · intro i p
    exact clear_scale hS hH (columns_le c f i hH (hz i.1) p
      (p.2.weight (weights4_fits hA hB he))) le_rfl
  · intro i p
    exact clear_scale hS hH (S₁_le c f i hH (hz i.1) hS p) (firstCut_upper _ _ _ _)
  · intro i p
    have hp := S₂_le (k := exponent L k u J D) c f i hH (hz i.1) hS p
    rw [weights4_first] at hp
    apply clear_scale hS hH hp
    have h := Nat.mul_le_mul_left (scale4 M N e)
      (Budget.exponent_upper (N := L) (k := k) (t := u) (J := J) (D := D))
    linarith only [h]

theorem helper_estimates {n m n' m' b b' : ℕ}
    (h : Left t n m) (h' : Left t n' m') (hb : b ≤ m) (hb' : b' ≤ m')
    (hq : 0 < q) (hcop : q.Coprime t) (he : 0 < e) :
    (helperGrid h h' hb hb' ℤ hq hcop).HelperEstimates (m+b) (m'+b') e L k u J C D
      (helperBase (max (m+b) (m'+b')) q e) := by
  have hM : 0 < m+b := by have := h.1.1; omega
  have hN : 0 < m'+b' := by have := h'.1.1; omega
  refine Center.helper_estimates _ _ hM hN he (helperBase_pos _ _ _) ?_ ?_
    (helper_coordinates (targetRow h hb) (targetRow h' hb') hM hN hq hcop he)
  · rw [Fintype.card_fin]
    have := h.1.1
    omega
  · rw [Fintype.card_fin]
    have := h'.1.1
    omega

end Singmaster.Products
