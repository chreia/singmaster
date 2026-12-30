module

public import Pascal.Cubic.Coordinates

/-!
# Seven equal binomial coefficients in a small square-root window

The scaled Newton interpolation matrix converts multiplication of samples to
multiplication of lower triangular matrices. Its determinant records the size
of the window. The first eight Taylor coefficients force a nonzero minor on
six conic and two cubic columns. The same minor is an integer of modulus less
than one.
-/

@[expose] public section

namespace Singmaster.Cubic

set_option exponentiation.threshold 2048

theorem cluster {n m : ℕ} (hN : 2^1024 ≤ n) (hm : n ≤ m^2) (hL : 2*m ≤ n)
    (a b : Fin 8 → ℕ) (hinj : Function.Injective a)
    (h : ∀ i, b i ≤ m ∧ 2^1024*(a i+b i)^2 ≤ n ∧ (n+a i).choose (m-b i) = n.choose m) :
    False := by
  have hn₀ : 1 ≤ n := le_trans (by norm_num) hN
  have hm₀ : (2:ℝ)^400 ≤ m := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hl : (2^400)^2 ≤ m^2 := le_trans (by norm_num) (hN.trans hm)
    exact_mod_cast hl
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm₀
  have hmp : 0 < m := by exact_mod_cast hm'
  have hmn : m < n := by omega
  let x := fun i : Idx => n + a i
  let y := fun i : Idx => m - b i
  let s : Vec := fun i => S n (x i)
  let z : Vec := fun i => Z n m (x i) (y i)
  have he (i : Idx) : (x i).choose (y i) = n.choose m := (h i).2.2
  have hx (i : Idx) : 0 < (x i:ℝ) := by
    exact_mod_cast (show 0 < x i by unfold x; omega)
  have hy (i : Idx) : 0 < y i := positive_col hmp hmn (he i)
  have hl (i : Idx) : 2 * y i ≤ x i := by unfold x y; omega
  have hxy (i : Idx) : y i < x i := by have := hl i; have := hy i; omega
  have hpoint (i : Idx) : |s i| ≤ 1/16 ∧ |z i|^2*n ≤ 1/2^1000 := by
    obtain ⟨hb, hsmall, hep⟩ := h i
    have h₀ := point_bound (n:=n) (m:=m) (a:=a i) (b:=b i)
      (by exact_mod_cast hn₀) hm' (by positivity) (by positivity)
      (displacement hmn hb hep) (by exact_mod_cast hsmall)
    simpa only [s,z,x,y,Nat.cast_add,Nat.cast_sub hb] using h₀
  have hz := z_bound (n:=n) (z:=z) (by exact_mod_cast hn₀) (fun i => (hpoint i).2)
  have hmono (i j : Idx) (hij : a i < a j) : z j < z i := by
    have hx' : x i < x j := Nat.add_lt_add_left hij _
    have hy' := ordered_choose (hy i) (hxy i).le (hl j) hx' ((he i).trans (he j).symm)
    exact Z_lt (by exact_mod_cast (show 0 < n by omega)) hm' (hx i)
      (by exact_mod_cast hx') (by exact_mod_cast hy') (by exact_mod_cast hy i)
  have hin : Function.Injective z := by
    intro i j hij
    rcases lt_trichotomy (a i) (a j) with lt|eq|gt
    · exact ((hmono i j lt).ne hij.symm).elim
    · exact hinj eq
    · exact ((hmono j i gt).ne hij).elim
  have hs : ‖s‖ ≤ 1/16 :=
    (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun i => (hpoint i).1)
  exact Samples.false (n:=n) (m:=m)
    ⟨x,y,z,s,fun i => S_eq (hx i), fun i => Z_eq hm' (hx i), hy,hxy,he,hin,hz.1,hz.2,hs⟩ hm₀ hL

end Singmaster.Cubic

#print axioms Singmaster.Cubic.cluster

