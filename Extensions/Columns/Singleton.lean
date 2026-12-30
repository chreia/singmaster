module

public import Pascal.Uniform
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# A single sparse representation

A prime power dividing a binomial coefficient divides an entry
of its short falling factorial. A bounded affine relation between
two rows therefore forces every sufficiently large prime power
into at most half of the second list of factors.
-/

@[expose] public section

namespace Singmaster.Affine

open Finset

/-- The largest of at least e carries occurs at a place r ≥ e. -/
theorem hit_of_choose {p e n k : ℕ} (hp : p.Prime) (hk : 0 < k) (hn : k ≤ n)
    (h : p^e ∣ n.choose k) : ∃ i < k, p^e ∣ n-i := by
  by_cases he : e = 0
  · exact ⟨0,hk,by simp [he]⟩
  let b := Nat.log p n + 1
  let A := (Ico 1 b).filter (fun r => p^r ≤ k % (p^r) + (n-k) % (p^r))
  have hA : e ≤ A.card := by
    have h' := (hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hn)).mp h
    rw [Nat.factorization_choose hp hn (show Nat.log p n < b by exact Nat.lt_succ_self _)] at h'
    exact h'
  obtain ⟨r,hr,her⟩ : ∃ r ∈ A, e ≤ r := by
    by_contra! hh
    have hsub : A ⊆ Ico 1 e := by
      intro r hr
      exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp hr).1).1,hh r hr⟩
    have hc := card_le_card hsub
    rw [Nat.card_Ico] at hc
    omega
  have hd := (mem_filter.mp hr).2
  have hq : 0 < p^r := Nat.pow_pos hp.pos
  have hlt := Nat.mod_lt k hq
  have hlt' := Nat.mod_lt (n-k) hq
  have heq : n % (p^r) = k % (p^r) + (n-k) % (p^r) - p^r := by
    conv_lhs => rw [← Nat.add_sub_of_le hn, Nat.add_mod]
    rw [Nat.mod_eq_sub_mod hd, Nat.mod_eq_of_lt (by omega)]
  have hle := Nat.mod_le k (p^r)
  exact ⟨n % (p^r),by omega,(Nat.pow_dvd_pow p her).trans (Nat.dvd_sub_mod n)⟩

private theorem divides_central {p e d : ℕ} (hp : p.Prime)
    (hl : d < p^e) (hu : p^e ≤ d + d) : p ∣ (d+d).choose d := by
  have hd : d ≤ d + d := Nat.le_add_right _ _
  apply (hp.dvd_iff_one_le_factorization (Nat.choose_ne_zero hd)).mpr
  rw [Nat.factorization_choose hp hd (Nat.lt_succ_self _)]
  apply card_pos.mpr
  have he : 0 < e := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hl hu
    omega
  refine ⟨e,mem_filter.mpr ⟨mem_Ico.mpr ⟨he,Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le hp.one_lt hu)⟩,?_⟩⟩
  rwa [Nat.add_sub_cancel, Nat.mod_eq_of_lt hl]

/-- One integer of controlled size contains every power of every prime up to n. -/
theorem cover (n : ℕ) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 16^n ∧ ∀ p e : ℕ, p.Prime → p^e ≤ n → p^e ∣ D := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · refine ⟨1,by decide,Nat.one_le_pow _ _ (by decide),?_⟩
      intro p e hp he
      have hq : 0 < p^e := Nat.pow_pos hp.pos
      rw [show p^e = 1 by omega]
    let d := (n+1)/2
    have hdn : d < n := by unfold d; omega
    have hd : n ≤ d+d := by unfold d; omega
    obtain ⟨D,hD,hb,hc⟩ := ih d hdn
    refine ⟨D * (d+d).choose d,Nat.mul_pos hD (Nat.choose_pos (Nat.le_add_right _ _)),?_,?_⟩
    · calc
        _ ≤ 16^d * 2^(d+d) := Nat.mul_le_mul hb (Nat.choose_le_two_pow _ _)
        _ = 2^(4*d+(d+d)) := by rw [Nat.pow_add 2 (4*d) (d+d),Nat.pow_mul]
        _ ≤ 2^(4*n) := Nat.pow_le_pow_right (by decide) (by unfold d; omega)
        _ = 16^n := by rw [Nat.pow_mul]
    · intro p e hp he
      rcases le_or_gt (p^e) d with h | h
      · exact dvd_mul_of_dvd_left (hc p e hp h) _
      have hdv := divides_central hp h (he.trans hd)
      cases e with
      | zero => simp
      | succ e =>
        rw [pow_succ] at he ⊢
        have hle := (Nat.mul_le_mul_left (p^e) hp.two_le).trans (he.trans hd)
        exact Nat.mul_dvd_mul (hc p e hp (by omega)) hdv


variable {a b C q n N k m : ℕ}

private theorem exact_multiples {x y : ℕ}
    (hxy : x ≤ y + 2*C*m) (hyx : y ≤ x + 2*C*m) (hq : 2*C*m < q)
    (hx : q ∣ x) (hy : q ∣ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
    omega
  · exact h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx hy)
    omega

private theorem hit_both (h : NearLine C m n N (a,b)) (hi : n ≥ k) (hj : N ≥ m)
    (hkm : k < m) (hq : 2*C*m < q) {i j : ℕ} (his : i < k) (hjs : j < m)
    (hx : q ∣ n-i) (hy : q ∣ N-j) : a*(n-i) = b*(N-j) := by
  rcases h with ⟨_,ha,_,hb,h₁,h₂⟩
  change a ≤ C at ha
  change b ≤ C at hb
  change a*n ≤ b*N + C*m at h₁
  change b*N ≤ a*n + C*m at h₂
  have hu := Nat.mul_le_mul ha (show i ≤ m by omega)
  have hv := Nat.mul_le_mul hb hjs.le
  have h₃ := Nat.mul_le_mul_left a (show i ≤ n by omega)
  have h₄ := Nat.mul_le_mul_left b (show j ≤ N by omega)
  apply exact_multiples _ _ hq (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  all_goals rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_assoc]; omega

private theorem skip_neighbor {i i' j j' : ℕ} (hab : a < b) (h : j < j')
    (hj' : j' ≤ N) (he : a*(n-i) = b*(N-j)) (he' : a*(n-i') = b*(N-j')) :
    i+1 < i' := by
  by_contra! hu
  have hp := Nat.mul_le_mul_left b (show N-j'+1 ≤ N-j by omega)
  rw [Nat.mul_add,Nat.mul_one,← he,← he'] at hp
  have hv := Nat.mul_le_mul_left a (show n-i ≤ n-i'+1 by omega)
  rw [Nat.mul_add,Nat.mul_one] at hv
  omega

private theorem few_hits (hab : a < b) (hkm : k < m) (hm : m ≤ N)
    {E : Finset ℕ} (hE : ∀ j ∈ E, j < m ∧ ∃ i < k, a*(n-i) = b*(N-j)) :
    E.card ≤ m/2 := by
  classical
  let f (j : ℕ) := if h : j ∈ E then Classical.choose (hE j h).2 else 0
  have hf (j) (hj : j ∈ E) : f j < k ∧ a*(n-f j) = b*(N-j) := by
    dsimp only [f]
    rw [dite_eq_left hj]
    exact Classical.choose_spec (hE j hj).2
  have hlt {j j'} (h : j < j') (hj : j ∈ E) (hj' : j' ∈ E) :
      f j / 2 < f j' / 2 := by
    have := skip_neighbor hab h ((hE j' hj').1.le.trans hm) (hf j hj).2 (hf j' hj').2
    omega
  rw [← card_range (m/2)]
  apply card_le_card_of_injOn (fun j => f j / 2)
  · intro j hj
    have := (hf j hj).1
    apply mem_range.mpr
    change f j / 2 < m / 2
    omega
  · intro j hj j' hj' he
    exact le_antisymm (le_of_not_gt (fun h => (hlt h hj' hj).ne he.symm))
      (le_of_not_gt (fun h => (hlt h hj hj').ne he))


variable {t : ℕ}

/-- For orientation a < b, at most half of the second row's factors
are needed, up to a factor of size exponential in the interval length. -/
theorem near_upper (x : Left t n k) (y : Left t N m) (hkm : k < m)
    (h : NearLine C m n N (a,b)) (hab : a < b) :
    t ≤ 16^(2*C*m) * N^(m/2) := by
  classical
  let E := (range m).filter (fun j => ∃ i < k, a*(n-i) = b*(N-j))
  have hE (j) (hj : j ∈ E) : j < m ∧ ∃ i < k, a*(n-i) = b*(N-j) :=
    ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
  obtain ⟨D,hD,hb,hc⟩ := cover (2*C*m)
  have dvd : t ∣ D * ∏ j ∈ E, (N-j) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp he
    rcases le_or_gt (p^e) (2*C*m) with ht | ht
    · exact dvd_mul_of_dvd_left (hc p e hp ht) _
    have hx := hit_of_choose hp x.1.1 x.1.2.1.le (x.1.2.2.symm ▸ he)
    have hy := hit_of_choose hp y.1.1 y.1.2.1.le (y.1.2.2.symm ▸ he)
    obtain ⟨i,hi,hi'⟩ := hx
    obtain ⟨j,hj,hj'⟩ := hy
    have eq := hit_both h x.1.2.1.le y.1.2.1.le hkm ht hi hj hi' hj'
    have hmem : j ∈ E := mem_filter.mpr ⟨mem_range.mpr hj,i,hi,eq⟩
    exact dvd_mul_of_dvd_right (hj'.trans (dvd_prod_of_mem _ hmem)) _
  have hpos : 0 < ∏ j ∈ E, (N-j) :=
    Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun j hj =>
      (Nat.sub_pos_of_lt ((hE j hj).1.trans y.1.2.1)).ne')
  refine (Nat.le_of_dvd (Nat.mul_pos hD hpos) dvd).trans (Nat.mul_le_mul hb ?_)
  calc
    _ ≤ ∏ _ ∈ E, N := prod_le_prod fun j _ => Nat.sub_le N j
    _ = N^E.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (y.1.1.trans y.1.2.1) (few_hits hab hkm y.1.2.1.le hE)


private theorem power_near {A : ℕ} (y : Left t N m)
    (h : t ≤ A^m * N^(m/2)) : N ≤ (2*m*A)^2 := by
  have hside := y.2
  have hmain : N^m ≤ (2*m)^m * t := by
    calc
      _ ≤ (2 * (N + 1 - m)) ^ m := Nat.pow_le_pow_left (by omega) m
      _ = 2^m * (N + 1 - m)^m := Nat.mul_pow _ _ _
      _ ≤ 2^m * N.descFactorial m :=
        Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial N m)
      _ ≤ 2^m * (m^m * t) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,y.1.2.2]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))
      _ = _ := by rw [Nat.mul_pow,Nat.mul_assoc]
  have hu : N^m ≤ (2*m*A)^m * N^(m/2) := by
    rw [Nat.mul_pow,Nat.mul_assoc]
    exact hmain.trans (Nat.mul_le_mul_left _ h)
  have hN := y.1.1.trans y.1.2.1
  apply (Nat.pow_le_pow_iff_left y.1.1.ne').mp
  apply Nat.le_of_mul_le_mul_right _ (show 0 < N^m from Nat.pow_pos hN)
  calc
    N^m * N^m ≤ ((2*m*A)^m * N^(m/2))^2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul hu hu
    _ ≤ ((2*m*A)^2)^m * N^m := by
      rw [Nat.mul_pow, Nat.pow_right_comm (2*m*A) m 2, ← Nat.pow_mul N (m/2) 2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hN (Nat.div_mul_le_self m 2))

/-- A bounded positive rational ratio forces the larger lower index m
to lie in the square-root range, up to a constant depending only on C. -/
theorem square_range (x : Left t n k) (y : Left t N m) (hkm : k < m)
    (h : NearLine C m n N (a,b)) (hab : a < b) :
    N ≤ (2*m*16^(2*C))^2 := by
  apply power_near y
  rw [← Nat.pow_mul]
  exact near_upper x y hkm h hab

/-- A sufficiently sparse pair with a short affine relation has
the explicit height bound below. -/
theorem near_bound (x : Left t n k) (y : Left t N m) (hkm : k < m)
    (hC : C ≤ m) (hm : 4 ≤ m) (hN : m^5 < N)
    {v : ℕ × ℕ} (h : NearLine C m n N v) :
    N ≤ (2*m*16^(2*C))^2 := by
  have hgap := row_gap x y hkm le_rfl hm hN
  apply square_range x y hkm h
  by_contra! hh
  have h1 := h.1
  have h2 := h.2.2.2.2.1
  have hg := Nat.mul_lt_mul_of_pos_left hgap h1
  rw [Nat.mul_add] at hg
  have hu : C*m ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hC
  have hv := Nat.le_mul_of_pos_left (2*m^2) h1
  have hw := Nat.mul_le_mul_right N hh
  omega


private theorem near_polynomial {D r : ℕ} (hD : 2 ≤ D) (hr : 2 + 16*C ≤ r*(D-2))
    (hm : 2^r ≤ m) : (2*m*16^(2*C))^2 ≤ m^D := by
  calc
    _ = (2*16^(2*C))^2 * m^2 := by rw [← Nat.mul_pow]; ac_rfl
    _ = 2^(2+16*C) * m^2 := by
      rw [Nat.mul_pow,← Nat.pow_mul 16,show (16:ℕ) = 2^4 by decide,← Nat.pow_mul,
        ← Nat.pow_add,show 4*(2*C*2) = 16*C by omega]
      rfl
    _ ≤ 2^(r*(D-2)) * m^2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hr)
    _ ≤ m^(D-2) * m^2 := by rw [Nat.pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm _)
    _ = _ := by rw [← Nat.pow_add,Nat.sub_add_cancel hD]

/-- A quantitative exclusion for all choices of the first lower index. -/
theorem no_near_line {D r : ℕ} (x : Left t n k) (y : Left t N m) (hkm : k < m)
    (hC : C ≤ m) (hm : 4 ≤ m) (hD : 5 ≤ D) (hN : m^D < N)
    (hr : 2 + 16*C ≤ r*(D-2)) (hs : 2^r ≤ m)
    {v : ℕ × ℕ} (h : NearLine C m n N v) : False := by
  have hu := near_bound x y hkm hC hm
    ((Nat.pow_le_pow_right y.1.1 hD).trans_lt hN) h
  exact hN.not_ge (hu.trans (near_polynomial (by omega) hr hs))

/-- No two sparse positions remain after a fixed numerical increase
in the threshold, regardless of the value of t. -/
theorem sparse_card_one (t C D : ℕ) (hC : C ≤ D) (hD : 2^17 ≤ D)
    (hlines : ∀ {n N k m : ℕ}, Left t n k → Left t N m →
      C ≤ k → k < m → k ^ C < n → m ^ C < N → ∃ v, NearLine C m n N v) :
    (sparsePairs t D).card ≤ 1 := by
  have h₀ : 36 ≤ D := (by decide : 36 ≤ 2^17).trans hD
  have hforbid {n N k m : ℕ} (hk : (n,k) ∈ sparsePairs t D)
      (hm : (N,m) ∈ sparsePairs t D) (hkm : k < m) : False := by
    obtain ⟨x,hk,hx⟩ := mem_sparsePairs.mp hk
    obtain ⟨y,hm,hy⟩ := mem_sparsePairs.mp hm
    obtain ⟨v,hv⟩ := hlines x y (hC.trans hk) hkm
      ((Nat.pow_le_pow_right x.1.1 hC).trans_lt hx)
      ((Nat.pow_le_pow_right y.1.1 hC).trans_lt hy)
    exact no_near_line x y hkm (hC.trans hm) (by omega) (by omega) hy
      (r := 17) (by omega) (hD.trans hm) hv
  apply card_le_one.mpr
  rintro ⟨n,k⟩ hn ⟨N,m⟩ hN
  rcases lt_trichotomy k m with h | h | h
  · exact (hforbid hn hN h).elim
  · subst m
    exact Prod.ext ((mem_sparsePairs.mp hn).1.unique_row (mem_sparsePairs.mp hN).1) rfl
  · exact (hforbid hN hn h).elim


theorem unique_sparse (h : SparseLines) :
    ∃ D : ℕ, ∀ t : ℕ, (sparsePairs t D).card ≤ 1 := by
  obtain ⟨C,_,hlines⟩ := h
  exact ⟨max C (2^17),fun t =>
    sparse_card_one t C _ (le_max_left _ _) (le_max_right _ _) hlines⟩

/-- At most three large lower indices on the left half of the triangle. -/
theorem three_large (hi : InteriorBound) (hs : SparseLines) :
    ∃ D t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ((leftPairs t).filter fun p => D ≤ p.2).card ≤ 3 := by
  obtain ⟨D,hD⟩ := unique_sparse hs
  obtain ⟨t₀,ht⟩ := hi D
  refine ⟨D,t₀,?_⟩
  intro t h
  let I := (leftPairs t).filter (fun p => p.1 ≤ p.2^D)
  have hsub : (leftPairs t).filter (fun p => D ≤ p.2) ⊆ I ∪ sparsePairs t D := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    rcases le_or_gt p.1 (p.2^D) with hx | hx
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hx⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hd,hx⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (ht t h) (hD t)))

end Singmaster.Affine

