module
public import Resonant.NormalODE.Comparison

@[expose] public noncomputable section
namespace Corner.NormalODE
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O K : Set X} {x y e : X} {F G U : X → Line} {σ t s : ℝ}
    {m n : ℤ} {i j k l : ℕ} {p q : X → ℝ} {u f V : Line}


def Bound (O : Set X) (m : ℤ) (F : X → Line) :=
  ∀ σ, Side σ → Order O σ m F

lemma Both.bound (h : Both O m F) : Bound O m F := fun _ hσ => (h _ hσ).order
lemma Bound.reg (h : Bound O m F) : Reg O F := (h _ (Or.inr rfl)).reg
lemma Bound.dir (h : Bound O m F) (e : X) : Bound O m (pd F e) :=
  fun _ hσ => (h _ hσ).dir e
lemma Bound.mul (h : Bound O m F) (g : Bound O n G) (ho : IsOpen O) : Bound O (m+n) (F*G) :=
  fun _ hσ => (h _ hσ).mul (g _ hσ) ho
lemma Order.minus (h : Order O σ m F) (g : Order O σ m G) (ho : IsOpen O) :
    Order O σ m (F-G) := by
  have hg := g.by_coeff (p := fun _ => -1) (fun _ _ => contDiffAt_const) ho
  exact (h.add hg ho).congr ho fun x _ => by ext; simp [coeff,sub_eq_add_neg]
lemma Bound.minus (h : Bound O m F) (g : Bound O m G) (ho : IsOpen O) :
    Bound O m (F-G) := fun _ hσ => (h _ hσ).minus (g _ hσ) ho
lemma Bound.mono (h : Bound O m F) (hm : m ≤ n) : Bound O n F :=
  fun _ hσ => (h _ hσ).mono hm
lemma Bound.congr (h : Bound O m F) (ho : IsOpen O) (he : EqOn G F O) :
    Bound O m G := fun _ hσ => (h _ hσ).congr ho he

lemma Bound.ends (h : Bound O m F) (hk : K ⊆ O) (hc : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ s : ℝ, 1 ≤ |s| → |F x s| ≤ C * |s|^m := by
  obtain ⟨C,hC,h1⟩ := (h _ (Or.inr rfl)).ray hk hc
  obtain ⟨D,_,h2⟩ := (h _ (Or.inl rfl)).ray hk hc
  refine ⟨max C D,lt_max_of_lt_left hC,fun x hx s hs => ?_⟩
  have hs0 := zero_lt_one.trans_le hs
  rcases le_total 0 s with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    simpa [abs_of_nonneg h] using h1 |s| hs x hx
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    simpa [abs_of_nonpos h] using h2 |s| hs x hx

lemma Bound.weight (h : Bound O m F) (hk : K ⊆ O) (hc : IsCompact K) :
    ∃ C > 0, ∀ x ∈ K, ∀ s : ℝ, |F x s| ≤ C * (1+|s|)^m := by
  obtain ⟨C,hC,hb⟩ := h.ends hk hc
  let g := fun z : X × ℝ => F z.1 z.2 / (1+|z.2|)^m
  have hg : ContinuousOn g (K ×ˢ Icc (-1) 1) := by
    rintro ⟨x,s⟩ ⟨hx,_⟩
    have hp : 0 < 1+|s| := by positivity
    have hv : ContinuousAt (fun z : X × ℝ => 1+|z.2|) (x,s) := by fun_prop
    exact ((h.reg x (hk hx) s).continuousAt.div (hv.zpow₀ m (Or.inl hp.ne'))
      (zpow_ne_zero m hp.ne')).continuousWithinAt
  obtain ⟨D,hD⟩ := (hc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  let B : ℝ := 2^(-m).toNat
  refine ⟨max D (C*B),lt_max_of_lt_right (by unfold B; positivity),fun x hx s => ?_⟩
  have hp : 0 < 1+|s| := by positivity
  rcases le_total |s| 1 with hs|hs
  · have ht : ‖F x s / (1+|s|)^m‖ ≤ max D (C*B) :=
      (hD (x,s) ⟨hx,abs_le.mp hs⟩).trans (le_max_left _ _)
    rwa [Real.norm_eq_abs,abs_div,abs_of_pos (zpow_pos hp _),div_le_iff₀ (zpow_pos hp _)] at ht
  have hs0 := zero_lt_one.trans_le hs
  refine (hb x hx s hs).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (zpow_pos hp _).le))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [← div_le_iff₀ (zpow_pos hp _),← div_zpow,← inv_inv (|s|/(1+|s|)),inv_div,
    inv_zpow,← zpow_neg]
  refine (zpow_le_zpow_right₀ (show 1 ≤ (1+|s|)/|s| from
    (le_div_iff₀ hs0).mpr (by linarith)) (Int.self_le_toNat (-m))).trans ?_
  rw [zpow_natCast]
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hs0).mpr (by linarith)) _

lemma Bound.growth (h : Bound O m F) (hx : x ∈ O) : PolynomialGrowth (F x) := by
  obtain ⟨C,hC,hb⟩ := (h.mono (Int.self_le_toNat m)).weight (singleton_subset_iff.mpr hx)
    isCompact_singleton
  exact ⟨C,hC,m.toNat,fun s => by simpa only [zpow_natCast] using hb x rfl s⟩

lemma primitive_growth (hs : Differentiable ℝ f) (h : PolynomialGrowth (deriv f)) :
    PolynomialGrowth f := by
  obtain ⟨C,hC,k,hk⟩ := h
  refine ⟨C+|f 0|,by positivity,k+1,fun s => ?_⟩
  have hb : ∀ t ∈ closedBall (0:ℝ) |s|, ‖deriv f t‖ ≤ C*(1+|s|)^k := by
    intro t ht
    have hh : |t| ≤ |s| := by simpa [Real.dist_eq] using ht
    exact (hk _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le)
  have h' := (convex_closedBall (0:ℝ) |s|).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hs t) hb (mem_closedBall_self (abs_nonneg _))
    (show s ∈ closedBall (0:ℝ) |s| by simp)
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h'
  rw [add_mul]
  have h₁ : C*(1+|s|)^k*|s| ≤ C*(1+|s|)^(k+1) := by
    rw [pow_succ,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h₂ : |f 0| ≤ |f 0| *(1+|s|)^(k+1) :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by simp))
  linarith [abs_sub_abs_le_abs_sub (f s) (f 0)]

end Corner.NormalODE
